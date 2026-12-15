#![allow(clippy::all, clippy::pedantic, clippy::nursery)]

use core::panic::AssertUnwindSafe;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering::SeqCst};
use stack_collections::{StackString, StackVec};
use std::collections::BTreeSet;
use std::panic::{catch_unwind, panic_any, resume_unwind};
use std::sync::{Arc, Mutex, Once};

const CAP: usize = 8;

struct Injected;

fn install_hook() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let default = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if info.payload().downcast_ref::<Injected>().is_none() {
                default(info);
            }
        }));
    });
}

fn guarded<R>(f: impl FnOnce() -> R) -> Option<R> {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(r) => Some(r),
        Err(p) => {
            if p.is::<Injected>() {
                None
            } else {
                resume_unwind(p)
            }
        }
    }
}

fn seeds() -> u64 {
    if cfg!(miri) {
        12
    } else {
        std::env::var("FUZZ_SEEDS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(300)
    }
}

fn steps() -> usize {
    if cfg!(miri) { 50 } else { 400 }
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

#[derive(Default)]
struct Log {
    live: Mutex<BTreeSet<u32>>,
    double: AtomicBool,
    next: AtomicU32,
}

fn live(log: &Log) -> BTreeSet<u32> {
    log.live.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

struct Tracked {
    id: u32,
    bomb: bool,
    cbomb: bool,
    log: Arc<Log>,
}

impl Tracked {
    fn new(log: &Arc<Log>, rng: &mut Rng) -> Self {
        let id = log.next.fetch_add(1, SeqCst);
        log.live.lock().unwrap_or_else(|e| e.into_inner()).insert(id);
        Self {
            id,
            bomb: rng.below(12) == 0,
            cbomb: rng.below(12) == 0,
            log: Arc::clone(log),
        }
    }
}

impl Clone for Tracked {
    fn clone(&self) -> Self {
        if self.cbomb {
            panic_any(Injected);
        }
        let id = self.log.next.fetch_add(1, SeqCst);
        self.log.live.lock().unwrap_or_else(|e| e.into_inner()).insert(id);
        Self {
            id,
            bomb: self.bomb,
            cbomb: false,
            log: Arc::clone(&self.log),
        }
    }
}

impl Drop for Tracked {
    fn drop(&mut self) {
        {
            let mut set = self.log.live.lock().unwrap_or_else(|e| e.into_inner());
            if !set.remove(&self.id) {
                self.log.double.store(true, SeqCst);
            }
        }
        if self.bomb && !std::thread::panicking() {
            panic_any(Injected);
        }
    }
}

fn ids(v: &StackVec<Tracked, CAP>) -> Vec<u32> {
    v.iter().map(|t| t.id).collect()
}

fn run_vec_case(seed: u64, steps: usize) {
    let mut rng = Rng::new(seed);
    let log = Arc::new(Log::default());
    let mut v: StackVec<Tracked, CAP> = StackVec::new();
    let mut model: Vec<u32> = Vec::new();

    for _ in 0..steps {
        let op = rng.below(11);
        let res = match op {
            0 => guarded(|| {
                let t = Tracked::new(&log, &mut rng);
                let id = t.id;
                let ok = v.try_push(t).is_some();
                assert_eq!(ok, model.len() < CAP);
                if ok {
                    model.push(id);
                }
            }),
            1 => guarded(|| {
                let r = v.try_pop();
                assert_eq!(r.as_ref().map(|t| t.id), model.pop());
            }),
            2 => guarded(|| {
                let i = rng.below(model.len() + 2);
                let t = Tracked::new(&log, &mut rng);
                let id = t.id;
                let ok = v.try_insert(i, t).is_some();
                assert_eq!(ok, i <= model.len() && model.len() < CAP);
                if ok {
                    model.insert(i, id);
                }
            }),
            3 => guarded(|| {
                let i = rng.below(model.len() + 1);
                let r = v.try_remove(i);
                if i < model.len() {
                    let want = model.remove(i);
                    assert_eq!(r.as_ref().map(|t| t.id), Some(want));
                } else {
                    assert!(r.is_none());
                }
            }),
            4 => guarded(|| {
                let i = rng.below(model.len() + 1);
                let r = v.try_swap_remove(i);
                if i < model.len() {
                    let want = model.swap_remove(i);
                    assert_eq!(r.as_ref().map(|t| t.id), Some(want));
                } else {
                    assert!(r.is_none());
                }
            }),
            5 => guarded(|| {
                let k = rng.below(model.len() + 3);
                v.truncate(k);
                model.truncate(k);
            }),
            6 => guarded(|| {
                v.clear();
                model.clear();
            }),
            7 => guarded(|| {
                let mask = rng.next();
                let panic_at = if rng.below(3) == 0 {
                    Some(rng.below(model.len() + 1))
                } else {
                    None
                };
                let mut n = 0usize;
                v.retain(|_| {
                    let i = n;
                    n += 1;
                    if Some(i) == panic_at {
                        panic_any(Injected);
                    }
                    ((mask >> (i % 64)) & 1) == 1
                });
                let mut j = 0usize;
                model.retain(|_| {
                    let keep = ((mask >> (j % 64)) & 1) == 1;
                    j += 1;
                    keep
                });
            }),
            8 => guarded(|| {
                let k = rng.below(4);
                let src: Vec<Tracked> = (0..k).map(|_| Tracked::new(&log, &mut rng)).collect();
                let old = model.clone();
                let ok = v.try_extend_from_slice(&src).is_some();
                assert_eq!(ok, k <= CAP - old.len());
                if ok {
                    assert_eq!(v.len(), old.len() + k);
                    assert_eq!(&ids(&v)[..old.len()], &old[..]);
                    model = ids(&v);
                } else {
                    assert_eq!(ids(&v), old);
                }
            }),
            9 => guarded(|| {
                let c = v.clone();
                assert_eq!(c.len(), v.len());
                assert_eq!(c.len(), model.len());
            }),
            _ => guarded(|| {
                let mut it = core::mem::take(&mut v).into_iter();
                let n = rng.below(model.len() + 1);
                for _ in 0..n {
                    if rng.below(2) == 0 {
                        let r = it.next();
                        assert_eq!(r.as_ref().map(|t| t.id), Some(model.remove(0)));
                    } else {
                        let r = it.next_back();
                        assert_eq!(r.as_ref().map(|t| t.id), model.pop());
                    }
                    assert_eq!(it.len(), model.len());
                }
                drop(it);
                model.clear();
            }),
        };

        if res.is_none() {
            model = ids(&v);
        } else {
            assert_eq!(ids(&v), model, "contents diverged from model (op {op})");
        }

        assert!(v.len() <= CAP);
        assert!(!log.double.load(SeqCst), "an element was dropped twice (op {op})");
        let have: BTreeSet<u32> = model.iter().copied().collect();
        assert_eq!(have.len(), model.len(), "duplicate element ids (op {op})");
        assert_eq!(
            live(&log),
            have,
            "live set != vec contents (leak or stray drop, op {op})"
        );
    }

    let _ = guarded(|| drop(v));
    assert!(!log.double.load(SeqCst), "double drop during final drop");
    assert!(live(&log).is_empty(), "elements leaked after final drop");
}

#[test]
fn vec_differential() {
    install_hook();
    for seed in 0..seeds() {
        run_vec_case(seed, steps());
    }
}

const CHARS: [char; 6] = ['a', 'z', '\u{e9}', '\u{20ac}', '\u{1F600}', '\0'];

fn pick(rng: &mut Rng) -> char {
    CHARS[rng.below(CHARS.len())]
}

fn rand_str(rng: &mut Rng, max_chars: usize) -> String {
    let n = rng.below(max_chars + 1);
    (0..n).map(|_| pick(rng)).collect()
}

fn run_string_case(seed: u64, steps: usize) {
    const N: usize = 16;
    let mut rng = Rng::new(seed);
    let mut s = StackString::<N>::new();
    let mut m = String::new();

    for _ in 0..steps {
        match rng.below(7) {
            0 => {
                let c = pick(&mut rng);
                let ok = s.try_push(c).is_some();
                assert_eq!(ok, m.len() + c.len_utf8() <= N);
                if ok {
                    m.push(c);
                }
            }
            1 => {
                let t = rand_str(&mut rng, 4);
                let ok = s.try_push_str(&t).is_some();
                assert_eq!(ok, m.len() + t.len() <= N);
                if ok {
                    m.push_str(&t);
                }
            }
            2 => {
                let i = rng.below(m.len() + 3);
                let c = pick(&mut rng);
                let ok = s.try_insert(i, c).is_some();
                assert_eq!(ok, m.is_char_boundary(i) && m.len() + c.len_utf8() <= N);
                if ok {
                    m.insert(i, c);
                }
            }
            3 => {
                let i = rng.below(m.len() + 3);
                let t = rand_str(&mut rng, 3);
                let ok = s.try_insert_str(i, &t).is_some();
                assert_eq!(ok, m.is_char_boundary(i) && m.len() + t.len() <= N);
                if ok {
                    m.insert_str(i, &t);
                }
            }
            4 => assert_eq!(s.try_pop(), m.pop()),
            5 => {
                let k = rng.below(m.len() + 3);
                if k >= m.len() || m.is_char_boundary(k) {
                    s.truncate(k);
                    m.truncate(k);
                }
            }
            _ => {
                s.clear();
                m.clear();
            }
        }
        assert_eq!(s.as_str(), m.as_str());
        assert_eq!(s.len(), m.len());
        assert!(core::str::from_utf8(s.as_bytes()).is_ok());
    }
}

#[test]
fn string_differential() {
    for seed in 0..seeds() {
        run_string_case(seed, steps());
    }
}

#[cfg(feature = "std")]
#[test]
fn string_io_write() {
    use std::io::Write;

    const POOL: [u8; 12] = [0x61, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80, 0xFF, 0x80];

    for seed in 0..seeds() {
        let mut rng = Rng::new(seed ^ 0xABCD);

        let mut s = StackString::<12>::new();
        let mut m = String::new();
        for _ in 0..steps() / 4 {
            let chunk = rand_str(&mut rng, 5);
            let avail = 12 - m.len();
            let r = s.write(chunk.as_bytes()).unwrap();
            let mut exp = chunk.len().min(avail);
            while exp > 0 && !chunk.is_char_boundary(exp) {
                exp -= 1;
            }
            assert_eq!(r, exp);
            m.push_str(&chunk[..exp]);
            assert_eq!(s.as_str(), m.as_str());
            if r == 0 {
                s.clear();
                m.clear();
            }
        }

        let mut t = StackString::<8>::new();
        for _ in 0..steps() {
            let len = rng.below(6);
            let bytes: Vec<u8> = (0..len).map(|_| POOL[rng.below(POOL.len())]).collect();
            let _ = t.write(&bytes);
            assert!(core::str::from_utf8(t.as_bytes()).is_ok());
            if t.is_full() {
                t.clear();
            }
        }
    }
}

#[test]
fn degenerate_sizes() {
    let mut z = StackVec::<(), 4>::new();
    for _ in 0..4 {
        z.push(());
    }
    assert!(z.try_push(()).is_none());
    assert_eq!(z.clone().len(), 4);
    assert!(z.try_extend_from_slice(&[()]).is_none());

    let mut e = StackVec::<u8, 0>::new();
    assert!(e.try_push(1).is_none());
    assert!(e.try_pop().is_none());
    assert!(e.try_insert(0, 1).is_none());
    let empty: [u8; 0] = [];
    assert_eq!(e.as_slice(), &empty[..]);

    let mut s = StackString::<0>::new();
    assert!(s.try_push('a').is_none());
    assert!(s.try_push_str("").is_some());
    assert!(s.try_pop().is_none());
    assert_eq!(s.as_str(), "");
}
