use crate::internal::{define_variants, empty_collection};

use core::{
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    mem::{self, MaybeUninit},
    ops::{Deref, DerefMut, Index, IndexMut},
    ptr, slice,
};

/// A stack-allocated vector with a fixed capacity.
pub struct StackVec<T, const CAP: usize> {
    /// The underlying storage for elements, allocated on the stack.
    buf: [MaybeUninit<T>; CAP],

    /// The current number of initialized elements in the vector.
    len: usize,
}

impl<T, const CAP: usize> StackVec<T, CAP> {
    /// Drops the elements in `start..self.len` and sets `self.len` to `start`.
    ///
    /// The new length is committed before any destructor runs, so an element
    /// whose `Drop` panics cannot leave already-dropped elements inside `0..len`.
    /// `drop_in_place` on the slice keeps dropping the remaining elements while
    /// unwinding, so nothing is leaked either.
    #[inline]
    fn drop_tail(&mut self, start: usize) {
        debug_assert!(start <= self.len);
        let tail_len = self.len - start;
        self.len = start;
        // SAFETY: `start <= CAP`, so the pointer stays inside the buffer.
        let first = unsafe { self.as_mut_ptr().add(start) };
        // SAFETY: `start..start + tail_len` were initialized elements, and they
        //         are no longer counted by `self.len`.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(first, tail_len)) };
    }

    /// Creates a new [`StackVec`].
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let vec = StackVec::<i32, 8>::new();
    /// assert_eq!(vec.len(), 0);
    /// assert_eq!(vec.capacity(), 8);
    /// assert!(vec.is_empty());
    /// assert!(!vec.is_full());
    /// assert_eq!(vec.as_slice(), &[]);
    /// ```
    #[must_use]
    #[inline]
    pub const fn new() -> Self {
        empty_collection!(CAP)
    }

    /// Clears the vector, dropping all initialized elements if necessary,
    /// and resets the length to zero.
    ///
    /// For types `T` that implement [`Copy`] or do not require [`Drop`], this is
    /// effectively just setting `len = 0` without running any destructors.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    ///
    /// vec.clear();
    /// assert_eq!(vec.len(), 0);
    /// assert!(vec.is_empty());
    /// ```
    #[inline]
    pub fn clear(&mut self) {
        self.drop_tail(0);
    }

    /// Returns the current length.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// assert_eq!(vec.len(), 0);
    /// vec.push(1);
    /// assert_eq!(vec.len(), 1);
    /// ```
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns the capacity.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let v = StackVec::<i32, 16>::new();
    /// assert_eq!(v.capacity(), 16);
    /// ```
    #[expect(clippy::inline_always, reason = "this method is trivial")]
    #[inline(always)]
    #[must_use]
    pub const fn capacity(&self) -> usize {
        CAP
    }

    /// Returns the remaining capacity.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 5>::new();
    /// assert_eq!(vec.remaining_capacity(), 5);
    ///
    /// vec.push(1);
    /// vec.push(2);
    /// assert_eq!(vec.remaining_capacity(), 3);
    ///
    /// vec.extend_from_slice(&[3, 4, 5]);
    /// assert_eq!(vec.remaining_capacity(), 0);
    /// assert!(vec.is_full());
    /// ```
    #[must_use]
    #[inline]
    pub const fn remaining_capacity(&self) -> usize {
        CAP - self.len
    }

    /// Returns `true` if the vector is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// assert!(vec.is_empty());
    /// vec.push(1);
    /// assert!(!vec.is_empty());
    /// ```
    #[must_use]
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` if the vector is at full capacity.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 2>::new();
    /// assert!(!vec.is_full());
    /// vec.push(1);
    /// vec.push(2);
    /// assert!(vec.is_full());
    /// ```
    #[must_use]
    #[inline]
    pub const fn is_full(&self) -> bool {
        self.len >= CAP
    }

    /// Returns a raw pointer to the vector's buffer.
    ///
    /// The pointer is valid for reads of `self.len()` elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// let ptr = vec.as_ptr();
    /// // SAFETY: ptr points to initialized element at index 0
    /// let first = unsafe { ptr.read() };
    /// assert_eq!(first, 1);
    ///
    /// // SAFETY: computing pointer offset within bounds (len = 3)
    /// let ptr_1 = unsafe { ptr.add(1) };
    /// // SAFETY: ptr_1 points to initialized element at index 1
    /// let second = unsafe { ptr_1.read() };
    /// assert_eq!(second, 2);
    ///
    /// // SAFETY: computing pointer offset within bounds (len = 3)
    /// let ptr_2 = unsafe { ptr.add(2) };
    /// // SAFETY: ptr_2 points to initialized element at index 2
    /// let third = unsafe { ptr_2.read() };
    /// assert_eq!(third, 3);
    /// ```
    #[expect(clippy::inline_always, reason = "this method is trivial")]
    #[must_use]
    #[inline(always)]
    pub const fn as_ptr(&self) -> *const T {
        self.buf.as_ptr().cast::<T>()
    }

    /// Returns a mutable raw pointer to the vector's buffer.
    ///
    /// Using the pointer may be unsafe if:
    /// - you write to memory beyond the current length without later calling [`Self::set_len`]
    /// - you read from uninitialized elements (i.e. indices >= `self.len()`)
    /// - you overwrite an element and break its invariants (e.g. leaving a partially dropped object)
    ///
    /// For safe mutable access, use [`Self::as_mut_slice`] instead.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// let ptr = vec.as_mut_ptr();
    /// // SAFETY: ptr points to initialized element at index 0
    /// unsafe { ptr.write(10) };
    ///
    /// let ptr = vec.as_mut_ptr();
    /// // SAFETY: computing pointer offset within bounds (len = 3)
    /// let ptr_2 = unsafe { ptr.add(2) };
    /// // SAFETY: ptr_2 points to initialized element at index 2
    /// unsafe { ptr_2.write(30) };
    ///
    /// assert_eq!(vec.as_slice(), &[10, 2, 30]);
    /// ```
    ///
    /// *Incorrect* usage:
    ///
    /// ```rust,no_run
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 4>::new();
    /// vec.push(1);
    ///
    /// unsafe {
    ///     let ptr = vec.as_mut_ptr();
    ///
    ///     // Writing beyond initialized length without updating len
    ///     let out_of_bounds = ptr.add(3); // UB: index 3 is uninitialized
    ///     out_of_bounds.write(99); // Undefined Behavior! ⚠️
    ///
    ///     // Append an element without updating the length
    ///     let untracked = ptr.add(1);
    ///     untracked.write(42); // Undefined Behavior! ⚠️
    ///
    ///     // Overwriting a live element incorrectly (e.g., if it were a Drop type)
    ///     ptr.write(100); // UB if old value had invariants or resources
    /// }
    /// ```
    #[expect(clippy::inline_always, reason = "this method is trivial")]
    #[must_use]
    #[inline(always)]
    pub const fn as_mut_ptr(&mut self) -> *mut T {
        self.buf.as_mut_ptr().cast::<T>()
    }

    /// Forces the length of the vector.
    ///
    /// # Safety
    ///
    /// Calling this function when any of the following conditions are **`true`** is **undefined behavior**:
    /// - `new_len > CAP`
    /// - `self.buf` up to `new_len` are not all initialized.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// let ptr = vec.as_mut_ptr();
    ///
    /// // SAFETY: writing to ptr initializes the first element
    /// unsafe { ptr.write(10) };
    ///
    /// // SAFETY: computing pointer offset within bounds (capacity = 8)
    /// let ptr_1 = unsafe { ptr.add(1) };
    /// // SAFETY: writing to ptr_1 initializes the second element
    /// unsafe { ptr_1.write(20) };
    ///
    /// // SAFETY: computing pointer offset within bounds (capacity = 8)
    /// let ptr_2 = unsafe { ptr.add(2) };
    /// // SAFETY: writing to ptr_2 initializes the third element
    /// unsafe { ptr_2.write(30) };
    ///
    /// // SAFETY: we initialized 3 elements, so it's safe to set len = 3
    /// unsafe { vec.set_len(3) };
    ///
    /// assert_eq!(vec.as_slice(), &[10, 20, 30]);
    /// ```
    #[inline]
    pub const unsafe fn set_len(&mut self, new_len: usize) {
        debug_assert!(new_len <= CAP, "buffer capacity exceeded");
        self.len = new_len;
    }

    /// Truncates the vector to the specified length.
    ///
    /// Does nothing if `len >= self.len()`.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// vec.truncate(2);
    /// assert_eq!(vec.len(), 2);
    /// assert_eq!(vec[0], 1);
    /// assert_eq!(vec[1], 2);
    ///
    /// vec.truncate(10);
    /// assert_eq!(vec.len(), 2);
    /// ```
    #[inline]
    pub fn truncate(&mut self, len: usize) {
        if len > self.len {
            return;
        }
        self.drop_tail(len);
    }

    /// Returns the contents as a slice.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.extend_from_slice(&[1, 2, 3]);
    /// assert_eq!(vec.as_slice(), &[1, 2, 3]);
    /// ```
    #[must_use]
    #[inline]
    pub const fn as_slice(&self) -> &[T] {
        // SAFETY: First self.len elements are initialized
        unsafe { slice::from_raw_parts(self.as_ptr(), self.len) }
    }

    /// Returns the contents as a mutable slice.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.extend_from_slice(&[1, 2, 3]);
    /// let slice = vec.as_mut_slice();
    /// slice[1] = 42;
    /// assert_eq!(vec[1], 42);
    /// ```
    #[must_use]
    #[inline]
    pub const fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: First self.len elements are initialized
        unsafe { slice::from_raw_parts_mut(self.as_mut_ptr(), self.len) }
    }

    /// Returns an iterator over the slice.
    ///
    /// The iterator yields all items from start to end.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    ///  let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// let sum: i32 = vec.iter().sum();
    /// assert_eq!(sum, 6);
    /// ```
    #[inline]
    pub fn iter(&self) -> slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    /// Returns an iterator that allows modifying each value.
    ///
    /// The iterator yields all items from start to end.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    ///  let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// for x in vec.iter_mut() {
    ///     *x *= 2;
    /// }
    /// assert_eq!(vec[0], 2);
    /// assert_eq!(vec[1], 4);
    /// assert_eq!(vec[2], 6);
    /// ```
    #[inline]
    pub fn iter_mut(&mut self) -> slice::IterMut<'_, T> {
        self.as_mut_slice().iter_mut()
    }

    /// Retains only elements that satisfy the predicate.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.extend_from_slice(&[1, 2, 3, 4, 5]);
    ///
    /// // Keep only numbers greater than 2
    /// vec.retain(|x| *x > 2);
    /// assert_eq!(vec.as_slice(), &[3, 4, 5]);
    ///
    /// // Keep all (no-op)
    /// vec.retain(|_| true);
    /// assert_eq!(vec.as_slice(), &[3, 4, 5]);
    ///
    /// // Remove all
    /// vec.retain(|_| false);
    /// assert!(vec.is_empty());
    /// ```
    #[inline]
    pub fn retain<F>(&mut self, mut f: F)
    where
        F: FnMut(&mut T) -> bool,
    {
        struct BackshiftOnDrop<'vec, T, const CAP: usize> {
            vec: &'vec mut StackVec<T, CAP>,
            processed: usize,
            deleted: usize,
            original_len: usize,
        }

        impl<T, const CAP: usize> Drop for BackshiftOnDrop<'_, T, CAP> {
            fn drop(&mut self) {
                if self.deleted > 0 {
                    let base = self.vec.as_mut_ptr();
                    // SAFETY: processed and processed - deleted are both
                    //         within bounds of the buffer.
                    let src = unsafe { base.add(self.processed) };
                    // SAFETY: see above.
                    let dst = unsafe { base.add(self.processed - self.deleted) };
                    // SAFETY: the unprocessed tail is still initialized and
                    //         the destination range is inside the buffer.
                    //         src/dst derive from a single reborrow, so
                    //         neither invalidates the other.
                    unsafe {
                        ptr::copy(src, dst, self.original_len - self.processed);
                    }
                }
                self.vec.len = self.original_len - self.deleted;
            }
        }

        // Both the predicate and a removed element's `Drop` are user code and
        // may unwind. Retire the whole buffer up front and let a guard restore
        // a correct length on every exit path, so a duplicated or
        // already-dropped slot can never stay inside `0..len`.
        let original_len = self.len;
        self.len = 0;

        let mut g = BackshiftOnDrop {
            vec: self,
            processed: 0,
            deleted: 0,
            original_len,
        };

        while g.processed < original_len {
            let base = g.vec.as_mut_ptr();

            // SAFETY: processed < original_len, so this element is initialized.
            let ptr = unsafe { base.add(g.processed) };
            // SAFETY: ptr points to a valid initialized element.
            let elem = unsafe { &mut *ptr };

            if f(elem) {
                if g.deleted > 0 {
                    // SAFETY: dst is an earlier, already-vacated slot; ptr and dst
                    //         both derive from the same reborrow, so neither
                    //         invalidates the other.
                    let dst = unsafe { base.add(g.processed - g.deleted) };
                    // SAFETY: copying a single initialized element to a vacated slot.
                    unsafe {
                        ptr::copy_nonoverlapping(ptr, dst, 1);
                    }
                }
                g.processed += 1;
            } else {
                // Count the slot out before destroying it, so an unwinding
                // `Drop` leaves the guard with a consistent view.
                g.processed += 1;
                g.deleted += 1;
                // SAFETY: dropping an initialized element that won't be kept.
                unsafe {
                    ptr::drop_in_place(ptr);
                }
            }
        }
        // `g`'s `Drop` commits the final length.
    }

    // index
    define_variants! {
        fn index(self: &Self, index: usize) -> &T,

        normal_brief: "Returns a reference to the element at `index`",
        try_brief: "Attempts to return a reference to the element at `index`",
        unchecked_brief_suffix: "without bounds checking",
        ub_conditions: {
            index >= self.len() => "index out of bounds",
        },
        prefixes: {
            normal: {pub const},
            unchecked: {pub const},
            try: {pub const},
        },
        unchecked_fn: get_unchecked,
        try_fn: get,
        body: {
            // SAFETY: Caller guarantees index < self.len
            let ptr = unsafe { self.buf.as_ptr().add(index) };
            // SAFETY: Creating reference to initialized element
            let elem_ref = unsafe { &*ptr };
            // SAFETY: Element at index is initialized
            unsafe { elem_ref.assume_init_ref() }
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.extend_from_slice(&[10, 20, 30]);
                ///
                /// assert_eq!(*vec.index(0), 10);
                /// assert_eq!(*vec.index(1), 20);
                /// assert_eq!(*vec.index(2), 30);
                /// ```
                ///
                /// Panics on out-of-bounds:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                /// let mut vec = StackVec::<i32, 8>::new();
                ///
                /// // this will panic at runtime
                /// vec.index(0);
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(10);
                /// vec.push(20);
                /// vec.push(30);
                ///
                /// assert_eq!(vec.get(0), Some(&10));
                /// assert_eq!(vec.get(10), None);
                /// ```
            }
        }
    }

    // index_mut
    define_variants! {
        fn index_mut(self: &mut Self, index: usize) -> &mut T,

        normal_brief: "Returns a mutable reference to the element at `index`",
        try_brief: "Attempts to return a mutable reference to the element at `index`",
        unchecked_brief_suffix: "without bounds checking",
        ub_conditions: {
            index >= self.len() => "index out of bounds",
        },
        prefixes: {
            normal: {pub const},
            unchecked: {pub const},
            try: {pub const},
        },
        unchecked_fn: get_unchecked_mut,
        try_fn: get_mut,
        body: {
            // SAFETY: Caller guarantees index < self.len
            let ptr = unsafe { self.buf.as_mut_ptr().add(index) };
            // SAFETY: Creating mutable reference to initialized element
            let elem_ref = unsafe { &mut *ptr };
            // SAFETY: Element at index is initialized
            unsafe { elem_ref.assume_init_mut() }
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.extend_from_slice(&[10, 20, 30]);
                ///
                /// *vec.index_mut(1) = 42;
                /// assert_eq!(vec[1], 42);
                /// ```
                ///
                /// Panics on out-of-bounds:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                /// let mut vec = StackVec::<i32, 8>::new();
                ///
                /// // this will panic at runtime
                /// vec.index_mut(0);
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(10);
                /// vec.push(20);
                /// vec.push(30);
                ///
                /// if let Some(val) = vec.get_mut(1) {
                ///     *val = 42;
                /// }
                /// assert_eq!(vec[1], 42);
                ///
                /// assert_eq!(vec.get_mut(10), None);
                /// ```
            }
        }
    }

    // pop
    define_variants! {
        fn pop(self: &mut Self) -> T,

        normal_brief: "Removes and returns the last element",
        try_brief: "Attempts to remove and return the last element",
        unchecked_brief_suffix: "without bound checking",
        ub_conditions: {
            self.is_empty() => "vector is empty",
        },
        prefixes: {
            normal: {pub const},
            unchecked: {pub const},
            try: {pub const},
        },
        unchecked_fn: pop_unchecked,
        try_fn: try_pop,
        body: {
            self.len -= 1;
            // SAFETY: self.len was > 0, now points to last initialized element
            let ptr = unsafe { self.as_ptr().add(self.len) };
            // SAFETY: Reading from initialized element
            unsafe { ptr.read() }
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(1);
                /// vec.push(2);
                /// vec.push(3);
                ///
                /// assert_eq!(vec.pop(), 3);
                /// assert_eq!(vec.len(), 2);
                /// assert_eq!(vec.pop(), 2);
                /// assert_eq!(vec.pop(), 1);
                /// assert!(vec.is_empty());
                /// ```
                ///
                /// A panic if the vector is empty:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                ///
                /// // this will panic at runtime
                /// vec.pop();
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// assert_eq!(vec.try_pop(), None);
                ///
                /// vec.push(42);
                /// assert_eq!(vec.try_pop(), Some(42));
                /// assert_eq!(vec.try_pop(), None);
                /// ```
            }
        }
    }

    // push
    define_variants! {
        fn push(self: &mut Self, value: T) -> (),

        normal_brief: "Appends a value",
        try_brief: "Attempts to append a value",
        unchecked_brief_suffix: "without bound checking",
        ub_conditions: {
            self.is_full() => "buffer capacity exceeded",
        },
        prefixes: {
            normal: {pub const},
            unchecked: {pub const},
            try: {pub},
        },
        unchecked_fn: push_unchecked,
        try_fn: try_push,
        body: {
            // SAFETY: Caller guarantees self.len < CAP
            let dst = unsafe { self.as_mut_ptr().add(self.len) };
            // SAFETY: Writing to valid uninitialized slot
            unsafe {
                dst.write(value);
            }
            self.len += 1;
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(1);
                /// vec.push(2);
                /// vec.push(3);
                ///
                /// assert_eq!(vec.len(), 3);
                /// assert_eq!(vec[0], 1);
                /// assert_eq!(vec[1], 2);
                /// assert_eq!(vec[2], 3);
                /// ```
                ///
                /// A panic upon overflow:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 2>::new();
                /// vec.push(1);
                /// vec.push(2);
                ///
                /// // this will panic at runtime
                /// vec.push(3);
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 2>::new();
                /// assert!(vec.try_push(1).is_some());
                /// assert!(vec.try_push(2).is_some());
                /// assert!(vec.try_push(3).is_none());
                ///
                /// assert_eq!(vec.len(), 2);
                /// assert_eq!(vec[0], 1);
                /// assert_eq!(vec[1], 2);
                /// ```
            }
        }
    }

    // insert
    define_variants! {
        fn insert(self: &mut Self, index: usize, element: T) -> (),

        normal_brief: "Inserts an element at position `index`, shifting all elements after it",
        try_brief: "Attempts to insert an element at `index`, shifting all elements after it",
        unchecked_brief_suffix: "without bound or capacity checking",
        ub_conditions: {
            index > self.len() => "index out of bounds",
            self.is_full() => "buffer capacity exceeded",
        },
        prefixes: {
            normal: {pub const},
            unchecked: {pub const},
            try: {pub},
        },

        unchecked_fn: insert_unchecked,
        try_fn: try_insert,
        body: {
            // SAFETY: Caller guarantees index <= self.len
            let src = unsafe { self.as_mut_ptr().add(index) };
            // SAFETY: Computing destination for shifted elements
            let shifted_src = unsafe { src.add(1) };
            // SAFETY: Shifting elements right by 1; ranges are valid
            unsafe {
                ptr::copy(src, shifted_src, self.len - index);
            }
            // SAFETY: Writing element to valid position
            unsafe {
                ptr::write(src, element);
            }
            self.len += 1;
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(1);
                /// vec.push(3);
                /// assert_eq!(vec.len(), 2);
                ///
                /// vec.insert(1, 2);
                /// assert_eq!(vec.len(), 3);
                /// assert_eq!(vec[0], 1);
                /// assert_eq!(vec[1], 2);
                /// assert_eq!(vec[2], 3);
                /// ```
                ///
                /// A panic if the index is out of bounds:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(40);
                /// assert_eq!(vec.len(), 1);
                ///
                /// // this will panic at runtime
                /// vec.insert(2, 10);
                /// ```
                ///
                /// A panic upon overflow:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 2>::new();
                /// vec.push(40);
                /// vec.push(50);
                /// assert!(vec.is_full());
                ///
                /// // this will panic at runtime
                /// vec.insert(1, 19);
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 3>::new();
                /// vec.push(10);
                /// vec.push(20);
                ///
                /// assert_eq!(vec.len(), 2);
                ///
                /// // index out of bounds
                /// assert!(vec.try_insert(3, 30).is_none());
                ///
                /// assert!(vec.try_insert(1, 30).is_some());
                /// assert_eq!(vec.len(), 3);
                ///
                /// // vector is full
                /// assert!(vec.try_insert(3, 10).is_none());
                /// ```
            }
        }
    }

    // remove
    define_variants! {
        fn remove(self: &mut Self, index: usize) -> T,

        normal_brief: "Removes and returns the element at `index`",
        try_brief: "Attempts to remove and return the element at `index`",
        unchecked_brief_suffix: "without bounds checking",
        ub_conditions: {
            index >= self.len() => "index out of bounds",
        },
        prefixes: {
            normal: {pub const},
            unchecked: {pub const},
            try: {pub const},
        },
        unchecked_fn: remove_unchecked,
        try_fn: try_remove,
        body: {
            // SAFETY: Caller guarantees index < self.len
            let ptr_to_remove = unsafe { self.as_mut_ptr().add(index) };
            // SAFETY: Reading initialized element at valid index
            let result = unsafe { ptr::read(ptr_to_remove) };
            // SAFETY: Computing source pointer for shift
            let src = unsafe { ptr_to_remove.add(1) };
            // SAFETY: Shifting remaining elements left by 1
            unsafe {
                ptr::copy(src, ptr_to_remove, self.len - index - 1);
            }
            self.len -= 1;
            result
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(1);
                /// vec.push(2);
                /// vec.push(3);
                ///
                /// let removed = vec.remove(1);
                /// assert_eq!(removed, 2);
                /// assert_eq!(vec.len(), 2);
                /// assert_eq!(vec[0], 1);
                /// assert_eq!(vec[1], 3);
                /// ```
                ///
                /// A panic if the index is out of bounds:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(1);
                ///
                /// // this will panic at runtime
                /// vec.remove(1);
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(10);
                ///
                /// assert_eq!(vec.try_remove(0), Some(10));
                /// assert_eq!(vec.try_remove(0), None);
                /// ```
            }
        }
    }

    // swap_remove
    define_variants! {
        fn swap_remove(self: &mut Self, index: usize) -> T,

        normal_brief: "Removes and returns the element at `index` **without** shifting, replacing it with the last element (swap remove)",
        try_brief: "Attempts to remove and return the element at `index` **without** shifting, replacing it with the last element (swap remove)",
        unchecked_brief_suffix: "without bound checking",
        ub_conditions: {
            index >= self.len() => "index out of bounds",
        },
        prefixes: {
            normal: {pub const},
            unchecked: {pub const},
            try: {pub const},
        },
        unchecked_fn: swap_remove_unchecked,
        try_fn: try_swap_remove,
        body: {
            // SAFETY: Caller guarantees index < self.len
            let dst = unsafe { self.as_mut_ptr().add(index) };
            // SAFETY: Reading initialized element at valid index
            let result = unsafe { ptr::read(dst) };
            self.len -= 1;
            if index != self.len {
                // SAFETY: Computing pointer to last element
                let last_ptr = unsafe { self.as_ptr().add(self.len) };
                // SAFETY: Reading last element after decrementing len
                let last = unsafe { last_ptr.read() };
                // SAFETY: Writing to previously read position
                unsafe {
                    ptr::write(dst, last);
                }
            }
            result
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(1);
                /// vec.push(2);
                /// vec.push(3);
                /// vec.push(4);
                ///
                /// // remove middle element
                /// let removed = vec.swap_remove(1);
                /// assert_eq!(removed, 2);
                /// assert_eq!(vec.len(), 3);
                /// assert_eq!(vec[0], 1);
                /// assert_eq!(vec[1], 4);
                /// assert_eq!(vec[2], 3);
                ///
                /// // remove last element
                /// let removed_last = vec.swap_remove(2);
                /// assert_eq!(removed_last, 3);
                /// assert_eq!(vec.len(), 2);
                /// assert_eq!(vec[0], 1);
                /// assert_eq!(vec[1], 4);
                /// ```
                ///
                /// A panic if the index is out of bounds:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 4>::new();
                /// vec.push(10);
                ///
                /// // this will panic at runtime
                /// vec.swap_remove(1);
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.extend_from_slice(&[1, 2, 3]);
                ///
                /// assert_eq!(vec.try_swap_remove(1), Some(2));
                /// assert_eq!(vec.as_slice(), &[1, 3]);
                ///
                /// assert_eq!(vec.try_swap_remove(10), None);
                /// ```
            }
        }
    }
}

impl<T: Clone, const CAP: usize> StackVec<T, CAP> {
    // extend_from_slice
    define_variants! {
        fn extend_from_slice(self: &mut Self, slice: &[T]) -> (),

        normal_brief: "Extends the vector from a slice",
        try_brief: "Attempts to extend the vector from a slice",
        unchecked_brief_suffix: "without capacity checking",
        ub_conditions: {
            slice.len() > CAP - self.len() => "buffer capacity exceeded",
        },
        prefixes: {
            normal: {pub},
            unchecked: {pub},
            try: {pub},
        },
        unchecked_fn: extend_from_slice_unchecked,
        try_fn: try_extend_from_slice,
        body: {
            for item in slice {
                let cloned = item.clone();
                // SAFETY: caller guarantees `slice.len() <= CAP - self.len()`, so a slot is free
                unsafe {
                    self.push_unchecked(cloned);
                }
            }
        },
        examples: {
            normal: {
                /// Basic usage:
                ///
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 8>::new();
                /// vec.push(1);
                /// vec.extend_from_slice(&[2, 3, 4]);
                ///
                /// assert_eq!(vec.len(), 4);
                /// assert_eq!(vec[0], 1);
                /// assert_eq!(vec[1], 2);
                /// assert_eq!(vec[2], 3);
                /// assert_eq!(vec[3], 4);
                /// ```
                ///
                /// A panic upon overflow:
                ///
                /// ```should_panic
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 4>::new();
                /// vec.extend_from_slice(&[1, 2, 3, 4, 5]);
                /// ```
            }
            try: {
                /// ```
                /// use stack_collections::StackVec;
                ///
                /// let mut vec = StackVec::<i32, 4>::new();
                /// vec.push(1);
                ///
                /// assert!(vec.try_extend_from_slice(&[2, 3]).is_some());
                /// assert_eq!(vec.len(), 3);
                ///
                /// assert!(vec.try_extend_from_slice(&[4, 5]).is_none());
                /// assert_eq!(vec.len(), 3);
                /// ```
            }
        }
    }
}

impl<T, const CAP: usize> Default for StackVec<T, CAP> {
    /// Returns a new empty `StackVec<T, CAP>`.
    ///
    /// This is equivalent to [`Self::new`].
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const CAP: usize> Drop for StackVec<T, CAP> {
    /// Drops the vector, cleaning up all initialized elements.
    ///
    /// This ensures that all elements stored in the vector are properly dropped
    /// when the vector goes out of scope.
    #[inline]
    fn drop(&mut self) {
        self.drop_tail(0);
    }
}

impl<'vec, T, const CAP: usize> IntoIterator for &'vec StackVec<T, CAP> {
    type Item = &'vec T;
    type IntoIter = slice::Iter<'vec, T>;

    /// Converts the vector into an owning iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// let collected: Vec<_> = vec.into_iter().collect();
    /// assert_eq!(collected, vec![1, 2, 3]);
    /// ```
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'vec, T, const CAP: usize> IntoIterator for &'vec mut StackVec<T, CAP> {
    type Item = &'vec mut T;
    type IntoIter = slice::IterMut<'vec, T>;

    /// Converts the vector into a mutable iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// for x in &mut vec {
    ///     *x *= 2;
    /// }
    ///
    /// let collected: Vec<_> = vec.iter().copied().collect();
    /// assert_eq!(collected, vec![2, 4, 6]);
    /// ```
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

/// Owning iterator for [`StackVec`]: supports double-ended iteration and is exact-size.
pub struct IntoIter<T, const CAP: usize> {
    /// The current front index of the iterator.
    start: usize,

    /// The current back index of the iterator.
    end: usize,

    /// The owned vector being iterated.
    v: StackVec<T, CAP>,
}

impl<T, const CAP: usize> Iterator for IntoIter<T, CAP> {
    type Item = T;

    /// Returns the next element in the iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// let mut iter = vec.into_iter();
    /// assert_eq!(iter.next(), Some(1));
    /// assert_eq!(iter.next(), Some(2));
    /// assert_eq!(iter.next(), Some(3));
    /// assert_eq!(iter.next(), None);
    /// ```
    #[inline]
    fn next(&mut self) -> Option<T> {
        (self.start < self.end).then(|| {
            let idx = self.start;
            self.start += 1;
            // SAFETY: idx is within range [start, end) which are valid initialized elements
            let elem = unsafe { self.v.buf.get_unchecked(idx) };
            // SAFETY: Taking ownership of initialized element
            unsafe { elem.assume_init_read() }
        })
    }

    /// Returns the remaining number of elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.extend_from_slice(&[1, 2, 3, 4, 5]);
    ///
    /// let mut iter = vec.into_iter();
    /// assert_eq!(iter.size_hint(), (5, Some(5)));
    /// iter.next();
    /// assert_eq!(iter.size_hint(), (4, Some(4)));
    /// iter.next_back();
    /// assert_eq!(iter.size_hint(), (3, Some(3)));
    /// ```
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.end - self.start;
        (rem, Some(rem))
    }
}

impl<T, const CAP: usize> DoubleEndedIterator for IntoIter<T, CAP> {
    /// Returns the next element from the back of the iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// let mut iter = vec.into_iter();
    /// assert_eq!(iter.next(), Some(1));
    /// assert_eq!(iter.next_back(), Some(3));
    /// assert_eq!(iter.next(), Some(2));
    /// assert_eq!(iter.next(), None);
    /// ```
    #[inline]
    fn next_back(&mut self) -> Option<T> {
        (self.start < self.end).then(|| {
            self.end -= 1;
            let idx = self.end;
            // SAFETY: idx is within range [start, end) which are valid initialized elements
            let elem_ptr = unsafe { self.v.buf.get_unchecked(idx) };
            // SAFETY: elem_ptr points to an initialized element that we are taking ownership of
            unsafe { elem_ptr.assume_init_read() }
        })
    }
}

impl<T, const CAP: usize> ExactSizeIterator for IntoIter<T, CAP> {}

impl<T, const CAP: usize> Drop for IntoIter<T, CAP> {
    /// Drops the iterator, cleaning up any remaining unyielded elements.
    ///
    /// This ensures that elements not consumed by the iterator are properly dropped.
    #[inline]
    fn drop(&mut self) {
        // Drop any remaining elements that weren't yielded. `self.v.len` is 0
        // (see `into_iter`), so `StackVec::drop` does not drop them again, even
        // when one of these destructors panics.
        let remaining = self.end - self.start;
        // SAFETY: `start <= end <= CAP`, so the pointer stays inside the buffer.
        let first = unsafe { self.v.as_mut_ptr().add(self.start) };
        // SAFETY: `start..end` are initialized elements that have not been
        //         yielded, and the inner vector does not own them.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(first, remaining)) };
    }
}

impl<T, const CAP: usize> IntoIterator for StackVec<T, CAP> {
    type Item = T;
    type IntoIter = IntoIter<T, CAP>;

    /// Converts the vector into an owning iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.push(2);
    /// vec.push(3);
    ///
    /// let collected: Vec<_> = vec.into_iter().collect();
    /// assert_eq!(collected, vec![1, 2, 3]);
    /// ```
    #[inline]
    fn into_iter(mut self) -> Self::IntoIter {
        // The iterator owns the elements from here on: `start..end` tracks them,
        // so the inner vector must not drop them.
        let len = mem::replace(&mut self.len, 0);
        IntoIter {
            start: 0,
            end: len,
            v: self,
        }
    }
}

impl<T, const CAP: usize> Deref for StackVec<T, CAP> {
    type Target = [T];

    /// Returns the contents as a slice.
    ///
    /// This is equivalent to [`Self::as_slice`].
    ///
    #[inline]
    fn deref(&self) -> &Self::Target {
        Self::as_slice(self)
    }
}

impl<T, const CAP: usize> DerefMut for StackVec<T, CAP> {
    /// Returns the contents as a mutable slice.
    ///
    /// This is equivalent to [`Self::as_mut_slice`].
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        Self::as_mut_slice(self)
    }
}

impl<T, const CAP: usize> AsRef<[T]> for StackVec<T, CAP> {
    /// Returns the contents as a slice.
    ///
    /// This is equivalent to [`Self::as_slice`].
    #[inline]
    fn as_ref(&self) -> &[T] {
        self
    }
}

impl<T, const CAP: usize> AsMut<[T]> for StackVec<T, CAP> {
    /// Returns the contents as a mutable slice.
    ///
    /// This is equivalent to [`Self::as_mut_slice`].
    #[inline]
    fn as_mut(&mut self) -> &mut [T] {
        &mut *self
    }
}

impl<T: fmt::Debug, const CAP: usize> fmt::Debug for StackVec<T, CAP> {
    /// Formats the contents.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.extend_from_slice(&[1, 2, 3]);
    ///
    /// assert_eq!(format!("{:?}", vec), "[1, 2, 3]");
    /// ```
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl<T: PartialEq, const CAP: usize> PartialEq for StackVec<T, CAP> {
    /// Checks if two vectors are equal element by element.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let v1: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    /// let v2: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    /// let v3: StackVec<i32, 8> = [1, 2, 4].iter().copied().collect();
    ///
    /// assert_eq!(v1, v2);
    /// assert_ne!(v1, v3);
    /// ```
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq, const CAP: usize> Eq for StackVec<T, CAP> {}

impl<T: PartialOrd, const CAP: usize> PartialOrd for StackVec<T, CAP> {
    /// Performs lexicographic ordering on the vector contents.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let v1: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    /// let v2: StackVec<i32, 8> = [1, 2, 4].iter().copied().collect();
    /// let v3: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    ///
    /// assert!(v1 < v2);
    /// assert!(v2 > v1);
    /// assert!(v1 <= v3);
    /// assert!(v1 >= v3);
    /// ```
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        (**self).partial_cmp(&**other)
    }
}

impl<T: Ord, const CAP: usize> Ord for StackVec<T, CAP> {
    /// Compares two vectors lexicographically.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let v1: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    /// let v2: StackVec<i32, 8> = [1, 2, 4].iter().copied().collect();
    ///
    /// assert!(v1 < v2);
    /// assert!(v2 > v1);
    /// assert!(v1 <= v1.clone());
    /// assert!(v1 >= v1.clone());
    /// ```
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        (**self).cmp(&**other)
    }
}

impl<T: Hash, const CAP: usize> Hash for StackVec<T, CAP> {
    /// Hashes the vector contents.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    /// use core::hash::{Hash, Hasher};
    ///
    /// // simple no_std hasher
    /// struct MyTestHasher {
    ///     hash: u64,
    /// }
    ///
    /// impl Hasher for MyTestHasher {
    ///     fn write(&mut self, bytes: &[u8]) {
    ///         for &byte in bytes {
    ///             self.hash = self.hash.wrapping_add(byte as u64);
    ///         }
    ///     }
    ///     fn finish(&self) -> u64 {
    ///         self.hash
    ///     }
    /// }
    ///
    /// let v1: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    /// let v2: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    ///
    /// let mut hasher1 = MyTestHasher { hash: 0 };
    /// let mut hasher2 = MyTestHasher { hash: 0 };
    ///
    /// v1.hash(&mut hasher1);
    /// v2.hash(&mut hasher2);
    ///
    /// assert_eq!(hasher1.finish(), hasher2.finish());
    /// ```
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

impl<T: Clone, const CAP: usize> Clone for StackVec<T, CAP> {
    /// Creates a copy of the vector.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let v1: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    /// let v2 = v1.clone();
    ///
    /// assert_eq!(v1, v2);
    ///
    /// // works for zero-sized types as well
    /// let mut v3 = StackVec::<(), 8>::new();
    /// v3.push(());
    /// v3.push(());
    /// v3.push(());
    ///
    /// let v4 = v3.clone();
    /// assert_eq!(v4.len(), 3);
    /// ```
    #[inline]
    fn clone(&self) -> Self {
        let mut out = Self::new();
        // SAFETY: `self.len() <= CAP`, which is also `out`'s capacity, and `out` is empty
        unsafe { out.extend_from_slice_unchecked(self.as_slice()) };
        out
    }
}

impl<T: Clone, const CAP: usize> TryFrom<&[T]> for StackVec<T, CAP> {
    type Error = &'static str;

    /// Attempts to create a vector from a slice.
    ///
    /// Returns an error if the slice length exceeds the stack capacity.
    ///
    /// # Examples
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let v = StackVec::<i32, 8>::try_from(&[1, 2, 3][..]).unwrap();
    /// assert_eq!(v.len(), 3);
    /// assert_eq!(v[0], 1);
    /// assert_eq!(v[1], 2);
    /// assert_eq!(v[2], 3);
    ///
    /// let result = StackVec::<i32, 2>::try_from(&[1, 2, 3][..]);
    /// assert!(result.is_err());
    /// ```
    #[inline]
    fn try_from(slice: &[T]) -> Result<Self, Self::Error> {
        if slice.len() > CAP {
            return Err("value length exceeds capacity");
        }

        let mut vec = Self::new();
        // SAFETY: just checked `slice.len() <= CAP`, and `vec` is empty
        unsafe { vec.extend_from_slice_unchecked(slice) };
        Ok(vec)
    }
}

impl<T, const CAP: usize> FromIterator<T> for StackVec<T, CAP> {
    /// Creates a vector from an iterator.
    ///
    /// # Panics
    ///
    /// A panic if the iterator produces more than `CAP` elements.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let v: StackVec<i32, 8> = [1, 2, 3].iter().copied().collect();
    /// assert_eq!(v.len(), 3);
    /// assert_eq!(v[0], 1);
    /// ```
    ///
    /// A panic upon overflow
    /// ```should_panic
    /// use stack_collections::StackVec;
    ///
    /// // this will panic at runtime
    /// let v: StackVec<i32, 2> = [1, 2, 3].iter().copied().collect();
    /// ```
    #[inline]
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut vec = Self::new();
        for item in iter {
            assert!(vec.len < CAP, "buffer capacity exceeded in FromIterator");
            // SAFETY: We just verified vec.len < CAP
            unsafe { vec.push_unchecked(item) }
        }
        vec
    }
}

impl<T, const CAP: usize> Extend<T> for StackVec<T, CAP> {
    /// Extends the vector with elements from an iterator.
    ///
    /// # Panics
    ///
    /// A panic if adding all elements would exceed capacity.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 8>::new();
    /// vec.push(1);
    /// vec.extend([2, 3, 4].iter().copied());
    /// assert_eq!(vec.as_slice(), &[1, 2, 3, 4]);
    /// ```
    ///
    /// Extending zero-sized types:
    ///
    /// ```
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<(), 8>::new();
    /// vec.extend_from_slice(&[(), (), ()]);
    /// assert_eq!(vec.len(), 3);
    /// ```
    ///
    /// A panic upon overflow:
    ///
    /// ```should_panic
    /// use stack_collections::StackVec;
    ///
    /// let mut vec = StackVec::<i32, 3>::new();
    ///
    /// // this will panic at runtime
    /// vec.extend([1, 2, 3, 4].iter().copied());
    /// ```
    #[inline]
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        for item in iter {
            assert!(self.len < CAP, "buffer capacity exceeded in extend");
            // SAFETY: We just verified self.len < CAP
            unsafe { self.push_unchecked(item) }
        }
    }
}

impl<T, const CAP: usize> Index<usize> for StackVec<T, CAP> {
    type Output = T;

    /// Returns a reference to the element at `index`.
    ///
    /// Equivalent to [`Self::index`].
    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        Self::index(self, index)
    }
}

impl<T, const CAP: usize> IndexMut<usize> for StackVec<T, CAP> {
    /// Returns a mutable reference to the element at `index`.
    ///
    /// Equivalent to [`Self::index_mut`].
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        Self::index_mut(self, index)
    }
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use super::*;
    use alloc::sync::Arc;
    use core::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn insert_at_boundaries() {
        let mut vec = StackVec::<i32, 8>::new();

        vec.insert(0, 1_i32);
        assert_eq!(vec[0], 1_i32);

        vec.insert(0, 0_i32);
        assert_eq!(vec.as_slice(), &[0_i32, 1_i32]);

        vec.insert(2, 2);
        assert_eq!(vec.as_slice(), &[0_i32, 1_i32, 2_i32]);
    }

    #[test]
    fn retain_with_drops() {
        struct DropCounter(i32, Arc<AtomicUsize>);
        impl Drop for DropCounter {
            fn drop(&mut self) {
                self.1.fetch_add(1, Ordering::SeqCst);
            }
        }

        let counter = Arc::new(AtomicUsize::new(0));
        let mut vec = StackVec::<DropCounter, 8>::new();
        vec.push(DropCounter(1, Arc::clone(&counter)));
        vec.push(DropCounter(2, Arc::clone(&counter)));
        vec.push(DropCounter(3, Arc::clone(&counter)));
        vec.push(DropCounter(4, Arc::clone(&counter)));

        vec.retain(|dc| (dc.0 & 1_i32) == 0);

        assert_eq!(vec.len(), 2);
        assert_eq!(counter.load(Ordering::SeqCst), 2);

        drop(vec);
        assert_eq!(counter.load(Ordering::SeqCst), 4);
    }

    #[test]
    fn truncate_drop() {
        struct DropCounter(Arc<AtomicUsize>);
        impl Drop for DropCounter {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::SeqCst);
            }
        }

        let counter = Arc::new(AtomicUsize::new(0));
        let mut vec = StackVec::<DropCounter, 4>::new();
        vec.push(DropCounter(Arc::clone(&counter)));
        vec.push(DropCounter(Arc::clone(&counter)));
        vec.push(DropCounter(Arc::clone(&counter)));

        vec.truncate(1);
        assert_eq!(counter.load(Ordering::SeqCst), 2);

        vec.clear();
        assert_eq!(counter.load(Ordering::SeqCst), 3);
    }

    #[test]
    fn main_drop() {
        struct DropCounter(Arc<AtomicUsize>);
        impl Drop for DropCounter {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::SeqCst);
            }
        }

        let counter = Arc::new(AtomicUsize::new(0));
        {
            let mut vec = StackVec::<DropCounter, 4>::new();
            vec.push(DropCounter(Arc::clone(&counter)));
            vec.push(DropCounter(Arc::clone(&counter)));
            vec.push(DropCounter(Arc::clone(&counter)));

            // At this point, nothing is dropped yet
            assert_eq!(counter.load(Ordering::SeqCst), 0);
        } // vec goes out of scope here
        assert_eq!(counter.load(Ordering::SeqCst), 3);
    }

    #[test]
    fn into_iter_partial_drop() {
        struct DropCounter(Arc<AtomicUsize>);
        impl Drop for DropCounter {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::SeqCst);
            }
        }

        let counter = Arc::new(AtomicUsize::new(0));
        let mut vec = StackVec::<DropCounter, 8>::new();
        vec.push(DropCounter(Arc::clone(&counter)));
        vec.push(DropCounter(Arc::clone(&counter)));
        vec.push(DropCounter(Arc::clone(&counter)));

        let mut iter = vec.into_iter();
        iter.next();

        drop(iter);
        assert_eq!(counter.load(Ordering::SeqCst), 3);
    }

    /// A panic in `retain` must not leave a duplicated or already-destroyed
    /// slot inside `0..len`.
    #[cfg(feature = "std")]
    #[test]
    fn retain_panicking_predicate() {
        extern crate std;
        use core::panic::AssertUnwindSafe;
        use std::panic::catch_unwind;

        struct DropCounter(i32, Arc<AtomicUsize>);
        impl Drop for DropCounter {
            fn drop(&mut self) {
                self.1.fetch_add(1, Ordering::SeqCst);
            }
        }

        let counter = Arc::new(AtomicUsize::new(0));
        let mut vec = StackVec::<DropCounter, 8>::new();
        for i in 0..4_i32 {
            vec.push(DropCounter(i, Arc::clone(&counter)));
        }

        // Reject element 0 so the next kept one is compacted forward, then
        // unwind on element 2 before the length is committed.
        let r = catch_unwind(AssertUnwindSafe(|| {
            vec.retain(|e| {
                assert_ne!(e.0, 2_i32, "predicate panics");
                e.0 != 0_i32
            });
        }));
        assert!(r.is_err(), "the predicate should have panicked");

        drop(vec);

        // Four elements exist. Fewer drops mean a leak, which is sound; more
        // mean a value was destroyed twice.
        let drops = counter.load(Ordering::SeqCst);
        assert!(drops <= 4, "{drops} drops for 4 elements");
    }

    /// The same, with the panic coming from a removed element's `Drop`.
    #[cfg(feature = "std")]
    #[test]
    fn retain_panicking_element_drop() {
        extern crate std;
        use core::cell::Cell;
        use core::panic::AssertUnwindSafe;
        use std::panic::catch_unwind;

        std::thread_local! {
            static ARMED: Cell<bool> = const { Cell::new(false) };
        }

        struct Boom(i32, Arc<AtomicUsize>);
        impl Drop for Boom {
            fn drop(&mut self) {
                self.1.fetch_add(1, Ordering::SeqCst);
                assert!(!ARMED.replace(false), "element Drop panics");
            }
        }

        let counter = Arc::new(AtomicUsize::new(0));
        let mut vec = StackVec::<Boom, 8>::new();
        for i in 0..4_i32 {
            vec.push(Boom(i, Arc::clone(&counter)));
        }

        ARMED.set(true);
        let r = catch_unwind(AssertUnwindSafe(|| {
            vec.retain(|e| e.0 != 1_i32);
        }));
        ARMED.set(false);
        assert!(r.is_err(), "the armed Drop should have panicked");

        drop(vec);

        let drops = counter.load(Ordering::SeqCst);
        assert!(drops <= 4, "{drops} drops for 4 elements");
    }

    /// An element whose `Drop` panics when its flag is set, unless the thread is
    /// already panicking.
    #[cfg(feature = "std")]
    struct PanicOnDrop(bool, Arc<AtomicUsize>);

    #[cfg(feature = "std")]
    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            extern crate std;

            self.1.fetch_add(1, Ordering::SeqCst);
            assert!(!self.0 || std::thread::panicking(), "element Drop panics");
        }
    }

    /// Four elements; the one at index `boom` panics when dropped.
    #[cfg(feature = "std")]
    fn panic_on_drop_vec(boom: usize, counter: &Arc<AtomicUsize>) -> StackVec<PanicOnDrop, 8> {
        let mut vec = StackVec::new();
        for i in 0..4 {
            vec.push(PanicOnDrop(i == boom, Arc::clone(counter)));
        }
        vec
    }

    /// A panic in an element's `Drop` during `clear` must not leave dropped
    /// elements inside `0..len`; the other elements are still dropped.
    #[cfg(feature = "std")]
    #[test]
    fn clear_panicking_element_drop() {
        extern crate std;
        use core::panic::AssertUnwindSafe;
        use std::panic::catch_unwind;

        let counter = Arc::new(AtomicUsize::new(0));
        let mut vec = panic_on_drop_vec(1, &counter);

        let r = catch_unwind(AssertUnwindSafe(|| vec.clear()));
        assert!(r.is_err(), "the element Drop should have panicked");
        assert_eq!(vec.len(), 0);
        assert_eq!(counter.load(Ordering::SeqCst), 4);

        drop(vec);
        assert_eq!(counter.load(Ordering::SeqCst), 4);
    }

    /// The same for `truncate`: the kept prefix stays, the tail is gone.
    #[cfg(feature = "std")]
    #[test]
    fn truncate_panicking_element_drop() {
        extern crate std;
        use core::panic::AssertUnwindSafe;
        use std::panic::catch_unwind;

        let counter = Arc::new(AtomicUsize::new(0));
        let mut vec = panic_on_drop_vec(2, &counter);

        let r = catch_unwind(AssertUnwindSafe(|| vec.truncate(1)));
        assert!(r.is_err(), "the element Drop should have panicked");
        assert_eq!(vec.len(), 1);
        assert_eq!(counter.load(Ordering::SeqCst), 3);

        drop(vec);
        assert_eq!(counter.load(Ordering::SeqCst), 4);
    }

    /// Dropping a partly consumed owning iterator whose remaining element
    /// panics in `Drop` must drop every element exactly once.
    #[cfg(feature = "std")]
    #[test]
    fn into_iter_panicking_element_drop() {
        extern crate std;
        use core::panic::AssertUnwindSafe;
        use std::panic::catch_unwind;

        let counter = Arc::new(AtomicUsize::new(0));
        let vec = panic_on_drop_vec(2, &counter);

        let mut iter = vec.into_iter();
        drop(iter.next());
        assert_eq!(counter.load(Ordering::SeqCst), 1);

        let r = catch_unwind(AssertUnwindSafe(|| drop(iter)));
        assert!(r.is_err(), "the element Drop should have panicked");
        assert_eq!(counter.load(Ordering::SeqCst), 4);
    }

    #[test]
    fn extend_from_slice_calls_clone() {
        static CLONES: AtomicUsize = AtomicUsize::new(0);
        struct Counted(u8);
        impl Clone for Counted {
            fn clone(&self) -> Self {
                CLONES.fetch_add(1, Ordering::SeqCst);
                Self(self.0)
            }
        }

        let mut v = StackVec::<Counted, 4>::new();
        v.extend_from_slice(&[Counted(1), Counted(2)]);
        let w = v.clone();
        assert_eq!(w.len(), 2);
        assert_eq!(CLONES.load(Ordering::SeqCst), 4);
    }

    #[test]
    fn zst_extend_overflow_is_rejected() {
        let mut v = StackVec::<(), 8>::new();
        v.push(());
        let huge = [(); usize::MAX];
        assert!(v.try_extend_from_slice(&huge).is_none());
        assert_eq!(v.len(), 1);
    }

    #[cfg(feature = "std")]
    #[test]
    fn panicking_clone_in_extend_is_consistent() {
        extern crate std;
        use core::panic::AssertUnwindSafe;
        use std::panic::catch_unwind;

        struct Bomb(bool, Arc<AtomicUsize>);
        impl Clone for Bomb {
            fn clone(&self) -> Self {
                assert!(!self.0, "clone panics");
                Self(self.0, Arc::clone(&self.1))
            }
        }
        impl Drop for Bomb {
            fn drop(&mut self) {
                self.1.fetch_add(1, Ordering::SeqCst);
            }
        }

        let counter = Arc::new(AtomicUsize::new(0));
        let src = [
            Bomb(false, Arc::clone(&counter)),
            Bomb(false, Arc::clone(&counter)),
            Bomb(true, Arc::clone(&counter)),
        ];
        let mut v = StackVec::<Bomb, 8>::new();
        let r = catch_unwind(AssertUnwindSafe(|| v.extend_from_slice(&src)));
        assert!(r.is_err());
        assert_eq!(v.len(), 2);
        drop(v);
        assert_eq!(counter.load(Ordering::SeqCst), 2);
        drop(src);
        assert_eq!(counter.load(Ordering::SeqCst), 5);
    }
}

#[cfg(kani)]
mod verification {
    use super::*;

    #[kani::proof]
    #[kani::unwind(8)]
    fn ops_match_model() {
        let mut v = StackVec::<u8, 4>::new();
        let mut m = [0_u8; 4];
        let mut n = 0_usize;

        for _ in 0..4 {
            let op: u8 = kani::any();
            let i: usize = kani::any();
            let x: u8 = kani::any();

            match op % 6 {
                0 => {
                    let r = v.try_push(x);
                    if n < 4 {
                        assert!(r.is_some());
                        m[n] = x;
                        n += 1;
                    } else {
                        assert!(r.is_none());
                    }
                }
                1 => {
                    let r = v.try_pop();
                    if n > 0 {
                        n -= 1;
                        assert_eq!(r, Some(m[n]));
                    } else {
                        assert_eq!(r, None);
                    }
                }
                2 => {
                    let r = v.try_insert(i, x);
                    if i <= n && n < 4 {
                        assert!(r.is_some());
                        let mut j = n;
                        while j > i {
                            m[j] = m[j - 1];
                            j -= 1;
                        }
                        m[i] = x;
                        n += 1;
                    } else {
                        assert!(r.is_none());
                    }
                }
                3 => {
                    let r = v.try_remove(i);
                    if i < n {
                        assert_eq!(r, Some(m[i]));
                        let mut j = i;
                        while j + 1 < n {
                            m[j] = m[j + 1];
                            j += 1;
                        }
                        n -= 1;
                    } else {
                        assert_eq!(r, None);
                    }
                }
                4 => {
                    let r = v.try_swap_remove(i);
                    if i < n {
                        assert_eq!(r, Some(m[i]));
                        n -= 1;
                        m[i] = m[n];
                    } else {
                        assert_eq!(r, None);
                    }
                }
                _ => {
                    v.truncate(i);
                    if i < n {
                        n = i;
                    }
                }
            }

            assert!(v.len() <= 4);
            assert_eq!(v.len(), n);
            assert_eq!(v.as_slice(), &m[..n]);
        }
    }
}
