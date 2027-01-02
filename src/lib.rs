//! # Succinct data structures in Rust
//!
//! Sucds is a collection of [succinct data structures](https://en.wikipedia.org/wiki/Succinct_data_structure),
//! powerful tools to store a variety of data structures in compressed space and
//! quickly perform operations on the compressed data.
//!
//! ## Features
//!
//! - **Curated collection:** Data structures in five categories are provided,
//!   focusing on those with competitive advantages.
//! - **Consistent interfaces:** Data structures in the same category share traits
//!   such as `Access`, `Rank`, and `Select`, and are easily replaceable.
//! - **Safe interfaces:** The data structures are used through safe APIs,
//!   and unsafe code is confined to a few internal parts.
//! - **Memory-mapped files:** Data structures can be loaded from a [memory-mapped file](#memory-mapped-files)
//!   in constant time without copying their arrays.
//! - **Pure Rust:** The implementation is written in pure Rust, with optional `no_std` support.
//!
//! ## Data structures
//!
//! The data structures provided in this crate are categorized as follows:
//!
//! - [Integer vectors](crate::int_vectors)
//! - [Bit vectors](crate::bit_vectors)
//! - [Monotone-increasing integer sequences](crate::mii_sequences)
//! - [Character sequences](crate::char_sequences)
//! - [Balanced parentheses](crate::parentheses)
//!
//! The descriptions for each category are available in the corresponding module.
//!
//! Throughout this document, we write $`\log_2`$ with $`\lg`$.
//!
//! ## Example
//!
//! ```
//! use sucds::bit_vectors::{Rank, Rank9Sel, Select};
//! use sucds::int_vectors::{Access, DacsOpt};
//!
//! # fn main() -> sucds::Result<()> {
//! // Bit vector with rank/select indexes.
//! let bv = Rank9Sel::from_bits([true, false, false, true]).select1_hints();
//! assert_eq!(bv.rank1(3), Some(1)); // Number of ones in bv[0..3]
//! assert_eq!(bv.select1(1), Some(3)); // Position of the 1st one (0-origin)
//!
//! // Compressed integer vector.
//! let iv = DacsOpt::from_slice(&[5u64, 0, 100000, 334], None)?;
//! assert_eq!(iv.access(2), Some(100000));
//! # Ok(())
//! # }
//! ```
//!
//! ## Serialization/deserialization
//!
//! All the data structures can be serialized or deserialized through the `Serializable` trait,
//! which is defined on the [`Read`](crate::io::Read) and [`Write`](crate::io::Write) traits
//! in the [`io`] module.
//! With the `std` feature (enabled by default), those traits are re-exports of `std::io`,
//! and any reader or writer of the standard library can be used as usual.
//!
//! ```
//! use sucds::int_vectors::DacsOpt;
//! use sucds::Serializable;
//!
//! # fn main() -> sucds::Result<()> {
//! let iv = DacsOpt::from_slice(&[5u64, 0, 100000, 334], None)?;
//! let mut bytes = vec![];
//! iv.serialize_into(&mut bytes)?;
//! assert_eq!(iv, DacsOpt::deserialize_from(&bytes[..])?);
//! # Ok(())
//! # }
//! ```
//!
//! ### Memory-mapped files
//!
//! Data structures can also be deserialized from [`serial::Bytes`] without copying their arrays,
//! through [`Serializable::deserialize_from_bytes()`] and
//! [`Serializable::deserialize_from_bytes_unchecked()`].
//! With [`Bytes::from_owner()`](serial::Bytes::from_owner), the bytes can be a memory-mapped file
//! (e.g., `memmap2::Mmap`), which the deserialized data structure keeps alive.
//! The unchecked variant loads the data in constant time, skipping the consistency checks
//! that scan the whole data.
//!
//! ```
//! use std::fs::File;
//!
//! use memmap2::Mmap;
//! use sucds::bit_vectors::{Rank, Rank9Sel};
//! use sucds::serial::Bytes;
//! use sucds::Serializable;
//!
//! let bv = Rank9Sel::from_bits([true, false, false, true]);
//! let mut buf = vec![];
//! bv.serialize_into(&mut buf).unwrap();
//! let path = std::env::temp_dir().join("sucds_doc_mmap.bin");
//! std::fs::write(&path, &buf).unwrap();
//!
//! // SAFETY: The file is not modified while mapped.
//! let mmap = unsafe { Mmap::map(&File::open(&path).unwrap()).unwrap() };
//! let mut bytes = Bytes::from_owner(mmap);
//! let other = Rank9Sel::deserialize_from_bytes_unchecked(&mut bytes).unwrap();
//! assert_eq!(other.rank1(4), Some(2));
//! ```
//!
//! Note that:
//!
//! - The file must not be modified or truncated while mapped; otherwise, the behavior is undefined.
//! - The arrays are shared only if the bytes start at an 8-byte boundary, which memory maps satisfy,
//!   and the machine is little-endian. Otherwise, they are copied.
//! - Queries on a data structure from the unchecked variant may panic if the file is corrupted.
//! - Modifying a loaded data structure (e.g., [`BitVector::set_bit()`](bit_vectors::BitVector::set_bit))
//!   copies its arrays into the heap.
//!
//! ## `no_std` support
//!
//! This crate supports `no_std` environments by disabling the default `std` feature,
//! although the `alloc` crate is always required.
//! Two things differ from the default build:
//!
//! - Readers and writers are limited to the byte containers available in `alloc`,
//!   i.e., [`Vec<u8>`](alloc::vec::Vec) and `&mut [u8]` for writing and `&[u8]` for reading.
//! - [`SucdsError`] does not implement `std::error::Error`, and its `Io` variant holds
//!   [`io::Error`] defined in this crate instead of `std::io::Error`.
//!
//! ## `intrinsics` feature
//!
//! Primitive bit operations in the [`broadword`] module are implemented with broadword
//! techniques by default.
//! Enabling the `intrinsics` feature replaces them with the equivalent operations of
//! the standard library, which can be compiled into dedicated CPU instructions.
//! Building with `RUSTFLAGS="-C target-cpu=native"` is recommended in that case.
//!
//! ## Portability
//!
//! This library is tuned for 64-bit machines but also runs on 32-bit ones, where
//! the broadword operations are emulated and each data structure holds less than
//! $`2^{32}`$ bits or integers.
//!
//! The serialization format is independent of the pointer width, since [`usize`]
//! and [`isize`] are stored as 64-bit little-endian integers. Deserialization fails
//! with [`SucdsError::InvalidArgument`] if a stored value does not fit in [`usize`]
//! of the machine.
#![deny(missing_docs)]
#![cfg_attr(not(feature = "std"), no_std)]

#[macro_use]
extern crate alloc;

/// Tests the code examples in README.md.
#[cfg(all(doctest, feature = "std"))]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;

pub mod bit_vectors;
pub mod broadword;
pub mod char_sequences;
pub mod errors;
pub mod int_vectors;
mod intrinsics;
pub mod io;
pub mod mii_sequences;
pub mod parentheses;
pub mod serial;
mod storage;
pub mod utils;

pub use errors::SucdsError;
pub use serial::Serializable;

/// Result type for this crate.
///
/// The error type is [`SucdsError`], defined in this crate.
pub type Result<T> = core::result::Result<T, SucdsError>;

// NOTE(kampersanda): We should not use `get()` because it has been already used in most std
// containers with different type annotations.
