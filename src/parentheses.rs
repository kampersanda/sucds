//! Top module for balanced parentheses.
//!
//! # Introduction
//!
//! A sequence of *balanced parentheses* is a bit vector where the bit `1` is an opening parenthesis `(`
//! and the bit `0` is a closing one `)`, and every opening parenthesis has a matching closing one.
//! It represents an ordinal tree of $`n`$ nodes in $`2n`$ bits:
//! each node is a pair of matching parentheses that encloses the pairs of its children.
//! More generally, it represents an ordered forest, where each top-level pair is the root of a tree.
//! For example, `()()` is a forest of two single-node trees.
//!
//! Let $`B = (b_0, b_1, \dots, b_{u-1}) \in \{0, 1\}^{u}`$ be a sequence of balanced parentheses.
//! The *excess* at position $`i`$ is the number of opening parentheses minus
//! the number of closing ones in $`b_0, b_1, \dots, b_{i-1}`$,
//! which is never negative and is zero at $`i = u`$.
//! Our sequences support the following queries:
//!
//! - $`\textrm{FindClose}(i)`$ returns the position of the closing parenthesis matching the opening one at $`i`$.
//! - $`\textrm{FindOpen}(i)`$ returns the position of the opening parenthesis matching the closing one at $`i`$.
//! - $`\textrm{Enclose}(i)`$ returns the position of the opening parenthesis of the pair enclosing the one at $`i`$,
//!   i.e., the parent node, or none if the node is a root.
//! - $`\textrm{Excess}(i)`$ returns the excess at position $`i`$.
//! - $`\textrm{ExcessRMQ}(i, j)`$ returns the leftmost position of the minimum excess in positions $`[i, j)`$.
//!
//! # Data structures
//!
//! The implementations provided in this crate are summarized below:
//!
//! | Implementation | FindClose/FindOpen/Enclose | Excess | ExcessRMQ | Memory (bits) |
//! | --- | :-: | :-: | :-: | :-: |
//! | [`BpVector`] | $`O(\lg u)`$ | $`O(1)`$ | $`O(\lg u)`$ | $`u + o(u)`$ |
//!
//! Since there is only one implementation, we do not provide traits for the queries.
//!
//! ## Range-min trees
//!
//! [`BpVector`] builds on [`Rank9Sel`](crate::bit_vectors::Rank9Sel) and adds the minimum excess
//! of every block and a min-tree over superblocks, which allows the queries to skip large regions.
//! Since it is also a bit vector, it implements [`Access`](crate::bit_vectors::Access),
//! [`Rank`](crate::bit_vectors::Rank), and [`Select`](crate::bit_vectors::Select).
//!
//! # Examples
//!
//! ```
//! # fn main() -> sucds::Result<()> {
//! use sucds::parentheses::BpVector;
//!
//! // (()(()))
//! let bp = BpVector::from_bits([true, true, false, true, true, false, false, false])?;
//!
//! assert_eq!(bp.find_close(0), Some(7));
//! assert_eq!(bp.find_open(5), Some(4));
//! assert_eq!(bp.enclose(4), Some(3));
//! assert_eq!(bp.excess(5), Some(3));
//! assert_eq!(bp.excess_rmq(2..7), Some((3, 1)));
//! # Ok(())
//! # }
//! ```
//!
//! [`BpVector`] also supports ordered forests, i.e., sequences with multiple top-level pairs.
//! [`BpVector::enclose`] returns [`None`] for each root.
//!
//! ```
//! # fn main() -> sucds::Result<()> {
//! use sucds::parentheses::BpVector;
//!
//! // ()()
//! let bp = BpVector::from_bits([true, false, true, false])?;
//!
//! assert_eq!(bp.find_close(0), Some(1));
//! assert_eq!(bp.find_close(2), Some(3));
//! assert_eq!(bp.enclose(0), None);
//! assert_eq!(bp.enclose(2), None);
//! # Ok(())
//! # }
//! ```
pub mod bp_vector;

pub use bp_vector::BpVector;
