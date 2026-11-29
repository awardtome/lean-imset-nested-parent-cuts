# Edges Between Nested Anchored Parent Sets（嵌套锚定父集之间的多面体边）

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

## Result at a glance（成果概览）

- **Mathematical statement:** At a universal vertex, nested exact parent cuts give a cross edge when the anchoring and shared lower-coordinate conditions in the theorem hold.
- **Proof idea:** Expose the exact-parent layers by collider coordinates, isolate the newly covered subsets, and use separate readings to identify each endpoint in their union.
- **Formal scope:** `SinkEdge.Nested.nested_parent_edge` and `same_anchored_parent_exact_two` check the local edge and exact two-step statement under their stated conditions. These are not unrestricted parent-cut rules.

## Files and reproducibility（源文件与复现）

- **Lean source:** [NestedParentCuts.lean](NestedParentCuts.lean).
- **Archived Lean output:** [verification.txt](verification.txt).
- **Toolchain:** Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. See the reproduction instructions below for the exact command; optional computer searches and simulations are not premises of the Lean proof.
- **Integrity:** Run `sha256sum -c SHA256SUMS` to verify this copy. No claim of publication priority is made. Related literature and proof limitations appear in the detailed notes below.

## Full mathematical notes（完整数学说明）

NestedParentCuts.lean is a standalone Lean source with Mathlib imports.
Its new theorems are in SinkEdge.Nested: nested_layers_exact,
anchored_exact_face, nested_parent_edge, same_anchored_parent_walk_two,
and same_anchored_parent_exact_two.

See proof.md for the mathematical proof and scope. The verification
log records the exact versions and axiom audit. Run in Mathlib v4.24.0
(commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7) with Lean 4.24.0:

    lake exe cache get Mathlib.Analysis.Convex.Extreme Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
    lake env lean /absolute/path/to/NestedParentCuts.lean

For the independent finite certificates, run python3 check_nested.py
from the extracted Search directory. They are not used by Lean.

## Complete reproducibility package（完整复现包）

The [full ZIP](full-reproducibility.zip) includes the supplemental search scripts and logs in their original folders. Extract it before running optional commands referring to those folders.
