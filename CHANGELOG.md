Changelog
---
Major changes from the report, oldest first.

- **2026-07-25** `HS1` - a new invariant stating that any object reference stored in any variable mapping in the configuration refers to an existing object (no dangling object references).

- **2026-07-25** `makeRegion` - regions have a completely separate counter to objects. this decoupling means that we dont run into the following case: object 99 and region 99 exists, object 99 gets dealloc'd, we create a new region, and then its new regionId is again 99, which already exists. this change also then introduces a couple of new helper functions for getting regionIds.

- **2026-07-26** `HS2` - same as `HS1`, but for region references.

- **2026-07-26** updated reachability semantic definitions to more accurately reflect what was said in the report - in particular generalising both region and frame reachability (`RegionReachable`, `FrameReachable`), and then truly matching stack reachability (`StackReachable`) to its definition found in the report.

- **2026-07-27** `CR3` is actually a valid configuration invariant that should be preserved with every operation, not just a corollary from the reachability statements. Deciding on what to do with it... update: for now it sits in `ValidReachableConfig`, but at some point it should be revisited to see if it should be merged in `ValidConfig`.
*Note (2026-12-11): after reviewing with sophia, CR3 is an invariant, but it should be added to the part of S3 to strengthen it.*

- **2026-07-27** `fieldAsgn` - fixed a bug with the lean implementation, where in the case that `x` in `x.f` is a region object, it hadn't previously checked that `x` is from the current frame's region, instead only checking that `x` and `y` are from the same region.

- **2026-07-28** reorganisation - `Mutation.lean` is gone, instead there is a `Mutation` folder, within it is a file for each mutation function, along with a lemma that inverts the function so we get all of its cases for free.

- **2026-07-28** lemmas common to preservation proofs are now extracted to `Gc/Model/Preservation/Common.lean`, although they are also used in `Gc/Reachability/Validity/Preservation`, so it remains to be seen if they will stay there, but for now it is what it is.

- **2026-07-31** the proposed ideas of reachability in the report aren't entirely accurate - their lean formalisation is actually to do with reference chains, so I've renamed them to `_Referencable` instead of `_Reachable`. There is a separate `_Reachable`. The main difference between these two is that whereas `_Referencable` stops as soon as it meets a region reference, `_Reachable` can continue, provided that the region is closed. There is a point to be made here about how separating regions and objects leads to this.

- **2026-08-01** suspended regions - proved that no operation changes the stack-reachability of an object in a suspended frame's region.

- **2026-08-01** `CR3` - proved that every operation preserves `FrameReachable_at_later_frame_implies_FrameReachable_at_frame`, the `Reachable` version of `CR3`.

- **2026-08-02** `ReachableStep` - a step out of a closed region's `RId` now lands on the region's bridge object itself, rather than skipping straight into one of its fields. this makes the bridge hop an explicit edge in a chain.

- **2026-08-02** `CR6` - proved: for a closed region whose `RId` is stack-reachable, an object inside it is stack-reachable iff it is region-reachable. also proved its companion: if a closed region isn't stack-reachable, nothing inside it is.

- **2026-08-11** `Referencable` is deprecated in favour of `Reachable`. `ReachableStep` can do everything `RefStep` can, and can also step into a closed region's bridge object, so `Referencable` is removed from the default build (deleted entirely on 2026-11-26).

- **2026-11-24** lean upgrade - bumped from `v4.29.0-rc6` to `v4.36.0`, with mathlib pinned to its `v4.36.0` tag so `lake update` can no longer silently move it onto a newer toolchain. proofs were only patched for upstream API changes, no statements changed.

- **2026-11-26** cleanup - the deprecated `Referencable` layer is deleted, leaving `Reachable` as the only notion of reachability. `Gc.lean` now imports every top-level module, so a bare `lake build` checks the whole development.

- **2026-11-26** reorganisation - every file now uses the lean module system (`module` / `public import` / `@[expose] public section`), helpers used in a single file are `private`, and imports already brought in transitively are dropped. the proofs went from 20,777 to 7,351 lines: every proof about an operation opens with `obtain ⟨..., rfl⟩ := <op>_cases h`, each operation has one `<op>_loc`-style lemma that the other corollaries derive from, duplicated helpers live in `Gc/Model/Preservation/Common.lean` and `Gc/Reachability/Reachable/Lemmas/Common.lean`, and the argument shared by each operation's two reachability theorems is proved once as `<op>_suspended_reach`. no headline theorem changed its name or statement.

- **2026-11-27** CI - github actions builds the lean project on every push, treating warnings (including `sorry`) as errors.

- **2026-12-11** preservation proofs - `writeup/notes/preservation.tex` is a human-readable proof that every operation preserves `ValidConfig`, with shared preliminaries (invariant statements, heap search, top-frame replacement, resolved references and locations) and one file per operation in `writeup/notes/preservation/`, each starting from its inference rule. it replaces the old `writeup/notes/proofs.tex` theorem catalogue.

- **2026-12-11** writing the preservation proofs up exposed arguments the lean proofs were repeating, so they are now shared through `Gc/Model/Preservation/Common.lean`: the `resolveV` ancestor fact is proved once, and the four heap-search arguments (status update, bridge change, field write, swap) all come from a single lemma about re-inserting a region. this simplifies the `FieldAsgn`, `MakeObjRegion`, `Swap` and `VarAsgn` preservation proofs.
