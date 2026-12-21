# Archive Audit Summary

- Total files: 9724
- Total `.lean` files: 9664
- Total `.lean` LOC: 2,503,356

## Top-level & Build Files

### `lean-toolchain`
```
leanprover/lean4:v4.33.0

```

### `README.md`
```
# QQRH · Rebuilding the RH endpoint

This source snapshot corresponds to the declaration graph for
`QQRHPrimeRootArithmetic.PartA.partAB : RiemannHypothesis`.
The original entry point is [Combined.lean](qqrh-part-a/QQRH_PartA/Combined.lean)
in module `QQRH_PartA.Combined`. The source revision is
`4548d32bd2f8ce716880247637b24e21cdf6623e` of `randogelist/attack-on-stokes`.

## Independent build

Use Lean **4.33.0** with its matching Lake, preferably on a case-sensitive
Linux or WSL filesystem. The toolchain is the only external Lean dependency.
If using elan, it may need network access to install the pinned toolchain.
All project packages, Mathlib and the supporting libraries are local to the ZIP.

Extract the whole archive into a fresh directory, keeping the sibling directories
together. For a build from source, use an environment with no prior Lake artifacts
or custom Lean search paths. Open a terminal in **`qqrh-part-a`** and run

```sh
lake --no-cache build '+QQRH_PartA.Combined:leanArts'
```

This selects the exact module and disables build-cache downloads. The archive
omits unrelated targets, including the default aggregate. Keep the included
manifests and use the explicit target above. A first build compiles all of
Mathlib and can take substantial time and disk space.

## What to check

Look for a successful exit and the output from the `#check` and
`#print axioms` commands at the end of the entry point. The earlier inspection
of compiled files reported the following for this declaration.

```text
QQRHPrimeRootArithmetic.PartA.partAB : RiemannHypothesis
[propext, Classical.choice, Quot.sound]
```

The [Mathlib definition](LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/LSeries/RiemannZeta.lean)
is the proposition that a nontrivial zeta zero distinct from 1 has real part 1/2.
For a review of the proof route, see [Part A](qqrh-part-a/QQRH_PartA/main.lean)
and [CapWedge.lean](qqrh-part-a/QQRH_PartA/Spine/CapWedge.lean). The combined
theorem passes the Part B witness to Part A. Part A ignores that argument
and derives RH from cofinal slopes supplied by the project cap.
The source is unchanged so the build reproduces that specific endpoint.

## Contents and checks

[MODULES.tsv](MODULES.tsv) lists all 9,664 source modules in dependency-first
order with their relative paths. Of these, 974 are project modules and 8,690
come from the pinned Mathlib distribution and its supporting libraries.
The earlier 878-module list covered declarations tracked by the exporter.
Rebuilding whole files also requires their other imports.

All 11 Lake packages use local paths. The original configuration files,
[dependency pins](LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json),
15 widget inputs and applicable license notices are included.
There are no compiled Lean files or build caches in the archive.

The packaging checks covered source import reachability, package paths and
compile-time assets. A clean Lean build of this archive remains unverified.

```

## Directory Breakdown (`.lean` files)
| Top Directory | Files | LOC |
| --- | ---: | ---: |
| `LeanCutout` | 9613 | 2,498,756 |
| `qqrh-part-b` | 34 | 3,244 |
| `attack-on-primes` | 4 | 682 |
| `rh-red` | 8 | 453 |
| `qqrh-part-a` | 5 | 221 |

## Largest `.lean` Files (Top 20)
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib.lean`: 8,317 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts.lean`: 1,610 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/MeasureTheory/Measure/MeasureSpace.lean`: 1,546 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Analysis/Asymptotics/Defs.lean`: 1,526 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/CategoryTheory/Sites/Sieves.lean`: 1,506 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Topology/Algebra/Group/Basic.lean`: 1,498 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/MeasureTheory/Integral/SetToL1.lean`: 1,492 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/RingTheory/Ideal/Operations.lean`: 1,490 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/MeasureTheory/VectorMeasure/Basic.lean`: 1,490 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/Set/Lattice.lean`: 1,484 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Group/Defs.lean`: 1,483 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Order/GroupWithZero/Basic.lean`: 1,480 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Module/LocalizedModule/Basic.lean`: 1,477 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/CategoryTheory/Comma/Over/Basic.lean`: 1,476 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/List/Lemmas.lean`: 1,473 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Probability/Process/Stopping.lean`: 1,472 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`: 1,472 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/GroupTheory/OrderOfElement.lean`: 1,472 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean`: 1,471 LOC
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Order/ToIntervalMod.lean`: 1,462 LOC

## Anti-Cheat & Keyword Scan

### `sorry`: 86 hit(s)
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:95: throwError "generated proof contains sorry"`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/Step.lean:62: let tactic ← .unstructured <$> `(tactic| sorry)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/CodeAction/Misc.lean:33: | ``Elab.Term.elabSorry, _ => "sorry"`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/CodeAction/Misc.lean:317: | zero => sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/CodeAction/Misc.lean:318: | succ n ih => sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/CodeAction/Misc.lean:382: "sorry"`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Linter/UnreachableTactic.lean:22: because `trivial` produces no subgoals; you could put `sorry` or `apply I_don't_exist``
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Tactic/Case.lean:75: Recall that `case` closes the goal using `sorry` when `tac` fails,`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Tactic/GeneralizeProofs.lean:502: def List.nthLe {α} (l : List α) (n : ℕ) (_h : n < l.length) : α := sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Util/ProofWanted.lean:707: way no `axiom`/`sorry` is introduced (see the module docstring).`
- `LeanCutout/NativeMathlib/MMSMFoundation/LeanSearchClient/LoogleSyntax.lean:167: sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/LeanSearchClient/Syntax.lean:290: sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/LeanSearchClient/Syntax.lean:317: sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/LeanSearchClient/Syntax.lean:393: sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Algebra/RestrictScalars.lean:64: example : RestrictScalars R S M →ₗ[R] S := sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Algebra/RestrictScalars.lean:69: example [Module R M] [IsScalarTower R S M] : M →ₗ[R] S := sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Algebra/Group/Hom/Defs.lean:222: toFun := foo; map_one' := sorry; map_mul' := sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/CategoryTheory/Category/Basic.lean:149: throwError "The goal does not contain `sorry`"`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/FunLike/Basic.lean:116: lemma do_something {F : Type*} [FunLike F A B] [MyHomClass F A B] (f : F) : sorry :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/FunLike/Basic.lean:117: sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/FunLike/Embedding.lean:121: lemma do_something {F : Type*} [FunLike F A B] [MyEmbeddingClass F A B] (f : F) : sorry := sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/FunLike/Equiv.lean:119: lemma do_something {F : Type*} [EquivLike F A B] [MyIsoClass F A B] (f : F) : sorry := sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/Nat/Init.lean:135: | refl => sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/Nat/Init.lean:136: | le_succ_of_le hle ih => sorry`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Lean/Expr/Basic.lean:394: This is the form produced by the `sorry` term/tactic.`

### `admit`: 13 hit(s)
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/Step.lean:61: preGoal.admit (synthetic := false)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Tactic/Case.lean:74: nor does it admit the goal if `tac` failed.`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Analysis/ODE/PicardLindelof.lean:76: field `f` satisfies the conditions to admit an integral curve `α : ℝ → E` to `f` defined on`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Linter/DeprecatedSyntaxLinter.lean:80: public register_option linter.style.admit : Bool := {`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Linter/DeprecatedSyntaxLinter.lean:82: descr := "enable the admit linter"`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Linter/DeprecatedSyntaxLinter.lean:168: "The `admit` tactic is discouraged: \`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Linter/DeprecatedSyntaxLinter.lean:204: * `admit`, superseded by `sorry` (controlled by `linter.style.admit`)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Linter/DeprecatedSyntaxLinter.lean:212: getLinterValue linter.style.admit (← getLinterOptions) ||`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Linter/DeprecatedSyntaxLinter.lean:230: | ``Lean.Parser.Tactic.tacticAdmit => Linter.logLintIf linter.style.admit stx' msg`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Topology/Algebra/IsUniformGroup/Defs.lean:169: not all topological groups admit a uniform group structure in this sense. This is however the`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Topology/Algebra/IsUniformGroup/Defs.lean:184: not all topological groups admit a uniform group structure in this sense. This is however the`
- `LeanCutout/NativeMathlib/MMSMFoundation/Plausible/Tactic.lean:138: admit. If it gives up or finds a counter-example, it reports an error.`
- `LeanCutout/NativeMathlib/MMSMFoundation/Plausible/Testable.lean:144: silently admit the goal with `sorry` instead of throwing an error.`

### `axiom_decl`: 3 hit(s)
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/LinearCombinationPrime.lean:248: axiom qc : ℚ`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/LinearCombinationPrime.lean:249: axiom hqc : qc = 2*qc`
- `attack-on-primes/PrimeSeedAdmissibility.lean:212: axiom RECORD_SEED_IS_PRIME : Nat.Prime recordSeed`

### `native_decide`: 2 hit(s)
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Data/Nat/Prime/Defs.lean:156: (e.g. in `#eval` or `by native_decide`).`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Linter/DeprecatedSyntaxLinter.lean:178: rargs.push (kind, stx, "Using `native_decide` is not allowed in mathlib: \`

### `implemented_by`: 24 hit(s)
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:26: @[implemented_by tacticMImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:35: @[implemented_by ruleTacImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:45: @[implemented_by singleRuleTacImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:117: @[implemented_by tacGenImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/AddRapp.lean:320: @[implemented_by addRappUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/Data.lean:422: @[implemented_by treeImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:156: @[implemented_by Unsafe.levelsEqualUpToIdsCore]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:365: @[implemented_by Unsafe.exprsEqualUpToIdsCore₁]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:368: @[implemented_by Unsafe.unassignedMVarsEqualUpToIdsCore]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/UnionFind.lean:54: @[implemented_by findRepUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/UnionFind.lean:86: @[implemented_by mergeUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/Array/Basic.lean:204: @[implemented_by scanlMFast]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/Array/Basic.lean:330: @[implemented_by scanrMUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/ByteArray.lean:133: @[implemented_by mapMUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/FloatArray.lean:35: @[implemented_by mapMUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/MLList/Basic.lean:70: @[implemented_by specImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/String/AsciiCasing.lean:47: @[implemented_by beqCaseInsensitiveAsciiOnlyImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/String/AsciiCasing.lean:84: @[implemented_by cmpCaseInsensitiveAsciiOnlyImpl]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/Vector/Basic.lean:74: @[implemented_by scanlMUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/Vector/Basic.lean:119: @[implemented_by scanrMUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Translate/Core.lean:438: @[implemented_by shouldTranslateUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Util/MemoFix.lean:37: @[implemented_by memoFixImpl,`
- `LeanCutout/NativeMathlib/MMSMFoundation/ProofWidgets/Component/HtmlDisplay.lean:54: @[implemented_by evalCommandMHtmlUnsafe]`
- `LeanCutout/NativeMathlib/MMSMFoundation/ProofWidgets/Presentation/Expr.lean:35: @[implemented_by evalExprPresenterUnsafe]`

### `extern`: 0 hit(s)

### `unsafe`: 70 hit(s)
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/Command.lean:82: unsafe some <$> evalConstCheck StatsReport ``StatsReport name`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/Tactic.lean:73: unsafe def elabConfigUnsafe (type : Name) (stx : Syntax) : TermElabM α :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/Tactic.lean:82: unsafe elabConfigUnsafe ``Aesop.Options`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/Tactic.lean:85: unsafe elabConfigUnsafe ``Simp.Config`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/Tactic.lean:88: unsafe elabConfigUnsafe ``Simp.ConfigCtx`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:18: unsafe def tacticMImpl (decl : Name) : RuleTac :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:30: unsafe def ruleTacImpl (decl : Name) : RuleTac := λ input => do`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:39: unsafe def singleRuleTacImpl (decl : Name) : RuleTac :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:76: unsafe def tacGenImpl (decl : Name) : RuleTac := λ input => do`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/AddRapp.lean:87: unsafe def copyGoals (assignedMVars : UnorderedArraySet MVarId)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/AddRapp.lean:158: unsafe def addRappUnsafe (r : AddRapp) : TreeM RappRef := do`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/Data.lean:386: unsafe inductive GoalUnsafe`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/Data.lean:389: unsafe inductive MVarClusterUnsafe`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/Data.lean:392: unsafe inductive RappUnsafe`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/Data.lean:411: unsafe def treeImpl : TreeSpec where`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:127: unsafe def levelsEqualUpToIdsCore (l₁ l₂ : Level) : EqualUpToIdsM Bool :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:134: unsafe def levelsEqualUpToIdsCore' : Level → Level → EqualUpToIdsM Bool`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:172: unsafe def exprsEqualUpToIdsCore₁ (e₁ e₂ : Expr) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:179: unsafe def exprsEqualUpToIdsCore₂ (e₁ e₂ : Expr) : ExprsEqualUpToIdsM Bool :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:201: unsafe def exprsEqualUpToIdsCore₃ : Expr → Expr → ExprsEqualUpToIdsM Bool`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:288: unsafe def localDeclsEqualUpToIdsCore (ldecl₁ ldecl₂ : LocalDecl) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:303: unsafe def localContextsEqualUpToIdsCore (lctx₁ lctx₂ : LocalContext)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:330: unsafe def unassignedMVarsEqualUpToIdsCore (mvarId₁ mvarId₂ : MVarId) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/ByteArray.lean:119: unsafe def mapMUnsafe [Monad m] (a : ByteArray) (f : UInt8 → m UInt8) : m ByteArray :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/FloatArray.lean:21: unsafe def mapMUnsafe [Monad m] (a : FloatArray) (f : Float → m Float) : m FloatArray :=`

### `partial`: 420 hit(s)
- `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Lib/ClassField/HeckeL/HeckeContinuation.lean:181: partial L-function L^S(s, ψ) does not vanish at any real s ≥ 1.`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Forward/State.lean:476: partial def addMatch (cs : ClusterState) (m : Match) : AddM ClusterState := do`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Forward/State.lean:503: partial def addHyp (cs : ClusterState) (slot : Slot) (h : Hyp) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Forward/State.lean:523: partial def addRawHyp (h : RawHyp) (slot : Slot) (cs : ClusterState) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Forward/State.lean:538: partial def addQueuedRawHyps (slot : Slot) (cs : ClusterState) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/RuleExpr.lean:319: partial def «elab» (stx : Syntax) : ElabM Feature :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/RuleExpr.lean:357: partial def «elab» (stx : Syntax) : ElabM RuleExpr :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Frontend/RuleExpr.lean:370: partial def foldBranchesM {m} [Monad m] (f : σ → Feature → m σ) (init : σ)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Index/Basic.lean:25: protected partial def format : IndexingMode → Format`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Index.lean:60: partial def add (r : Rule α) (imode : IndexingMode) (ri : Index α) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Cases.lean:39: partial def cases (target : CasesTarget) (md : TransparencyMode)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Forward.lean:34: partial def makeForwardHypProofs (e : Expr) (patSubst? : Option Substitution)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Saturate.lean:51: partial def saturateCore (rs : LocalRuleSet) (goal : MVarId) : SaturateM MVarId :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Saturate.lean:129: partial def saturateCore (rs : LocalRuleSet) (goal : MVarId) : SaturateM MVarId :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/OptimizeSyntax.lean:19: partial def optimizeFocusRenameI : Syntax → m Syntax`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/OptimizeSyntax.lean:35: private partial def addIdents (acc : Std.HashSet Name) : Syntax → Std.HashSet Name`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/SScript.lean:31: partial def render (script : SScript) : m (Array Syntax.Tactic) := do`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/StructureDynamic.lean:83: partial def structureDynamicCore (preState : Meta.SavedState) (preGoal : MVarId)`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/StructureStatic.lean:39: partial def structureStaticCore (tacticState : TacticState) (script : UScript) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/UScriptToSScript.lean:24: protected partial def toMessageData? : StepTree → Option MessageData`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/UScriptToSScript.lean:37: partial def UScript.toStepTree (s : UScript) : StepTree := Id.run do`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/UScriptToSScript.lean:68: partial def focusableGoals (t : StepTree) : Std.HashMap MVarId Nat :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/UScriptToSScript.lean:82: partial def numSiblings (t : StepTree) : Std.HashMap MVarId Nat :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Script/UScriptToSScript.lean:94: partial def orderedUScriptToSScript (uscript : UScript) (tacticState : TacticState) : CoreM SScript :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Search/ExpandSafePrefix.lean:37: private partial def expandSafePrefixGoal (gref : GoalRef) :`

### `opaque`: 18 hit(s)
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:27: opaque tacticM (decl : Name) : RuleTac`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:36: opaque ruleTac (decl : Name) : RuleTac`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:46: opaque singleRuleTac (decl : Name) : RuleTac`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/RuleTac/Tactic.lean:118: opaque tacGen (decl : Name) : RuleTac`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/AddRapp.lean:321: opaque addRapp : AddRapp → TreeM RappRef`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Tree/Data.lean:423: opaque tree : TreeSpec`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:157: opaque levelsEqualUpToIdsCore (l₁ l₂ : Level) : EqualUpToIdsM Bool`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:366: opaque exprsEqualUpToIdsCore (e₁ e₂ : Expr) : ReaderT GoalContext EqualUpToIdsM Bool`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/EqualUpToIds.lean:369: opaque unassignedMVarsEqualUpToIdsCore (mvarId₁ mvarId₂ : MVarId) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/UnionFind.lean:55: private opaque findRep : USize → UnionFind α → USize × UnionFind α`
- `LeanCutout/NativeMathlib/MMSMFoundation/Aesop/Util/UnionFind.lean:87: opaque merge (x y : α) : UnionFind α → UnionFind α`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Data/MLList/Basic.lean:71: private opaque spec (m) : MLList.Spec m`
- `LeanCutout/NativeMathlib/MMSMFoundation/Batteries/Tactic/PrintOpaques.lean:61: opaque definitions: `System.Platform.getNumBits` and `UInt64.toUSize`. Thus `Std.HashMap.insert``
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Tactic/Translate/Core.lean:439: opaque shouldTranslate (env : Environment) (t : TranslateData) (e : Expr) :`
- `LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Util/Export.lean:29: private opaque MethodsRefPointed : NonemptyType.{0}`
- `LeanCutout/NativeMathlib/MMSMFoundation/ProofWidgets/Component/HtmlDisplay.lean:55: opaque evalCommandMHtml : Term → TermElabM (CommandElabM Html)`
- `LeanCutout/NativeMathlib/MMSMFoundation/ProofWidgets/Component/RefreshComponent.lean:41: private opaque IO.forceThunk (t : Thunk α) : BaseIO α :=`
- `LeanCutout/NativeMathlib/MMSMFoundation/ProofWidgets/Presentation/Expr.lean:36: opaque evalExprPresenter (env : Environment) (opts : Options) (constName : Name) :`

### `ofReduceBool`: 0 hit(s)
