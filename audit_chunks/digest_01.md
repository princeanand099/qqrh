# Key Spine, Statement & Endgame Files (23 matched)

## `qqrh-part-a/QQRH_PartA/Combined.lean` (79 lines)
```lean
import QQRH_PartA.main
import QQRH_PartA.Spine.CapWedge
import QQRH_PartB.main

/-! Unified check of the frozen Part A and Part B endpoints. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

/-- Apply the exact nested implication to the published Part B theorem. -/
theorem after_partB : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  partA_score PartB.partB

/-- The project cap supplies cofinal slopes independently of the frozen equivalence. -/
theorem partAB : _root_.RiemannHypothesis :=
  after_partB cofinal_of_project_cap

/-- One result records the generic implication, the fixed-score witness,
    the independent cofinal premise and the resulting RH conclusion. -/
theorem unified :
    (∀ K : ℕ → ℕ, CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis)) ∧
    CX_this PartB.score ∧
    RHMaster.CofinalSlopeQQRH ∧
    _root_.RiemannHypothesis :=
  ⟨partA, PartB.partB, cofinal_of_project_cap, partAB⟩

end QQRHPrimeRootArithmetic.PartA

example : ∀ K : ℕ → ℕ, QQRHPrimeRootArithmetic.CX_this K →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.unified.1

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.partA_score

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=
  QQRHPrimeRootArithmetic.PartA.unified.2.1

example : RHMaster.CofinalSlopeQQRH :=
  QQRHPrimeRootArithmetic.PartA.unified.2.2.1

example : _root_.RiemannHypothesis :=
  QQRHPrimeRootArithmetic.PartA.unified.2.2.2

-- Report directly from this module even when Lake restores every import.
#check QQRHPrimeRootArithmetic.PartA.partA
#check QQRHPrimeRootArithmetic.PartA.partA_score
#check QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#check QQRHPrimeRootArithmetic.PartB.partB
#check QQRHPrimeRootArithmetic.PartA.after_partB
#check QQRHPrimeRootArithmetic.PartA.partAB
#check QQRHPrimeRootArithmetic.PartA.unified

#print axioms RHMaster.rh_iff_cofinalSlopeQQRH
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_cofinal
#print axioms QQRHPrimeRootArithmetic.PartA.factor16_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.partA
#print axioms QQRHPrimeRootArithmetic.PartA.partA_score
#print axioms QQRHPrimeRootArithmetic.PartB.jump14
#print axioms QQRHPrimeRootArithmetic.PartB.jump14Infinite
#print axioms QQRHPrimeRootArithmetic.PartB.termRounding
#print axioms QQRHPrimeRootArithmetic.PartB.gaussianBudget_proof
#print axioms RHRed.Box.cap
#print axioms QQRHPrimeRootArithmetic.PartB.lowHeightExclusion
#print axioms QQRHPrimeRootArithmetic.PartB.source_envelope
#print axioms QQRHPrimeRootArithmetic.PartB.wave_uniform
#print axioms QQRHPrimeRootArithmetic.PartB.partB_score_tail
#print axioms QQRHPrimeRootArithmetic.PartB.partB_factor16
#print axioms QQRHPrimeRootArithmetic.PartB.reflectCap
#print axioms QQRHPrimeRootArithmetic.PartB.partB
#print axioms QQRHPrimeRootArithmetic.PartA.allSlopes_of_project_cap
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_project_cap
#print axioms QQRHPrimeRootArithmetic.PartA.after_partB
#print axioms QQRHPrimeRootArithmetic.PartA.partAB
#print axioms QQRHPrimeRootArithmetic.PartA.unified

```

## `qqrh-part-a/QQRH_PartA/main.lean` (46 lines)
```lean
import QQRH_PartA.Spine.Frozen
import QQRH_PartA.Spine.Cofinal
import QQRH_PartB.Spine.Score

/-! Part A. The only Part B module imported here defines the score. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

/-- The requested nested implication. The cofinal premise suffices on its own. -/
theorem partA (K : ℕ → ℕ) :
    CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  fun _ => rh_of_cofinal

/-- The same implication at the frozen §04 score. -/
theorem partA_score :
    CX_this PartB.score → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  partA PartB.score

/-- A separate logical consequence. This direction goes through the RH
    equivalence inside CX_this. It is not the §09 arithmetic argument. -/
theorem cofinal_of_CX_this {K : ℕ → ℕ} (h : CX_this K) :
    RHMaster.CofinalSlopeQQRH :=
  RHMaster.rh_iff_cofinalSlopeQQRH.mp (rh_of_CX_this h)

end QQRHPrimeRootArithmetic.PartA

example : ∀ K : ℕ → ℕ, QQRHPrimeRootArithmetic.CX_this K →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.partA

example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score →
    (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :=
  QQRHPrimeRootArithmetic.PartA.partA_score

#check QQRHPrimeRootArithmetic.PartA.partA
#check QQRHPrimeRootArithmetic.PartA.partA_score
#check QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms RHMaster.rh_iff_cofinalSlopeQQRH
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_cofinal
#print axioms QQRHPrimeRootArithmetic.PartA.factor16_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.rh_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.cofinal_of_CX_this
#print axioms QQRHPrimeRootArithmetic.PartA.partA
#print axioms QQRHPrimeRootArithmetic.PartA.partA_score

```

## `qqrh-part-a/QQRH_PartA/Spine/CapWedge.lean` (67 lines)
```lean
import RHRed.LocalCap
import RHMaster.QQRHClosure

/-!
Project route to all slopes before applying the cofinal criterion.
The source is RHRed.Box.cap, which already excludes right-hand zeros
when used at a suitable scale. This file does not use Part B or CX_this.
-/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA
open RHRed.Box

private theorem re_le_half_of_xi_zero {z : ℂ} (hxi : AWPIRH.xi z = 0) :
    z.re ≤ 1 / 2 := by
  apply le_of_not_gt
  intro hhalf
  have hstrip := AngularMaster.xi_zero_mem_critical_strip hxi
  have hzeta := (AngularMaster.nontrivialZero_of_xi_zero hxi).1
  have hz : z ∈ zeros (|z.im| + 1) := by
    refine ⟨hstrip.1, hstrip.2, by linarith, ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  let δ : ℝ := z.re - 1 / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  let y : ℝ := 4 + 2 / δ
  have hy : 4 ≤ y := le_add_of_nonneg_right (by positivity)
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hc := cap he hz
  rw [Real.sqrt_eq_rpow] at hc
  have hp := Real.exp_pos y
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp _) hc
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hp, Real.log_rpow hp, Real.log_exp] at hl
  have hprod : δ * y = 4 * δ + 2 := by
    dsimp [y]
    field_simp
    <;> ring
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  dsimp only [δ] at hprod hd
  linarith only [hprod, hd, hl, hlog]

/-- Reflection supplies the other half of the bound for a strip zero. -/
theorem allSlopes_of_project_cap : RHMaster.AllSlopeQQRH := by
  intro m _hm s hs0 hs1 hwedge hzeta
  have hxi : AWPIRH.xi s = 0 := by
    apply AWPIRH.xi_zero_of_nontrivialZero
    refine ⟨hzeta, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp [Complex.mul_re] at hre
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro he
      rw [he, Complex.one_re] at hs1
      exact (lt_irrefl _ hs1)
  have href : AWPIRH.xi (1 - s) = 0 := (AWPIRH.xi_reflection s).trans hxi
  have hu := re_le_half_of_xi_zero hxi
  have hl := re_le_half_of_xi_zero href
  rw [Complex.sub_re, Complex.one_re] at hl
  have hline : s.re = 1 / 2 := by linarith only [hu, hl]
  rw [hline, sub_self, abs_zero, mul_zero] at hwedge
  exact (not_lt_of_ge (abs_nonneg s.im)) hwedge

theorem cofinal_of_project_cap : RHMaster.CofinalSlopeQQRH :=
  RHMaster.cofinalSlopeQQRH_of_all allSlopes_of_project_cap

end QQRHPrimeRootArithmetic.PartA

```

## `qqrh-part-a/QQRH_PartA/Spine/Cofinal.lean` (12 lines)
```lean
import RHMaster.QQRHClosure

/-! Only the project definition of cofinal real slopes is used here. -/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.PartA

theorem rh_of_cofinal : RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis :=
  RHMaster.rh_iff_cofinalSlopeQQRH.mpr

end QQRHPrimeRootArithmetic.PartA

```

## `qqrh-part-b/QQRH_PartB/main.lean` (46 lines)
```lean
import QQRH_PartB.Spine.Budget
import QQRH_PartB.Spine.AbelReduction
import QQRH_PartB.Spine.RawEndpoint
import QQRH_PartB.Spine.TermProof

/-! Part B at the frozen endpoint and the actual §04 score. -/

set_option autoImplicit false
namespace QQRHPrimeRootArithmetic.PartB

theorem partB_of_raw (G : EventualRaw) : CX_this score :=
  partB_of_eventual termRounding G

theorem partB_of_budget (B : GaussianBudget) : CX_this score :=
  partB_of_raw (eventualRaw_of_budget B)

/-- The two intermediate conclusions can be audited without the reflection step. -/
theorem partB_score_tail : ∃ m₀ : ℕ, ∀ m ≥ m₀, score m = 0 :=
  score_eventually_zero termRounding (eventualRaw_of_budget gaussianBudget_proof)

theorem partB_factor16 : PrimeRootFactor16 score :=
  factor16_of_eventual termRounding (eventualRaw_of_budget gaussianBudget_proof)

/-- Candidate conclusion with no remaining estimate or RH argument. -/
theorem partB : CX_this score :=
  partB_of_budget gaussianBudget_proof

end QQRHPrimeRootArithmetic.PartB

-- The scoped main target itself checks the fully qualified statement.
example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=
  QQRHPrimeRootArithmetic.PartB.partB

#check QQRHPrimeRootArithmetic.PartB.partB
#print axioms QQRHPrimeRootArithmetic.PartB.jump14
#print axioms QQRHPrimeRootArithmetic.PartB.jump14Infinite
#print axioms QQRHPrimeRootArithmetic.PartB.termRounding
#print axioms QQRHPrimeRootArithmetic.PartB.gaussianBudget_proof
#print axioms RHRed.Box.cap
#print axioms QQRHPrimeRootArithmetic.PartB.lowHeightExclusion
#print axioms QQRHPrimeRootArithmetic.PartB.source_envelope
#print axioms QQRHPrimeRootArithmetic.PartB.wave_uniform
#print axioms QQRHPrimeRootArithmetic.PartB.partB_score_tail
#print axioms QQRHPrimeRootArithmetic.PartB.partB_factor16
#print axioms QQRHPrimeRootArithmetic.PartB.reflectCap
#print axioms QQRHPrimeRootArithmetic.PartB.partB

```

## `qqrh-part-b/QQRH_PartB/Spine/RawEndpoint.lean` (11 lines)
```lean
import QQRH_PartB.Spine.Cap
import QQRH_PartB.Spine.Jump
import QQRH_PartB.Spine.Factor

namespace QQRHPrimeRootArithmetic.PartB

theorem partB_of_eventual (R : TermRounding) (G : EventualRaw) : CX_this score := by
  have hf := factor16_of_eventual R G
  exact ⟨⟨jump14, jump14Infinite, ⟨fun _ => reflectCap, fun _ => hf⟩⟩, hf⟩

end QQRHPrimeRootArithmetic.PartB

```

## `qqrh-part-b/QQRH_PartB/Spine/Cap.lean` (38 lines)
```lean
import RHRed.LocalCap
import RHNative.ZeroExclusion

/-! Reflection from the existing all-scale cap, independent of the integer score. -/

set_option autoImplicit false
namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box

/-- An independent route to the RH side of the frozen equivalence.
    The same project estimate bounds every finite scale. For a fixed
    right-hand zero choose a single scale exceeding its permitted cap. -/
theorem reflectCap : _root_.RiemannHypothesis := by
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro z hhalf hone hzeta
  have hz : z ∈ zeros (|z.im| + 1) := by
    refine ⟨by linarith, hone, by linarith, ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  let δ : ℝ := z.re - 1 / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  let y : ℝ := 4 + 2 / δ
  have hy : 4 ≤ y := le_add_of_nonneg_right (by positivity)
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hc := cap he hz
  rw [Real.sqrt_eq_rpow] at hc
  have hp := Real.exp_pos y
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp _) hc
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hp, Real.log_rpow hp, Real.log_exp] at hl
  have hprod : δ * y = 4 * δ + 2 := by
    dsimp [y]
    field_simp
    <;> ring
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  dsimp only [δ] at hprod hd
  linarith only [hprod, hd, hl, hlog]

end QQRHPrimeRootArithmetic.PartB

```

## `LeanCutout/CompilePackets/RemoteQQRH/sources/RHMaster/QQRHClosure.lean` (97 lines)
```lean
import AngularMaster.Chain
import AngularMaster.QQRH

/-!
The unbounded-slope step is explicit. A fixed QQRH slope is a restricted
zero-free wedge; QQRH at every positive slope is equivalent to native RH.
No assertion of the all-slope premise is made here.
-/

set_option autoImplicit false
noncomputable section
namespace RHMaster

def AllSlopeQQRH : Prop :=
  ∀ m : ℝ, 0 < m → AngularMaster.QQRH m

def CofinalSlopeQQRH : Prop :=
  ∀ M : ℝ, 0 < M → ∃ m : ℝ, M ≤ m ∧ AngularMaster.QQRH m

def AllSlopePositivity : Prop :=
  ∀ m : ℝ, 0 < m →
    AngularMaster.CutoffDerivativeNonnegative (AngularMaster.slopeCutoff m)

theorem qqrh_mono {m n : ℝ} (hmn : m ≤ n)
    (hn : AngularMaster.QQRH n) : AngularMaster.QQRH m := by
  intro s hs0 hs1 hwedge
  exact hn s hs0 hs1
    (lt_of_lt_of_le hwedge (mul_le_mul_of_nonneg_right hmn (abs_nonneg _)))

theorem allSlopeQQRH_of_cofinal (h : CofinalSlopeQQRH) : AllSlopeQQRH := by
  intro M hM
  obtain ⟨m, hMm, hm⟩ := h M hM
  exact qqrh_mono hMm hm

theorem cofinalSlopeQQRH_of_all (h : AllSlopeQQRH) : CofinalSlopeQQRH := by
  intro M hM
  exact ⟨M, le_rfl, h M hM⟩

theorem rh_of_allSlopeQQRH (h : AllSlopeQQRH) : _root_.RiemannHypothesis := by
