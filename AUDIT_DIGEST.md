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
  apply AngularMaster.native_RH_iff_xi_zeros_critical.mpr
  intro s hs
  by_contra hline
  have hstrip := AngularMaster.xi_zero_mem_critical_strip hs
  have hz := AngularMaster.nontrivialZero_of_xi_zero hs
  have hd : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hline)
  let m : ℝ := (|s.im| + 1) / |s.re - 1 / 2|
  have hm : 0 < m := div_pos (by linarith [abs_nonneg s.im]) hd
  have hwedge : |s.im| < m * |s.re - 1 / 2| := by
    dsimp [m]
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    linarith
  exact h m hm s hstrip.1 hstrip.2 hwedge hz.1

theorem allSlopeQQRH_of_rh (hRH : _root_.RiemannHypothesis) : AllSlopeQQRH := by
  intro m hm s hs0 hs1 hwedge hzeta
  have hnontrivial : AWPIRH.NontrivialZero s := by
    refine ⟨hzeta, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp [Complex.mul_re] at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro h
      have hre := congrArg Complex.re h
      norm_num at hre
      linarith
  have hline := hRH s hnontrivial.1 hnontrivial.2.1 hnontrivial.2.2
  rw [hline, sub_self, abs_zero, mul_zero] at hwedge
  exact (not_lt_of_ge (abs_nonneg s.im)) hwedge

theorem rh_iff_allSlopeQQRH : _root_.RiemannHypothesis ↔ AllSlopeQQRH :=
  ⟨allSlopeQQRH_of_rh, rh_of_allSlopeQQRH⟩

theorem rh_iff_cofinalSlopeQQRH : _root_.RiemannHypothesis ↔ CofinalSlopeQQRH :=
  ⟨fun h => cofinalSlopeQQRH_of_all (allSlopeQQRH_of_rh h),
    fun h => rh_of_allSlopeQQRH (allSlopeQQRH_of_cofinal h)⟩

theorem allSlopeQQRH_of_allSlopePositivity (h : AllSlopePositivity) : AllSlopeQQRH := by
  intro m hm
  exact AngularMaster.QQRH_of_angular_positivity hm (h m hm)

theorem rh_of_allSlopePositivity (h : AllSlopePositivity) : _root_.RiemannHypothesis :=
  rh_of_allSlopeQQRH (allSlopeQQRH_of_allSlopePositivity h)

theorem allSlopePositivity_of_rh (hRH : _root_.RiemannHypothesis) :
    AllSlopePositivity := by
  have hd := AngularMaster.derivativeNonnegative_of_profileMaster
    (AngularMaster.native_RH_iff_actual_profileMaster.mp hRH)
  intro m hm r hr x hx
  exact hd r hr x
    ⟨(lt_trans (AngularMaster.slopeCutoff_mem_Ioo hm).1 hx.1).le, hx.2.le⟩

theorem rh_iff_allSlopePositivity :
    _root_.RiemannHypothesis ↔ AllSlopePositivity :=
  ⟨allSlopePositivity_of_rh, rh_of_allSlopePositivity⟩

end RHMaster

```

## `LeanCutout/CompilePackets/RemoteQQRH/sources/AngularMaster/ZeroGeometry.lean` (157 lines)
```lean
import AWPIRH.ThetaEntire

/-!
Actual zero geometry for the angular Master.

All functions here are the literal Mathlib-backed xi and its entire descent
from AWPIRH.XiCore.  No abstract zero predicate or analytic bridge is assumed.
The endpoint is Mathlib's native `_root_.RiemannHypothesis`.
-/

set_option autoImplicit false
noncomputable section

namespace AngularMaster

open AWPIRH
open ComplexConjugate

/-- Every zero of the actual completed xi lies on the critical line. -/
def XiZerosCritical : Prop :=
  ∀ s : ℂ, xi s = 0 → s.re = 1 / 2

/-- The actual entire theta has zeros only on the nonpositive real axis. -/
def ThetaZerosNonpositive : Prop :=
  ∀ z : ℂ, theta z = 0 → z.im = 0 ∧ z.re ≤ 0

theorem xi_zero_mem_critical_strip {s : ℂ} (hs : xi s = 0) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hn
    have hle : s.re ≤ 0 := le_of_not_gt hn
    have hre : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    apply xi_ne_zero_of_one_le_re hre
    rw [xi_reflection]
    exact hs
  · by_contra hn
    exact xi_ne_zero_of_one_le_re (le_of_not_gt hn) hs

theorem nontrivialZero_of_xi_zero {s : ℂ} (hs : xi s = 0) :
    NontrivialZero s := by
  have hstrip := xi_zero_mem_critical_strip hs
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hstrip
  have hraw : 1 + s * (s - 1) * completedRiemannZeta₀ s = 0 := by
    simpa [xi] using hs
  have h1ms : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hnum : s * completedRiemannZeta₀ s - 1 - s / (1 - s) = 0 := by
    calc
      _ = -(1 + s * (s - 1) * completedRiemannZeta₀ s) / (1 - s) := by
        field_simp [h1ms]
        <;> ring
      _ = 0 := by rw [hraw]; simp
  refine ⟨?_, ?_, hs1⟩
  · rw [riemannZeta_eq_mul_completedRiemannZeta₀, hnum]
    simp
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp [Complex.mul_re] at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hstrip.1]

theorem xi_zero_iff_nontrivialZero (s : ℂ) :
    xi s = 0 ↔ NontrivialZero s :=
  ⟨nontrivialZero_of_xi_zero, xi_zero_of_nontrivialZero⟩

/-- Only zero symmetry is needed for angular zero exclusion. -/
theorem xi_zero_conj {s : ℂ} (hs : xi s = 0) : xi (conj s) = 0 := by
  have hstrip := xi_zero_mem_critical_strip hs
  have hz := nontrivialZero_of_xi_zero hs
  apply xi_zero_of_nontrivialZero
  refine ⟨?_, ?_, ?_⟩
  · rw [riemannZeta_conj, hz.1, map_zero]
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp [Complex.mul_re] at hre
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hstrip.1]
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [hstrip.2]

theorem theta_zero_conj {z : ℂ} (hz : theta z = 0) : theta (conj z) = 0 := by
  have hx : xi ((1 / 2 : ℂ) + Complex.sqrt z) = 0 := hz
  have hxc := xi_zero_conj hx
  have hsq : (conj (Complex.sqrt z)) ^ 2 = conj z := by
    rw [← map_pow, complex_sqrt_sq]
  rw [← hsq, theta_square]
  change xi ((1 / 2 : ℂ) + conj (Complex.sqrt z)) = 0
  have htwo : conj (2 : ℂ) = (2 : ℂ) := Complex.conj_ofNat 2
  simpa [htwo] using hxc

theorem native_RH_iff_xi_zeros_critical :
    _root_.RiemannHypothesis ↔ XiZerosCritical := by
  constructor
  · intro hRH s hs
    have hz := nontrivialZero_of_xi_zero hs
    exact hRH s hz.1 hz.2.1 hz.2.2
  · intro hXi s hz htriv hs1
    exact hXi s (xi_zero_of_nontrivialZero ⟨hz, htriv, hs1⟩)

/-- Squaring converts the imaginary axis to the nonpositive real axis. -/
theorem square_nonpositive_iff_re_zero (w : ℂ) :
    ((w ^ 2).im = 0 ∧ (w ^ 2).re ≤ 0) ↔ w.re = 0 := by
  have him : (w ^ 2).im = 2 * w.re * w.im := by
    simp [pow_two, Complex.mul_im]
    <;> ring
  have hre : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    simp [pow_two, Complex.mul_re]
  rw [him, hre]
  constructor
  · rintro ⟨hi, hr⟩
    rcases mul_eq_zero.mp hi with h | h
    · rcases mul_eq_zero.mp h with htwo | hw
      · norm_num at htwo
      · exact hw
    · have hr' : w.re ^ 2 ≤ 0 := by simpa [h] using hr
      exact sq_eq_zero_iff.mp (le_antisymm hr' (sq_nonneg w.re))
  · intro hw
    rw [hw]
    constructor
    · ring
    · simpa using neg_nonpos.mpr (sq_nonneg w.im)

theorem xi_zeros_critical_iff_theta_zeros_nonpositive :
    XiZerosCritical ↔ ThetaZerosNonpositive := by
  constructor
  · intro hXi z hz
    have hs : xi ((1 / 2 : ℂ) + Complex.sqrt z) = 0 := hz
    have hline := hXi _ hs
    have hroot : (Complex.sqrt z).re = 0 := by
      have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
      rw [Complex.add_re, hhalf] at hline
      linarith
    have hsq := (square_nonpositive_iff_re_zero (Complex.sqrt z)).2 hroot
    simpa only [complex_sqrt_sq] using hsq
  · intro hTheta s hs
    have hzero : theta ((s - (1 / 2 : ℂ)) ^ 2) = 0 := by
      rw [theta_square]
      have hshift : (1 / 2 : ℂ) + (s - 1 / 2) = s := by ring
      simpa only [centeredXi, hshift] using hs
    have hcenter :=
      (square_nonpositive_iff_re_zero (s - (1 / 2 : ℂ))).1
        (hTheta _ hzero)
    norm_num [Complex.sub_re] at hcenter
    linarith

theorem native_RH_iff_theta_zeros_nonpositive :
    _root_.RiemannHypothesis ↔ ThetaZerosNonpositive :=
  native_RH_iff_xi_zeros_critical.trans
    xi_zeros_critical_iff_theta_zeros_nonpositive

end AngularMaster

```

## `LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/ZeroExclusion.lean` (45 lines)
```lean
import Mathlib

open Complex

namespace RHNative

def ZetaZeroFreeRightStrip : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0

/-- The functional equation reflects every nontrivial zero to a zero at 1 - s.
Nonvanishing on the boundary Re(s) = 1 is supplied by Mathlib. -/
theorem riemannHypothesis_of_zeroFreeRightStrip
    (h : ZetaZeroFreeRightStrip) : _root_.RiemannHypothesis := by
  have halfPlane (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) : riemannZeta s ≠ 0 := by
    rcases lt_or_ge s.re 1 with hlt | hge
    · exact h s hs hlt
    · exact riemannZeta_ne_zero_of_one_le_re hge
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => halfPlane s hright hz
  · apply le_of_not_gt
    intro hleft
    exact halfPlane (1 - s) (by
      rw [Complex.sub_re, Complex.one_re]
      linarith) hreflect

end RHNative

```

## `LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/CompactPrimeError.lean` (65 lines)
```lean
import New.Data.DataExist
import New.Endgame.LongForms

/-! Arithmetic declarations extracted from the compact GRH project. Source: Levent
Alpöge with Claude, compact Lean 4.33.0 port, New/Main.lean lines 117–167.
The two declaration bodies below are unchanged. The compact source is covered
by the accompanying LICENSE and NOTICE. -/

namespace RHNative.CompactPrimeError

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- The main inequality for admissible data D: m·rem ≤ (log b)²·𝓑, where rem is the remainder
`Data.remainder` and 𝓑 = f·a·(log b)³ is `Data.budget`.

The inequality (⋆): upper bound for weighted non-split primes. -/
lemma star_inequality {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  D.exists_family_covolumeSq_le.elim fun n ⟨y, i, big, ⟨δ, index, I⟩, short⟩ ↦ by
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  -- `d` is the dimension, `L = f a log⁴ b` the unit of error, `exp h` the bound per form
  set d := (D.rowDim : ℝ)
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have crude : -h ≤ D.b ^ 2 * D.x ^ 99 := by
    grw [def_h, ← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← (HasLogBound.pos D : 0 < L)]
    simp
  have both : d * (D.mainHeight - 3 * L) ≤ d * (D.mainHeight - D.m * D.remainder + L + 4 *
    D.x ^ 99 + 10 * log (1 + D.b ^ 2) * D.budget) := calc
    _ ≤ d * h + (d - n) * -h + 2 * δ := (integral_forms_long i big I short).trans_eq (by ring)
                    -- the missing dimensions are a share `4 / b²`, and the index is small
    _ ≤ d * h + 4 / D.b ^ 2 * d * (D.b ^ 2 * D.x ^ 99) + 2 *
      (5 * d * log (1 + D.b ^ 2) * D.budget) := by
      grw [crude, index, show d - n ≤ 4 / D.b ^ 2 * d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank : (n : ℝ) ≤
        D.rowDim)
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  -- divide by `d`; `h_main` cancels
  calc D.m * D.remainder ≤ 4 * L + 4 * D.x ^ 99 + 10 * log (1 + D.b ^ 2) * D.budget := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := D.le_of_hasLogBound

/-- One-sided bound: for parameters N₀, d as in `Parameters` and 0 < ε < 1/100, the remainder
R_{N₀}(x) (`primeError`) is at most x^{8ε − 1/2} for all large x. -/
lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
    0).coprime_mul_right).exists_window_sub_mul_le (isPolar_primeError PrimeSevenModEight.mod_eight
    P.d.coprime_one_left))] with x ⟨D, _, _, l, e, H'⟩ W
  subst x; simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  -- move `log x₁` to a point `u` of the window where `R_{N₀} - (#tops / #thick) R₁ ≤ x ^ (-10⁶)`
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  calc primeError P.d P.N₀ D.x = D'.m * D'.remainder / D'.m / D'.a / #D.thick + (primeError P.d P.N₀
      D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by simp [remainder_eq, tops,
      card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick + exp
      (-(1e6 * D.logX)) := by grw [star_inequality, w]
    -- the first term is `f log⁵ b / (m #thick) ≤ φ(N₀) log⁶ b / √x`, and `log b = x ^ ε`
    _ ≤ _ := D'.le_of_hasLogBound (by grind)

end RHNative.CompactPrimeError

```

## `rh-red/RHRed/LocalCap.lean` (54 lines)
```lean
import RHRed.Box
import RHInterchange

/-! Arithmetic input for one cutoff. Use a single positive tolerance
    ε(X) for the whole finite box and keep the factor two of slack. -/

namespace RHRed.Box
open DirichletCharacter RHInterchange

/-- At scale X we only require X^Re(z) ≤ 2√X. The one-sided arithmetic
estimate is used at ε = 1/(128(1+log X)), independently of the zero.
The choice of auxiliary prime inside the twist lemma may depend on z. -/
theorem cap {T X : ℝ} (hX : 4 ≤ X) {z : ℂ} (hz : z ∈ zeros T) :
    X ^ z.re ≤ 2 * Real.sqrt X := by
  obtain ⟨_, h1, _, hzero⟩ := hz
  have hzeta : riemannZeta z = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
  have hne : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at h1
    exact (lt_irrefl _ h1)
  have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
    simp [entireL]
  have hinduced : entireL (1 : DirichletCharacter ℂ 18480) z = 0 := by
    rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hne]
    simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hne, hzeta, mul_zero]
  have hu : IsUnit (9239 : ZMod 18480) :=
    .of_mul_eq_one (9239 : ZMod 18480) (by
      change (9239 * 9239 : Fin 18480) = 1
      exact Fin.ext rfl)
  have hx : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl := Real.log_nonneg hx
  let ε : ℝ := 1 / (128 * (1 + Real.log X))
  have hd : 0 < 128 * (1 + Real.log X) := by positivity
  have he : 0 < ε / 6 ∧ ε < 1 / 100 := by
    dsimp [ε]
    exact ⟨by positivity, (div_lt_iff₀ hd).mpr (by linarith)⟩
  have hb : 1 / 2 < 8 * ε + (2 : ℝ)⁻¹ := by linarith [he.1]
  have hzle : z.re ≤ 8 * ε + (2 : ℝ)⁻¹ := by
    apply le_of_not_gt
    intro hgap
    refine entireL_ne_zero_of_primeError_le hb hu (fun d hd' ↦ ?_) z hgap
      (1 : DirichletCharacter ℂ 18480) hinduced
    let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, auxPrimeCongruences d hd'⟩
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, fixedBound d hd' ε he⟩
  have heq : ε * (128 * (1 + Real.log X)) = 1 := div_mul_cancel₀ _ hd.ne'
  rw [Real.sqrt_eq_rpow]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) (by positivity)).mp
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hx0 _).ne',
    Real.log_rpow hx0, Real.log_rpow hx0]
  linarith only [mul_le_mul_of_nonneg_right hzle hl, heq, he.1, Real.log_two_gt_d9]

end RHRed.Box

```

## `rh-red/RHInterchange.lean` (14 lines)
```lean
import RHCriterion
import RHNative.CompactPrimeError

namespace RHInterchange

theorem fixedBound : FixedPrimeBound := by
  intro d hd ε hε
  let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, auxPrimeCongruences d hd⟩
  exact RHNative.CompactPrimeError.eventually_primeError_le_rpow P hε

theorem directRH : _root_.RiemannHypothesis := fromFixedBound fixedBound

#print axioms directRH
end RHInterchange

```

## `rh-red/RHCriterion.lean` (89 lines)
```lean
import Mathlib
import New.Endgame.OneSidedCriterion
import New.Data.DataExist

/- Adapted from the project's RHNative.FromCompactArithmetic, RHNative.ZeroExclusion
   and the right-half-plane argument in New.Main. Uses the same arithmetic proof.
   The new analytic step accepts a bound only at modulus 18480. -/
namespace RHInterchange
open DirichletCharacter Filter Complex

def FixedPrimeBound : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ ε : ℝ, 0 < ε / 6 ∧ ε < 1 / 100 →
      ∀ᶠ x in atTop, primeError d.1 18480 x ≤ x ^ (8 * ε + 2⁻¹ - 1)

/-- For the auxiliary prime class, 18480 divides twice (d+1) and does not
divide d+1. These are the congruences required by the compact parameters. -/
theorem auxPrimeCongruences (d : Nat.Primes) (hd : (d.1 : ZMod 18480) = 9239) :
    18480 ∣ 2 * (d.1 + 1) ∧ ¬ 18480 ∣ d.1 + 1 := by
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_two, Nat.cast_one, hd] using
      (show (2 * (9239 + 1) : ZMod 18480) = 0 by
        change (2 * (9239 + 1) : Fin 18480) = 0
        exact Fin.ext rfl)
  · intro h
    have hz := (ZMod.natCast_eq_zero_iff (d.1 + 1) 18480).mpr h
    have hn : (9239 + 1 : ZMod 18480) ≠ 0 := by
      change (9239 + 1 : Fin 18480) ≠ 0
      intro he
      exact Nat.succ_ne_zero 9239 (congrArg Fin.val he)
    exact hn (by simpa only [Nat.cast_add, Nat.cast_one, hd] using hz)

theorem fromFixedBound (H : FixedPrimeBound) : _root_.RiemannHypothesis := by
  have halfPlane (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
    intro hz
    have hinduced : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
      have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
        simp [entireL]
      rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hs1]
      simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hs1, hz, mul_zero]

    let ε : ℝ := (min s.re 1 - 1 / 2) / 64
    have hpos : (1 / 2 : ℝ) < min s.re 1 := lt_min hs (by norm_num)
    have hl := min_le_left s.re (1 : ℝ)
    have hr := min_le_right s.re (1 : ℝ)
    have hε : 0 < ε / 6 ∧ ε < 1 / 100 := by
      dsimp [ε]
      constructor <;> linarith
    have hβ : 1 / 2 < 8 * ε + (2 : ℝ)⁻¹ := by dsimp [ε]; linarith
    have hgap : 8 * ε + (2 : ℝ)⁻¹ < s.re := by dsimp [ε]; linarith
    have hu : IsUnit (9239 : ZMod 18480) :=
      .of_mul_eq_one (9239 : ZMod 18480) (by
        change (9239 * 9239 : Fin 18480) = 1
        exact Fin.ext rfl)

    refine entireL_ne_zero_of_primeError_le hβ hu (fun d hd ↦ ?_) s hgap
      (1 : DirichletCharacter ℂ 18480) hinduced
    let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, auxPrimeCongruences d hd⟩
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, H d hd ε hε⟩
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => halfPlane s hright hsOne hz
  · apply le_of_not_gt
    intro hleft
    exact halfPlane (1 - s) (by
      rw [Complex.sub_re, Complex.one_re]
      linarith) (by intro eq; apply hs0; exact sub_eq_self.mp eq) hreflect

#print axioms fromFixedBound
end RHInterchange

```

## `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/OneSidedCriterion.lean` (99 lines)
```lean
import New.Endgame.PrimeError
import Lib.Analytic.QuadraticTwist.ZeroFreeTwist

/-! A good second scale in every long window. If E and E' are O(e^v) and their transforms
∫E(v)e^((1−s)v)dv continue with no pole in Re s ≥ 1, then for large t and any X in [0, e^t] some u
in [t, t²] has E(u) − X E'(u) ≤ e^(−t), which replaces a pointwise prime number theorem in
progressions when the second scale of (⋆) is chosen. Localised one-sided bounds and sign changes for
prime-sum errors are known. Related work: Pintz, On the sign changes of π(x) − li(x), 1976–78;
Kaczorowski, On sign-changes in the remainder-term of the prime-number formula, 1984.

One-sided bound for non-split primes gives a zero-free half-plane. If β > 1/2 and, for every prime d
of a unit class mod M forcing d ≡ 7 mod 8, the normalised error at x in the weighted count of
primes ≡ 1 mod M not split in Q(√−d) is eventually ≤ x^(β−1), then L(s,χ) has no zero in Re s > β
for χ mod M, and this takes (⋆) to GRH. It is known that a one-sided bound for a weighted sum over
primes 1 mod q gives a zero-free half-plane if there are no real zeros. Related work: M. Suzuki, On
variants of Chebyshev's conjecture, arXiv 2411.07436, 2024; Montgomery–Vaughan, Multiplicative
Number Theory I, §15.1–15.2, 2007; Landau, Über einen Satz von Tschebyschef, 1905.

This file: One-sided bound gives a zero-free half-plane; small value in every long window. -/

open Complex Filter Nat Real Set MeasureTheory Topology

/-- One-sided criterion: let β > 1/2 and a be a unit mod M such that every prime d ≡ a is ≡ 7 mod 8,
prime to M, with R_M(x) ≤ x^{β−1} for large x (`primeError`). Then `entireL` χ has no zero in Re
s > β for any χ mod M.

One-sided bound for non-split primes gives a zero-free half-plane. -/
lemma entireL_ne_zero_of_primeError_le {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)
  (ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError
  d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  let ⟨d, e, hZ⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha (by grind)
  use by_cases (entireL_ne_zero χ) (flip ?_ (((h d e).1.elim isPolar_primeError).landau (by bound)
    (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop (h d e).2) (by simp [exp_mul, mul_comm]))
    hρ)) <;> simp +contextual (maxDischargeDepth := 3) [le_of_lt, div_re,
    (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans',
    ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]; bound

/-- For polar E, all R > 3 close to 3 and then all large t: |E(v)| ≤ t e^v for v ≥ 0, and for
every k the function v^k e^{−3v} E(v) is integrable on (0, ∞) with integral of modulus ≤ k!
t / R^k. -/
lemma IsPolar.eventually_moment_le {E r} (h : IsPolar E r) : ∀ᶠ R in 𝓝[>] 3, ∀ᶠ t in atTop,
    (∀ v ≥ 0, |E v| ≤ t * v.exp) ∧ ∀ k, let F v := v ^ k * (-3 * v).exp * E v
  IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ k ! * t / R ^ k := h.elim fun m ⟨C, Φ, _, hC, e,
      A, _⟩ ↦ ((isCompact_closedBall (1 + 3) 3).exists_thickening_subset_open (isOpen_analyticAt ..)
      (A · <| by simpa using (re_le_norm _).trans ·)).elim fun ε ⟨o, D⟩ ↦ by
  filter_upwards [Ioo_mem_nhdsGT (by bound : 3 < ε + 3)] with R ⟨a, b⟩
  simp [o] at D
  -- differentiation under the integral sign
  have J k : ∀ s, 2 < re s → let F v := (-v) ^ k * E v * ((1 - s) * v).exp
    IntegrableOn F (Ioi 0) ∧ iteratedDeriv k Φ s = ∫ v in Ioi 0, F v := by
    induction' k with k ih <;> intro s hs; simp [integrableOn_laplace_of_abs_le m hC, *]
    obtain ⟨⟨ε, o, q⟩, n⟩ := exists_pos_mul_lt (sub_pos.2 hs) 2, (isOpen_re_gt _).mem_nhds hs
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le ((isOpen_re_gt _).mem_nhds
      (lt_tsub_iff_right.1 q)) (.mono n (ih · · |>.1.1)) (ih s hs).1 (by fun_prop) (.mono
      (self_mem_ae_restrict (by simp)) fun v u z j ↦ ?_) ((ih (ε + 2) (by simpa)).1.norm.div_const
      ε) (.of_forall fun v z _ ↦ ((hasDerivAt_mul_const _).cexp.const_mul _).comp_const_sub ..)
    · simpa [iteratedDeriv_succ, pow_succ, ← mul_assoc, mul_right_comm] using! this.imp id
        (·.congr_of_eventuallyEq (.mono n (ih · · |>.2)) |>.deriv)
    simp [abs_of_pos, le_div_iff₀, mul_assoc, *]
    grw [← j.out, lt_add_one (v * ε), add_one_le_exp, ← Real.exp_add]; bound
  filter_upwards [mem_atTop C, mem_atTop (tsum _)] with t c d
  use (by grw [hC · ·, c]), fun k ↦ (J k 4 (by norm_num)).rec fun i j ↦ (?_ : _ ∧ _)
  grw [← d,
    ← (summable_taylor_of_removable (1 + 3 + R) D (by simp; grind)).norm.le_tsum k (by bound)]
  norm_num [j, neg_pow (ofReal _), mul_assoc, integrable_const_mul_iff, IntegrableOn,
    mul_comm (ofReal _)] at i ⊢
  use mod_cast i.re, mod_cast by simp [field]; bound

/-- If E and E' are polar (`IsPolar`), then for all large t and every X in [0, e^t] there is u in
[t, t²] with E(u) − X E'(u) ≤ e^{−t}.

A good second scale in every long window. -/
lemma IsPolar.exists_window_sub_mul_le {E r E' r'} (h : IsPolar E r) (h' :
  IsPolar E' r') : ∀ᶠ t in atTop, ∀ X ∈ Icc 0
  t.exp, ∃ u ∈ Icc t (t ^ 2), E u - X * E' u ≤ (-t).exp := (h.eventually_moment_le.and
  (h'.eventually_moment_le.and (Ioo_mem_nhdsGT (lt_add_one _)))).exists.elim fun R ⟨c, d, p, q⟩ ↦ by
  simp_rw [IntegrableOn, abs_le, forall_and] at *
  filter_upwards [c, d, mem_atTop (99 / (R.log - .log 3)), mem_atTop 9]
    with t ⟨c, _, a⟩ ⟨d, _, b⟩ u _ X ⟨_, _⟩
  let k := ⌈t ^ 2 / 9⌉₊
  obtain ⟨w, I, K : t + t * X + 1 ≤ t.exp * t.exp⟩ := three_pos.trans p,
    mod_cast fun R : ℝ ↦ (@laplace_pow R · k), by nlinarith [t.add_one_le_exp]
  have J R o := Integrable.of_integral_ne_zero ((I R o).trans_ne (by simp; grind))
  by_contra! N
  -- `E - X E' - e^{-t}` plus two exponentials, which dominate outside the window, is `≥ 0`
  have : 0 ≤ ∫ v in Ioi 0, v ^ k * ((-R * v).exp * (7 * t).exp + (-1 * v).exp *
    (2 * t - t ^ 2).exp + (-3 * v).exp * (E v - _ * X - (-t).exp)) := setIntegral_nonneg
    (by simp) fun v (l : 0 < v) ↦ mul_nonneg (by bound) (by_cases (by bound [N v ·]) fun x ↦ ?_)
  -- but in the mean with `k ≈ t²/9` three terms are each at most a third of the negative one
  · simp (disch := first | fun_prop (disch := simp [w]) | simp [*]) [mul_add, mul_sub, ← mul_assoc,
      integral_add, integral_sub, I, -neg_mul] at this
    grw [a.2, ← b.1, (by ring : _ - _ * X = k ! * (t + t * X) / R ^ k), lt_add_one (t + _), K,
      add_sub, sub_pos] at this
    apply this.not_ge ((add_le_add_three ..).trans_eq (add_thirds _)) <;>
    simp (disch := positivity) [← log_le_log_iff] <;> nlinarith [log_three_lt_d9,
      abs_le.1 (abs_sub_ceil_le (by bound : 0 ≤ t ^ 2 / 9)), (div_le_iff₀ (by bound)).1 u]
  grw [← neg_le_iff_add_nonneg, ← c.1, d.2, (by grind : -t ≤ v), (by ring : -_ = (-3 * v).exp *
    v.exp * (t + t * X + 1)), K, ← max_le_add_of_nonneg] <;> simp [← Real.exp_add, exp_nonneg, l.le]
  contrapose! x; use ?_ <;> nlinarith

```

## `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/PrimeError.lean` (111 lines)
```lean
import Lib.Analytic.Landau.PolarLandau

/-! The remainder `primeError` written as an exact finite prime sum. For an integer a and 0 < z ≤ a,
the normalised error at z in the class 1 mod M equals the sum over ν ≤ a, ν ≡ 1, of
Λ(ν)(1−χ_K(ν))(a/ν − a/z)₊, divided by a, less log z/φ(M) and a constant. This standard rewriting of
a weighted prime sum in a residue class as an exact finite identity turns the divisibility sums
∑ λ(ν)(a/ν − a/z)₊ over ν ≤ a into `primeError` at a single z ≤ a. Related work: Davenport,
Multiplicative Number Theory.

Part of: One-sided bound for non-split primes gives a zero-free half-plane (see
New.Endgame.OneSidedCriterion).

This file: Weighted non-split prime sums; their Mellin transform has poles at zeros of
L-functions. -/

noncomputable section

open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real vonMangoldt


variable (d : ℕ) [Fact d.Prime] (M : ℕ)

/-- The weight λ(ν) = Λ(ν)(1 − (ν/d)) for ν ≡ 1 mod M, and 0 otherwise; Λ is von Mangoldt's
function and (ν/d) the Legendre symbol. -/
def lambdaClass ν := @residueClass M 1 ν * (1 - chiK d ν)

/-- The sum y^{−r} ∑_{1≤ν≤y} λ(ν) ν^{r−1}, with λ = `lambdaClass`: for r = 0 it is ∑ λ(ν)/ν, for r
= 1 it is y⁻¹ ∑ λ(ν). -/
def lambdaSum r y := (∑ k ∈ Icc 1 ⌊y⌋₊, lambdaClass d M k / k * k ^ r) / y ^ r

/-- The function φ(M)⁻¹(∑_ξ (L̃′/L̃(s, ξ·(·/d)) − L̃′/L̃(s, ξ)) − 1), summed over the characters
ξ mod M, where L̃ is `entireL`. -/
def logDerivMean [NeZero M] s :=
  (∑ ξ, (logDeriv (entireL (quadTwist ξ d)) s - logDeriv (@entireL M _ ξ) s) - 1) / φ M

/-- The remainder R_M(x) = ∑_{ν≤x} λ(ν)(1/ν − 1/x) − log x/φ(M) − Re `logDerivMean`(1), where λ(ν)
= Λ(ν)(1 − (ν/d)) for ν ≡ 1 mod M, else 0. -/
def primeError [NeZero M]
    x := lambdaSum d M 0 x - lambdaSum d M 1 x - x.log / φ M - (logDerivMean d M 1).re

lemma lambdaClass_nonneg_and_abs_le ν : 0 ≤ lambdaClass d M ν ∧ |lambdaClass d M ν| ≤ 2 * ν := by
  simp [lambdaClass, chiK, Set.indicator, quadraticCharFun, sub_ite]
  grind [vonMangoldt_nonneg, vonMangoldt_le_log, Real.log_le_self]

lemma abs_lambdaSum_exp_le r v : |lambdaSum d M r (rexp v)| ≤ 2 * rexp v := by
  grw [lambdaSum, abs_div, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (2 * v.exp ^ r)] <;> simp
    +contextual [abs_div, le_floor_iff, exp_nonneg, mul_le_mul, div_le_of_le_mul₀, field,
    lambdaClass_nonneg_and_abs_le, pow_le_pow_left₀, floor_le]

/-- For a prime d, the real part of `logDerivMean` for modulus M = 1 at s = 1 is −1 − ℓ, where ℓ =
`chowlaSelbergConst` d = γ − Re L′/L(1, (·/d)) and γ is Euler's constant. -/
lemma re_logDerivMean_one : (logDerivMean d 1 1).re = -1 - chowlaSelbergConst d := by
  simp [logDerivMean, chowlaSelbergConst, logDeriv, level_one, show @entireL 1 _ 1 = riemannZeta₁ by
    simp_all [entireL, Function.update_eq_iff, riemannZeta_eq_inv_sub_mul]]; ring

variable [NeZero M] {d M}

/-- For 0 < z ≤ A, `primeError d M z` in terms of the sum ∑_{ν ≤ A} λ(ν)(A/ν − A/z)⁺, where λ is
`lambdaClass d M`. -/
lemma primeError_eq_sum (A : ℕ) {z : ℝ} (u : 0 < z) (h : z ≤ A) : primeError d M z = ∑ ν ∈ Icc 1 A,
  lambdaClass d M ν * (A / ν - A / z)⁺ / A - z.log / φ M - re (logDerivMean d M 1) := by
  have := u.trans_le h
  simp [primeError, lambdaSum, sum_div, ← sum_sub_distrib]; apply sum_congr_of_eq_on_inter <;>
    simp +contextual [le_floor_iff u.le, field] <;> rify <;> grind

/-- For d ≡ 7 mod 8 prime to M, v ↦ R_M(e^v) is polar (`IsPolar`) with residue at s equal to
∑_ξ (ord_s L̃(ξ) − ord_s L̃(ξ(·/d))) / (φ(M) s(1 − s)), ξ over the characters mod M, L̃ =
`entireL`. -/
lemma isPolar_primeError (hd : d % 8 = 7) (h : M.Coprime d) : IsPolar (primeError d M ·.exp) fun s ↦
    (∑ ξ, (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d))
  s : ℂ)) / φ M / (s * (1 - s)) := by
  let κ := (logDerivMean d M 1).re
  have A : AnalyticOnNhd ℂ (fun s ↦ logDerivMean d M s / s - κ) {s | 1 ≤ s.re} := fun _ _ ↦ by
    fun_prop (disch := grind [entireL_ne_zero, zero_re]) [logDerivMean, logDeriv]
  refine ⟨by fun_prop [primeError, lambdaSum], |κ| + 5, fun s ↦ (logDerivMean d M s / s - κ) /
    (s - 1), fun _ ↦ by fun_prop [logDerivMean], fun v a ↦ (abs_sub ..).trans ?_, ?q,
  -- real on `(2, ∞)`, hence at `1`
  have := @ext _ 0 (by simp [κ]) ((A.mono (by aesop)
    ).im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici (by simp) (.mono
    (lt_mem_nhds (lt_add_one _)) fun x u ↦ congr(im $((div_eq_iff (by aesop)).1 (?q x u))).trans
    (by norm_cast)) (le_refl (1 : ℝ)))
  ⟨?B, fun ρ _ ↦ have I := (@continuousWithinAt_id _ _ {ρ}ᶜ ρ).sub_const
    if e : 1 = ρ then e ▸ .trans_eq (tendsto_inf_left (?B 1 (by simp)).continuousAt) (by simp) else
    by convert ((((((tendsto_finsetSum ⊤ fun ξ _ ↦ (tendsto_sub_mul_logDeriv_entireL (@quadTwist M ξ
      d _)).2.sub (tendsto_sub_mul_logDeriv_entireL ξ).2).sub (I ρ)).div_const (φ M)).div
      (I 0) ?_).sub ((I ρ).mul_const ↑κ)).div
      (I 1) ?_) using 2 <;> simp [logDerivMean, ← mul_sum] <;> grind [zero_re]⟩⟩
  grw [abs_sub, v.log_exp, ← @NeZero.one_le (φ _), add_mul,
    ← le_mul_of_one_le_right] <;> grind [add_one_le_exp, abs_lambdaSum_exp_le]
  intro s u
  have L := @laplace_pow (s - 1) (by simp [u.trans'])
  have e r : (s + r - 1) * ∫ v in _, lambdaSum d M r (rexp v) * (v - s * v).exp = _ := .trans (by
    congr 1; convert integral_comp_exp_Ioi _ 0 <;> simp [lambdaSum, field, cpow_add, cpow_neg,
      le_of_lt,
    Complex.exp_sub, cpow_def _ s, Complex.log_exp, mul_comm s, pi_pos]) ((@LSeries_eq_mul_integral'
    _ (1 + r) (by bound) _ (by simp; bound) (.of_bound 2 (.mono (Ioi_mem_atTop 0) fun n _ ↦ by
    simpa [lambdaSum, *, div_le_iff₀, abs_div, rpow_add, field, lambdaClass_nonneg_and_abs_le,
      Real.exp_log, abs_of_nonneg] using abs_lambdaSum_exp_le d M r (.log n)))).symm.trans
    (((LSeriesHasSum.sum (S := ⊤) fun ξ _ ↦ (@LSeriesHasSum_mul_vonMangoldt M ξ _ s (by bound)).sub
    (LSeriesHasSum_mul_vonMangoldt (quadTwist ξ d) (by bound))).div_const (φ M)).congr_fun
    fun n ↦ by by_cases n = 0 <;> simp [*, cpow_sub, field, cpow_add, lambdaClass,
    chiK_eq_legendreSym, residueClass_apply, mod_cast (quadTwist_apply · d n), ← sum_mul]).tsum_eq)
  obtain := L 0, L 1, Integrable.of_integral_ne_zero ((L 0).trans_ne (by aesop)),
    Integrable.of_integral_ne_zero ((L 1).trans_ne (by aesop)),
    fun r ↦ integrableOn_laplace_of_abs_le
    (by fun_prop [lambdaSum]) (fun v _ ↦ abs_lambdaSum_exp_le d M r _) u
  simp [primeError, κ, IntegrableOn, sub_mul, div_eq_inv_mul, logDerivMean, mul_assoc,
    quadTwist_ne_one _ d (by lia) h] at *
  simp (disch := fun_prop) [integral_sub, *]
  linear_combination (norm := field (disch := grind [zero_re, one_re])) e 1 / s - e 0 / (s - 1)
  grind [ofReal_one]

```

## `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/LongForms.lean` (92 lines)
```lean
import New.Exchange.CrudeRows
import New.Endgame.ShortAndEnough
import New.Selmer.FitTwistsExist
import New.Rows.LiftVolumeHeight

/-! Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).

This file: Theorem C (`Data.integral_forms_long`: a lower bound for the covolume of the lifts of an
almost spanning family of small index), and the family given by Theorems A and B. -/

open Finset LinearMap Real Submodule LevelPlaces.LevelForm

variable {P} {D : Data P} {n} {y : Fin n → _} {δ V} (i : LinearIndependent ℂ y) (hn :
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)

/-- If the twists θ_ι satisfy `Data.IsFitFamily`, the family 𝔷(1)²/𝔷(θ_ι)² of squared ratios of
volumes (`Data.𝔷`) has height (`HeightLe`) at most 2D(2fa log⁴ b − h_main), where D is
the dimension of the rows and h_main = `Data.mainHeight`. -/
lemma Data.heightLe_volume_ratio_sq {θ} (o : D.IsFitFamily θ) : HeightLe (2 * D.rowDim *
  (2 * (D.logB * D.budget) - D.mainHeight)) fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 := by
  -- `vol : 𝔷 ϑ = ‖c ϑ‖ ^ D ∏ⱼ λⱼ ϑ`
  choose c const _ vol using D.volume_iota_eq_prod_liftVolume
  -- each of the `m` lifts has height `D k (log b B₀ - 𝖴)`; `m k B₀ = budget` and `m k 𝖴 = h_main`
  have lifts : HeightLe (D.rowDim * (D.logB * D.budget - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) := (HeightLe.prod
    fun j h ↦ by exact heightLe_liftVolume_ratio o ⟨j, mem_Icc.1 h⟩).mono
    (by simp [mainHeight]; field_simp [(HasLogBound.pos D).ne']; rfl) fun _ ↦ le_rfl
  -- the constants have height `2 m² t x ^ 999`
  have consts : HeightLe (2 * (D.logB * D.budget)) fun ι ↦ (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ :=
    (const θ o).mono (by simpa using D.le_of_hasLogBound) fun _ ↦ le_rfl
  exact ((lifts.pow 2).mul (consts.pow D.rowDim)).mono (by grind) fun ι ↦
    (congrArg (‖ι.2 ·‖) (by simp [vol, mul_pow, div_pow, ← pow_mul]; ring)).le

include i hn I hV

/-- Let y be n ≥ (1 − 4/b²)·dim(rows) independent rows of index ≤ δ whose untwisted lifts have
squared covolume ≤ e^V at every σ. For twists θ satisfying `Data.IsFitFamily`, the ratios
𝔷(θ_ι)/𝔷(1) have height (`HeightLe`) at most V + 2δ + b·dim(rows). -/
lemma Data.heightLe_volume_rows {θ} (o : D.IsFitFamily θ) :
    HeightLe (V + 2 * δ + D.rowDim * D.b) fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist) := by
  obtain ⟨⟨e, he, I⟩, γ, hγ, s⟩ := I, D.crude_rows
  -- the basis: `z a` is the good part of the auxiliary form `ψ a`
  choose k z ψ J c using exists_extend_basis_of_span_eq_top i ((s ▸ span_image
    (D.goodProjTranslate 1)).trans (by simp [range_smul, NeZero.ne, Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using ψ
  -- size and completion; the matrices of the index, extended by the scalar of the auxiliary forms
  refine (one_determinant D.Θ (by simp) J (by simpa) (fun _ ↦ norm_map_det_gram_le fun σ ↦
    Sum.comp_elim .. ▸ covolumeSq_elim_le (ez · ▸ normSqAt_goodProjTranslate_le ((hψ _).2 σ))
    (hV σ)) (by simp) (hγ θ o) he (fun _ j ↦ (integralForms ⟨j⟩).carrier) k (fun ι j _ a _ b ↦ ?_)
    fun ι j ↦ (I _ ⟨j⟩ _ (o.1 ι)).imp' ((algebraMap ..).mapMatrix · |>.fromBlocks 0 0 ((γ (θ ι) /
    γ 1 : ℂ) • 1)) fun _ ↦ .imp (by grw [·]; simp [← RingHom.map_det, -RingHom.mapMatrix_apply])
    (by simpa [Matrix.one_apply] using! And.intro · fun a ↦ ez a ▸
    goodProjTranslate_mem_integralForms ⟨j⟩ ((hψ a).1 _ _ ⟨j⟩ (o.1 ι)) 1)).mono (by
    rw [add_right_comm V, add_assoc]; simp [c, field] at *
    grw [(D.le_of_hasLogBound : _ + _ ≤ 4⁻¹ * D.b ^ 3)]; nlinarith [D.logB.exp_pos]) fun _ ↦ le_rfl
  simpa using (norm_inner_le_one _ _ ⟨j⟩
    (fun g ↦ by erw [D.classAut_eq_bot_of_le_chosenLevel (Subgroup.map_mono fun _ h ↦
    funext fun _ ↦ (h (.inl _) ⟨⟩).2) (by bound [D.card_Y_le .refl])]) a b :)

/-- Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at
most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main
− 3fa log⁴ b) ≤ V + 2δ. -/
lemma Data.integral_forms_long : D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
  V + 2 * δ := by
  -- one twist `θ ι` for each `ι`, with the congruence bounds; the volumes do not vanish
  obtain ⟨⟨θ, o⟩, _, -, Z⟩ := exists_isFitFamily D, D.volume_iota_eq_prod_liftVolume
  -- `(𝔷 θ / 𝔷 1)² (𝔷 1² / 𝔷 θ²) = 1`, heights add, and the height of `1` is `≥ 0`
  have formula : 0 ≤ 2 * (V + _ + _) + _ := ((((heightLe_volume_rows i hn I hV o).pow 2).mul
    (heightLe_volume_ratio_sq o)).mono le_rfl (by simp [field]; simp [(Z _).1])).nonneg
  linarith [(by gcongr; exact D.le_of_hasLogBound : D.rowDim * D.b ≤
    D.rowDim * (D.logB * D.budget))]

omit I hV i hn

/-- There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²)
fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa
log⁴ b)) at all σ ∈ Aut ℂ. -/
lemma Data.exists_family_covolumeSq_le (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) := by
  obtain ⟨⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩, -, -, t, ht, big⟩ :=
    D.short_forms, D.enough_forms
  -- the family: a basis among the translates
  let Y := Set.image2 (B ·) t S
  obtain ⟨y, hy, -, i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
          simp [hB, range_smul, q0.ne'] : iSup _ = span ℂ Y)] at big
  -- index and length
  exact ⟨_, y, i, big, ⟨_, mul_le_mul_of_nonneg_right ht (HasLogBound.pos D).le, index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩, fun σ ↦ covolumeSq_le
    (have ⟨s, _, φ, h, e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩

```

## `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/ShortAndEnough.lean` (178 lines)
```lean
import New.Columns.LocalStatement
import New.Rows.RowVolume
import New.Seesaw.SeesawTheorem

/-! Choice of the level prime. The level is a prime N, found in a short window, whose logarithm is
within a small error of the total excess of the lifts' size over their expected divisibility, per
unit of order. This standard choice of data by an explicit formula makes the level pay these
excesses, so the size bound for the chain is the main amount minus the prime sum, up to a small
error.

Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).

This file: Theorem A (`Data.short_forms`: projected Poincaré series of integral forms have small
lifts and small index), Theorem B (`Data.enough_forms`: few translates nearly span), the remainder
as prime sums. N itself is `Data.N` (New.Seesaw.IndexTypes). -/

open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm

/-- For a finite set T of primes and integers g_l vanishing outside T, there is a rational q > 0
with log q = ∑_{l∈T} g_l log l and l-adic absolute value |l|^{g_l} at every prime l. -/
lemma exists_rat_log_eq_and_padic_norm_eq T (g : ℕ → ℤ) (hT : ∀ l ∈ T, l.Prime) (h : ∀ l ∉ T,
  g l = 0) : ∃ q : ℚ, 0 < q ∧ log q = ∑ l ∈ T, g l * log l ∧
  ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ g l := ⟨∏ l ∈ T, l ^ g l, by
  simp (disch := grind [zpow_pos, Nat.Prime.pos, Nat.cast_pos]) [log_prod, prod_pos]
  grind [prod_eq_single, Nat.coprime_primes, _root_.Nat.Coprime.norm_natCast_eq_one, one_zpow,
    zpow_zero, Fact]⟩

variable {P} (D : Data P)

/-- The main term h_main = m·k·𝖴 of the height, with 𝖴 = `Data.dirCost` the cost of one
direction. -/
noncomputable def Data.mainHeight := D.m * D.k * D.dirCost

/-- The number a(log a − 1 − ℓ − w̄), ℓ = `chowlaSelbergConst` d, w̄ the mean of log w(τ) over the
infinite places τ and w = `Data.nominalWeight`. -/
noncomputable def Data.mainAsk :=
  D.a * (log D.a - 1 - chowlaSelbergConst P.d - (∑ τ, (D.nominalWeight τ).log) / D.f)

/-- The remainder rem: the sum over the tops τ of the differences Ask(a, τ) − `Data.mainAsk`, with
Ask =
`Data.primeSum`. -/
noncomputable def Data.remainder := ∑ τ ∈ D.tops, (D.primeSum D.a τ - D.mainAsk)

/-- The height per row h₀ = `Data.heightPerRow` is at most h_main − m·rem + fa log³ b, with
h_main = `Data.mainHeight` and rem = `Data.remainder`.

Choice of the level prime. -/
lemma Data.heightPerRow_le : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + D.budget := by
  set w := (∑ τ, (D.nominalWeight τ).log) / D.f
  set G := (D.gProd * D.rootDisc / (2 * π)).log with hG
  have stirling : log D.a.factorial ≤ D.a * log D.a - D.a + (1 + log D.a / 2) := by
    have S := log_stirlingSeq'_antitone D.a.pred.zero_le
    simp [log_stirlingSeq_formula, log_div, log_mul, log_sqrt, (HasLogBound.pos D).ne',
      (D.nat_le_of_hasLogBound : 1 ≤ D.a)] at S
    bound
  have excess : D.jetSize D.a - D.mainAsk ≤ D.a * (w + G) + (1 + log D.a / 2) := by
    simp [jetSize, mainAsk, hG, bigOmega, log_div, log_mul, (HasLogBound.pos D).ne']
    bound
  -- the left side is `logLevelTarget`
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤
    log D.N := by grind [D.log_N_mem_window.1, logLevelTarget]
  calc D.heightPerRow = D.mainHeight - D.m * D.remainder + #_ *
      (D.m * (D.jetSize D.a - D.mainAsk) - D.a * log D.N) := by
        simp [heightPerRow, mainHeight, remainder]
        ring
    _ ≤ D.mainHeight - D.m * D.remainder + #D.tops * (D.m * (_ + (1 + log D.a / 2)) -
        D.a * (_ - (G + _))) := by bound
    -- `m a (w + G)` cancels
    _ = _ + #D.tops * (D.m * (1 + log D.a / 2) + D.a * (G + 15 / 2 * D.logB)) := by ring
    _ ≤ _ := add_le_add_right D.le_of_hasLogBound _

/-- Crude bound: |h_main| + m·|rem| ≤ b² x⁹⁹, with h_main = `Data.mainHeight` and rem =
`Data.remainder`. -/
lemma Data.abs_mainHeight_add_remainder_le : |D.mainHeight| + D.m * |D.remainder| ≤
  D.b ^ 2 * D.x ^ 99 := by
  have := D.hasLogUpper_of_abs_le (by grind [c, sum_nonneg] : |chowlaSelbergConst P.d| ≤ P.c)
  -- `|λ(ν)| ≤ 2ν` bounds the asks
  have {σ y l} [h : D.HasLogUpper (D.a * (2 * y)) l] : D.HasLogUpper (D.primeSum y σ) l :=
    ⟨h.1.trans' (by grw [primeSum, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ |2 *
    y|] <;> simp [posPart, abs_of_nonneg]; grw [(lambdaClass_nonneg_and_abs_le ..).2,
    ← nominalWeight_nonneg, le_abs_self y]; simp_all [field])⟩
  simpa [mainHeight, dirCost, remainder, mainAsk, jetSize] using D.le_of_hasLogBound

/-- The remainder in terms of prime sums: rem = a·(#thick·(R_{N₀}(x) − R_{N₀}(x₁)) +
#tops·R₁(x₁)), where R_M = `primeError` and #thick, #tops count the thick places and the tops. -/
lemma Data.remainder_eq : D.remainder = D.a * (#D.thick *
  (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁) := by
  -- as `τ` runs over the tops, `-ν τ` meets every thick place if `ν ≡ 1 mod N₀`, and none otherwise
  have A (ν : ℕ) b : #{τ ∈ D.tops | D.placeOfInt (-ν) * τ ∈ D.thick} * (lambdaClass P.d 1 ν * b) =
      #D.thick * (lambdaClass P.d P.N₀ ν * b) := by
    rw [card_filter, tops, sum_filter, ← (Equiv.divRight (D.placeOfInt (-ν))).sum_comp]
    simp +contextual [← sum_filter, lambdaClass, filter_inter, Unique.eq_default,
      placeClass_of_thick, @eq_comm _ˣ (-1), apply_ite card, div_eq_one, Set.indicator]
  -- the prime sums are remainders plus main terms (`primeError_eq_sum`; the constant for modulus
  -- `1` is `-1 - chowlaSelbergConst` by `re_logDerivMean_one`, the one for `N₀` drops out of the
  -- difference)
  have asks : ∑ τ ∈ D.tops, D.primeSum D.a τ = D.a * (#D.thick * (primeError P.d P.N₀ D.x -
    primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁ + (#D.thick *
    ((D.logX - D.logX₁) / P.N₀.totient) + #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d))) := by
    simp [A, @sum_ite D.Φ, filter_not, cast_card_sdiff, sub_mul, re_logDerivMean_one, ← mul_sum,
      primeSum, nominalWeight, D.tops.sum_comm, primeError_eq_sum D.a D.logX₁.exp_pos
      D.le_of_hasLogBound, primeError_eq_sum D.a D.logX.exp_pos D.le_of_hasLogBound, div_ite,
      sub_ite, apply_ite posPart, ← sum_div]
    field [(HasLogBound.pos D).ne']
  -- `mainAsk` is the mean of the same main terms, as `f = #tops φ(N₀)`
  have main : #D.tops * D.mainAsk = D.a * (#D.thick * ((D.logX - D.logX₁) / P.N₀.totient) +
      #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d)) := by
    simp [mainAsk, nominalWeight, apply_ite, log_div, (HasLogBound.pos D).ne', sum_ite, filter_not,
      cast_card_sdiff, card_infinitePlace_E, show #D.tops = _ by apply card_placeClass_eq]
    field [(HasLogBound.pos D).ne']
  simp [*, remainder]
  ring

/-- The map i_N from the ramified columns to the columns: the inclusion times the non-zero
constant chosen from the seesaw identity `Data.seesaw`. -/
noncomputable def Data.scaledInclusion := D.seesaw.choose.1 • D.ramifiedColumns.subtype

/-- For s in the finite group 𝖦, the linear map |𝖦|·e₀ s P i_N from the ramified columns to the
rows, P the Poincaré series `Data.poincare`. -/
noncomputable abbrev Data.projectedPoincare (s : D.G) : D.ramifiedColumns →ₗ[ℂ] D.rows :=
  D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.scaledInclusion

/-- The set of ramified columns that are integral (`integralFormsAt` with d = 1) at every place ι
above l, for every prime l. -/
abbrev Data.integralRamified :=
  {φ : D.ramifiedColumns | ∀ l [Fact l.Prime] [PadicPlace l], φ.1.1 ∈ integralFormsAt D.Column 1}

/-- Index at most δ: some e has ∑_{l∈U} e_l ≤ δ for all finite U; for ι above l, ϑ prime to l, an
O_ι-matrix u with |det u| ≥ exp(−e_l) turns y into rows with ι-integral lifts `Data.Θ`. -/
def Data.IndexLe {n} (y : Fin n → D.rows) δ := ∃ e : ℕ → ℝ, (∀ U, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l [Fact l.Prime] (ι : PadicPlace l) ϑ, l.Coprime ϑ.levelNorm → ∃ u :
  Matrix _ _ embValRing, (-e l).exp ≤ ‖ιₚ u.det‖ ∧ ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι

/-- Short forms: for some rational q > 0 and B_s = q·`Data.projectedPoincare` s, (a) the φ in
`Data.integralRamified` with ‖Θ₁B_sφ‖²_σ ≤ exp(h_main − m·rem + 𝓑 log b) for all s, σ span the
ramified columns; (b) for t ⊆ 𝖦, every finite family in ⋃_{s∈t} B_s(`Data.integralRamified`) has
index (`Data.IndexLe`) at most |t|·dim(columns)·𝓑, where 𝓑 = `Data.budget`. -/
lemma Data.short_forms : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * D.budget) := by
  -- `q` divides out the gains, less the allowed losses
  obtain ⟨q, q0, e, v⟩ := exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l ↦ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes)
    (D.gain l) 0⌋) (by grind [N_prime]) (by grind [allowedLoss, Int.floor_zero])
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨q, q0, _, rfl, ⟨_, fun φ k l _ _ ↦ ⟨φ.1.2, k.1 l⟩, D.span_short_ramifiedColumns,
    fun φ k s σ ↦ (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
    (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
    (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
    grw [e, heightPerRow_le, Int.floor_le]
    simp [sub_mul, -mem_filter, -union_singleton]
    grw [sum_allowedLoss_mul_log_le]; ring; simpa using D.le_of_hasLogBound)⟩, fun t n y h ↦
    ⟨fun l ↦ #t * finrank ℂ D.Column * (_ * log l),
    fun U ↦ by grw [← mul_sum, sum_allowedLoss_mul_log_le], fun l _ ι ϑ c ↦
    (exists_indexDvd_Bmu_divisible (Int.ceil_lt_add_one _)).elim fun n a ↦ a.2.elim fun _ b ↦
    (IndexDvd.sup (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)) (f :=
    ((q : ℂ) • D.projectedPoincare · |>.restrictScalars embValRing)) (fun s ↦ b.1.comap
    (D.ramifiedColumns.subtype.restrictScalars _) le_rfl fun φ _ h ↦ congr($((D.Θ ϑ).map_smul ..) ∈
    integralForms ι).mpr (goodProjTranslate_mem_integralForms ι (fun g ↦ by
    erw [weylGauge_smul, congr($(S ..).1 g)]
    simpa [v, weylGauge_smul, ← Int.floor_neg] using (b.2 _ _ (G ϑ) c _ h φ.2).2 g) s)) t _ y
    fun k ↦ subset_span (.inl (Set.image2_subset_left (by exact fun _ ↦ (· l)) (h k)))).imp
    fun u ⟨k, h⟩ ↦ ⟨?_, h⟩⟩⟩
  · apply (Valuation.valuationSubring.integers _).le_of_dvd at k
    simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at k
    grw [← k, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
    linarith [mul_le_mul_of_nonneg_right a.1 (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]

/-- Enough forms: columns and rows are non-zero, and for some set t ⊂ 𝖦 with #t·dim(columns) ≤
5D log(1 + b²), D = dim(rows), the images of the maps `Data.projectedPoincare` s, s ∈ t, span
dimension at least (1 − 4/b²)D. -/
lemma Data.enough_forms : 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
  ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤
  finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := have := D.columnCoords.nontrivial
  ⟨finrank_pos, D.finrank_rows_ne_zero.pos, (exists_few_translates (W :=
    D.rows) (HasLogBound.pos D) (D.ramifiedColumns_fill_rows _)).imp fun _ ↦ .imp (by simp)
    (·.trans (mod_cast finrank_mono (iSup₂_mono fun _ _ _ ⟨φ, e⟩ ↦ ⟨⟨_, φ, rfl⟩, e⟩)))⟩

```

## `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Filling/FillingTheorem.lean` (47 lines)
```lean
import New.Filling.Moments
import New.Seesaw.UnfoldingStages
import New.Filling.RowDimension

/-! Translates of the columns fill the rows. For every subspace F of the rows, some level translate of the projected Poincaré series keeps, modulo F, ramified columns of dimension at least nearly ½(1 − dim F/dim rows) times that of all columns, so rows exist and few translates span almost all rows, which gives the basis for the Gram determinant. Spanning by Poincaré series and the link between least second moment and tight frames are known. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Compactly supported Poincaré series and existence of cusp forms, 2010. -/

open Filling Module Submodule

variable {P} (D : Data P) (c : ℂˣ)

/-- The Poincaré series 𝒫 as a linear map from columns on X₀ to forms of parameter ς and level g
on Y₀, chosen to realise `Filling.Fits.poincare`. -/
noncomputable def Data.poincare : D.Column →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.filling_fits.poincareMap.1 ∘ₗ D.columnCoords

/-- Filling theorem: for c ≠ 0 and each space F of rows, with φ = dim F / dim(rows), some s in the
finite level group 𝖦 = `Data.G` (e₀ = `Data.e₀` projects to rows) has dim
(|𝖦|e₀s𝒫cE)⁻¹F ≤ ((1 + φ)/2 + b⁻²) dim Col. Here 𝒫 is the Poincaré series and E = `Data.ramifyingOp`
univ maps columns onto ramified columns.

Translates of the columns fill the rows. -/
lemma Data.ramifiedColumns_fill_rows :
  IsSpread (D.goodProjTranslate · ∘ₗ D.poincare ∘ₗ (c.1 • D.ramifyingOp .univ)) (D.b ^ 2)⁻¹ := by
  have := D.hasLogLower_of_le (le_sub_iff_add_le.2 D.le_of_hasLogBound : D.b ^ 9 ≤ D.N - 1)
  have h := Fits.exists_translate_finrank_comap_le (ρ :=
    .comp (D.principalRep _) (.mk' _ (by tauto))) (fun _ _ _ ↦ Space.inner_formRep ..) (fun _ ↦
    (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
    D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
    (filling.eq_1 D ▸ D.le_of_hasLogBound)) (measureReal_pos_of_isLevel (K := D.chosenLevel))
  erw [(?_ : Representation.asAlgebraHom _ _ = (principalRep ..).asAlgebraHom D.e₀), Shape.r,
    card_rowIndex, ← Nat.card_congr (.piCurry _)] at h
  simp_rw [IsSpread, ← D.columnCoords.finrank_eq, ← (D.columnCoords.ofSubmodule' _).finrank_eq] at h
  refine fun F ↦ (h D.finrank_rows_le_mass F).imp' Sigma.uncurry fun _ h ↦
    .trans (mod_cast finrank_mono fun _ ↦ by simpa using!
    id) (((D.ramifyingOp_finrank_comap_and_short .univ _).1.trans (add_le_add h le_rfl)).trans ?_)
  simp [← add_mul, add_assoc, card_piPlaces, filling]; gcongr; use D.le_of_hasLogBound
  open Fint in simp_rw [asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [e₀, goodTupleFamilies, tupleIdem, Finset.prod_univ_sum, Fintype.prod_sigma]; rfl

/-- For admissible data D, the space of rows has nonzero finite dimension over ℂ.

Translates of the columns fill the rows. -/
lemma Data.finrank_rows_ne_zero : finrank ℂ D.rows ≠ 0 := fun e ↦ (D.ramifiedColumns_fill_rows 1
  ⊤).rec fun _ ↦ by erw [finrank_top, e]; norm_num [finrank_pos_iff.2 D.columnCoords.nontrivial,
  ← lt_tsub_iff_left]; use D.lt_of_hasLogBound

```

## `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Data/Different.lean` (367 lines)
```lean
-- Adapted for the Lean 4.33.0 and Mathlib source port.
import Lib.ClassField.Places.CyclotomicCharacter
import New.Endgame.PrimeError

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
places, Galois elements and residue classes; counts of all infinite places of E and of those
congruent to 1 modulo N₀. Permutation of infinite
places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size. -/

noncomputable section

section

open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative

/-- The fixed parameters: a positive multiple N₀ of 18480 and a prime d ≡ N₀/2 − 1 mod N₀
(stated as: N₀ divides 2(d + 1), not d + 1). -/
@[local grind] structure Parameters where
  (N₀ d : ℕ)
  dvd_N₀ : 18480 ∣ N₀
  d_prime : d.Prime
  /-- `d ≡ N₀/2 - 1 mod N₀`. -/
  d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1

namespace Parameters

variable (P : Parameters) (s) {p : ℕ}

instance : NeZero P.N₀ := ⟨by grind [zero_dvd_iff]⟩

@[local grind! .] instance instHeegD : PrimeSevenModEight P.d :=
  @.mk _ ⟨P.4⟩ (by grind [→ dvd_trans])

/-- The natural number 3^c 2^s with c = ⌊log₃ s⌋ + 5, so that 81s < 3^c ≤ 243s for s ≥ 1; c = 5
for s = 0. -/
def _root_.towerDeg := 3 ^ (.log 3 s + 5) * 2 ^ s deriving NeZero

/-- The natural number N₁ = 3^c 2^s N₀, where 3^c 2^s = `towerDeg` s. -/
abbrev N₁ := P.N₀ * towerDeg s

/-- Every prime p dividing N₁ divides (d + 1)/4, the norm of (1 + √−d)/2. -/
lemma dvd_norm_c₀ {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : p ∣ (P.d + 1) / 4 := (hp.dvd_or_dvd
  (m := 2 ^ 3) (.trans (by grind [hp.dvd_mul, hp.dvd_of_dvd_pow, dvd_trans, towerDeg]) (P.5.1.trans
  ⟨1, by grind [PrimeSevenModEight]⟩))).elim (by grind [hp.dvd_of_dvd_pow ·, dvd_trans,
  PrimeSevenModEight]) id

lemma lt_d : 64 < P.d := by grind [→ dvd_trans]

/-- Every prime p dividing N₁ = 3^c 2^s N₀ has χ_K(p) = (p/d) = 1, so it splits in K = ℚ(√−d). -/
lemma chiK_eq_one_of_dvd {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : chiK P.d p = 1 := by
  rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym, mod_right', (Nat.mod_eq_sub_iff one_pos _).2,
    ← one_left (4 * p - 1), ← mod_left' (Int.add_emod_right 1 _)] <;>
    grind [hp.pos, Nat.mul_dvd_of_dvd_div, dvd_norm_c₀, =_ div_four_left, PrimeSevenModEight]

lemma thirteen_le_of_chiK_ne_one (hp : p.Prime) : chiK P.d p ≠ 1 → 13 ≤ p := Not.imp_symm fun _ ↦
  P.chiK_eq_one_of_dvd hp (.trans (by interval_cases p <;> trivial) (P.3.mul_right (towerDeg 0)))

/-- The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. -/
abbrev K := QuadField P.d

/-- The natural number M_ω = (N₀d)^(s+6); it is the order of the residue characters ω_w at the
chosen places. -/
def Mω := (P.N₀ * P.d) ^ (s + 6) deriving NeZero

/-- The number N₁d divides M_ω = `Parameters.Mω`, for every exponent s. -/
lemma N₁_mul_d_dvd_M_omega {P s} : N₁ P s * P.d ∣ P.Mω s := by grw [mul_right_comm, towerDeg,
  Nat.log_le_self, Mω, s.le_add_right, ← mul_pow, (by grind : 3 * 2 ∣ P.N₀ * _), ← pow_succ']

lemma coprime_N₁_d : (P.N₁ s).Coprime P.d :=
  (P.4.coprime_iff_not_dvd.2 ((P.chiK_eq_one_of_dvd P.4).mt (by simp [chiK]))).symm

/-- The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order N₁ =
3^c 2^s N₀. -/
def E := CyclotomicField (P.N₁ s) P.K deriving Field, Algebra P.K, NumberField

/-- The infinite places of the field E = K(ζ) of exponent s; they carry the group structure of
Gal(E/K) (`Parameters.galOfPlace`). -/
protected abbrev Φ := InfinitePlace (P.E s)

/-- The real number Ω = exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's constant and rd_E the
root discriminant of E. -/
def bigOmega := (chowlaSelbergConst P.d).exp * (2 * .pi / rootDiscr (P.E s))

instance : IsCyclotomicExtension {P.N₁ s} P.K (P.E s) := CyclotomicField.isCyclotomicExtension ..

/-- The N₁-th cyclotomic polynomial is irreducible over K = ℚ(√−d). -/
lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.N₁ s) P.K) := let M := cycloField P.d
  have hζ := zeta_spec (P.N₁ s) M (CyclotomicField (P.N₁ s) M)
  (monic ..).irreducible_of_irreducible_map
    (QuadField.nonempty_algHom_of_isPrimitiveRoot _ (zeta_spec _ ℚ M)).1 _ (by simpa using ((
    associated_of_dvd_of_natDegree_le (minpoly.dvd _ _ (aeval_zeta ..)) (monic ..).ne_zero (by
    simpa [← Module.finrank_mul_finrank ℚ M, (hζ.powerBasis _).finrank, ↓Rat.finrank P.d, pos,
    natDegree_cyclotomic] using
      totient_mul_totient_le_finrank _ _ (coprime_N₁_d ..) hζ ((zeta_spec _ ℚ M).map_of_injective
    (algebraMap ..).injective))).irreducible (minpoly.irreducible (.of_finite ..))))

/-- A chosen ℚ-algebra embedding of E = K(ζ), ζ of order N₁, into the cyclotomic field
ℚ(ζ_{N₁d}). -/
def toCycloField {P s} : E P s →ₐ[ℚ] cycloField (P.N₁ s * P.d) :=
  have hζ := zeta_spec (P.N₁ s * _) ℚ (cycloField (P.N₁ s * P.d))
  let := (QuadField.nonempty_algHom_of_isPrimitiveRoot P.d (hζ.pow one_le rfl)).toAlgebra
  (SplittingField.lift _ (by simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le
    (mul_comm ..))])).toRatAlgHom

instance : IsAbelianGalois ℚ (P.E s) := (isAbelianGalois {P.N₁ s * P.d} ..).of_algHom toCycloField

instance : IsAbelianGalois P.K (P.E s) := .tower_top ℚ ..

instance : IsTotallyComplex (P.E s) := isTotallyComplex_of_algebra P.K _

lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ} (h : InfinitePlace.mk φ.1 = .mk ψ.1) : φ = ψ :=
  (mk_eq_iff.1 h).elim (by grind [AlgHom]) (by simpa using congr($(·).comp (algebraMap P.K _)))

/-- `Gal(E/K)` acts simply transitively on the infinite places. -/
instance : CommGroup (P.Φ s) := (Equiv.ofBijective (fun g : Gal(P.E s/P.K) ↦
  InfinitePlace.mk (lift.comp g.toAlgHom).1) ⟨fun _ _ h ↦ AlgEquiv.ext (lift.injective
  congr($(P.algHom_eq_of_mk_eq s h) ·)), fun _ ↦ (exists_smul_eq_of_comap_eq (w := .mk lift.1)
  (by subsingleton)).elim (⟨·⁻¹, ·⟩)⟩).symm.commGroup

/-- The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K): the place named
by a goes to the automorphism ζ ↦ ζ^a. -/
def galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _

/-- The group isomorphism from the group Φ of infinite places of E to (ℤ/N₁)^×: the
identification Φ = Gal(E/K) (`Parameters.galOfPlace`) followed by the cyclotomic character. -/
def placeMulEquiv := (P.galOfPlace s).trans (autEquivPow _ (P.irreducible_cyclotomic s))

/-- The infinite place of E named by the class of the integer ν modulo N₁ if ν is prime to N₁,
and the identity place otherwise. -/
def placeOfInt ν := if h : IsUnit (Int.cast ν) then (P.placeMulEquiv s).symm h.unit else 1

/-- For a divisor m of N₁, the homomorphism from the group of infinite places of E, identified
with (ℤ/N₁)^×, to (ℤ/m)^× given by reduction modulo m. -/
def placeClass {s m} (d : m ∣ P.N₁ s) := (ZMod.unitsMap d).comp (P.placeMulEquiv s).toMonoidHom

/-- A chosen primitive N₁-th root of unity ζ in E. -/
def ζ := zeta (P.N₁ s) P.K (P.E s)

/-- The embeddings over `K`. -/
instance : CMType (P.E s) :=
  {Φ v := (lift.comp (P.galOfPlace s v).toAlgHom).1, mk_Φ := (galOfPlace ..).left_inv}

@[simp] lemma phi_algebraMap v x : Φ v (algebraMap P.K (P.E s) x) = x := by simp [Φ]

end Parameters

open Finset Fintype IsCoprime ZMod

/-- For a prime p dividing N, the cyclotomic polynomials over any commutative ring satisfy
Φ_N(X^{p^k}) = Φ_{Np^k}(X). -/
lemma Parameters.expand_pow_cyclotomic {p N} (h : p.Prime) (e : p ∣ N) k R [CommRing R] :
    expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k <;> simp [*, pow_succ', expand_mul, e.mul_right]; ring

variable {P : Parameters} {s} {ν : ℤ}

lemma Parameters.expand_towerDeg_cyclotomic : expand ℂ (towerDeg s) (cyclotomic P.N₀ ℂ) =
  cyclotomic (P.N₁ s) ℂ := by erw [expand_mul, expand_pow_cyclotomic,
  expand_pow_cyclotomic] <;> norm_num <;> grind [Parameters, towerDeg]

/-- The number of infinite places of E is 3^c 2^s φ(N₀), where 3^c 2^s = `towerDeg` s and φ is
Euler's totient function. -/
lemma Parameters.card_infinitePlace_E s : numInfPlaces (P.E s) =
  towerDeg s * P.N₀.totient := by simp [mul_comm, card_congr (placeMulEquiv ..).1,
  ← natDegree_cyclotomic _ ℂ, ← expand_towerDeg_cyclotomic, natDegree_expand]

/-- Exactly N₁/N₀ = 3^c 2^s = `towerDeg` s infinite places of E, read as elements of (ℤ/N₁)^×,
are congruent to 1 modulo N₀. -/
lemma Parameters.card_placeClass_eq d : #{v | @placeClass P s P.N₀ d v = 1} = towerDeg
  s := by simpa [card_infinitePlace_E, ne, placeClass, Subgroup.index_ker, Fintype.card_subtype,
  unitsMap_surjective, ↓MonoidHom.mem_ker] using! (P.placeClass d).ker.card_mul_index

/-- The chosen element ζ of E is a primitive root of unity of order N₁ = 3^c 2^s N₀, where 3^c
2^s = `towerDeg` s. -/
lemma Parameters.isPrimitiveRoot_zeta : IsPrimitiveRoo
-- ... [TRUNCATED] ...
en_mul : differentIdeal ℤ _ =
  span {P.relDifferentGen s * P.sqrtNegDInE s} := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 P.K)]
  simp [← (relDifferent_spec isPrimitiveRoot_zetaInt).2, span_mul_span]

/-- The integer N₁d lies in the different of E over ℚ. -/
lemma cycloConductor_mem_different : ↑(P.N₁ s * P.d) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  grw [Nat.cast_mul, different_eq_span_relDifferentGen_mul, mem_span_singleton,
    relDifferentGen_dvd_N₁, sqrtNegDInE_dvd]

lemma exists_unit_mul_relDifferentGen_real : ∃ c, star c * c = 1 ∧ star (c * P.relDifferentGen s) =
  c * P.relDifferentGen s := by
  rw [relDifferentGen, cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_zetaInt,
    ← mul_prod_erase (a := zetaInt ..)]
  refine induction_on' (erase ..) ⟨1, ?_⟩ ?_ <;> simp [isPrimitiveRoot_zetaInt.isPrimitiveRoot_iff]
  rintro _ _ - l - h rfl - _ k _ _
  cases (h.of_dvd_right (by grind [Parameters])).odd_of_right
  use StablyUnram.exists_i_c₀.choose * k * star (zetaInt ..) ^ ‹ℕ›.succ
  repeat simp_all <;> grind [star_zetaInt_pow_mul, pow_mul']

/-- The integer ϖ_E = c·P'(ζ)·√−d of E, for a chosen c with c̄c = 1 and c·P'(ζ) real: a purely
imaginary generator of the different of E. -/
def ϖ P s :=
  (@exists_unit_mul_relDifferentGen_real P s).choose * (P.relDifferentGen s * P.sqrtNegDInE s)

/-- The integer ϖ_E = `Parameters.ϖ` of E is purely imaginary: its complex conjugate is −ϖ_E. -/
lemma star_ϖ : star (P.ϖ s) = -P.ϖ s := by grind [ϖ, star_mul, star_sqrtNegDInE]

/-- The different of E over ℚ is the principal ideal generated by ϖ_E (`Parameters.ϖ`). -/
lemma different_eq_span_varpi : differentIdeal ℤ _ = span {P.ϖ s} := by
  grind [ϖ, span_singleton_mul_left_unit, isUnit_iff_exists, different_eq_span_relDifferentGen_mul]

/-- The product of the absolute values of ϖ_E over the infinite places of E equals rd_E raised
to the number of infinite places, rd_E the root discriminant. -/
lemma prod_varpi_eq_rootDiscr_pow : ∏ v : P.Φ s, v (P.ϖ s).val =
  rootDiscr (P.E s) ^ numInfPlaces (P.E s) := by
  rcases congr(√$(prod_eq_abs_norm (P.ϖ s).val)), congr(√$(@different_eq_span_varpi P s).absNorm)
  simp_all [← coe_norm_int, absNorm_differentIdeal (P.E s), abs_discr_eq_rootDiscr_pow,
    (rootDiscr_pos _).le]

lemma infinitePlace_apply_varpi (v : P.Φ s) : v (P.ϖ s).val = v (P.relDifferentGen s) * √P.d :=
  mk_Φ v ▸ by simp [ϖ, -sqrtNegDInE, -mk_Φ, by
  simpa using congr(√‖Φ v $(exists_unit_mul_relDifferentGen_real.choose_spec.1).val‖)]

```

## `LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Data/DataExist.lean` (108 lines)
```lean
import New.Endgame.OneSidedCriterion
import New.Seesaw.IndexTypes

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Known result: Behrend's construction for several equations at once. Here all ratios up to a given
bound are avoided at once, in a coset of a cyclic group seen through a homomorphism, with the
explicit count of points on a sphere. Source: Shapira, Behrend-type constructions for sets of linear
equations, Acta Arith. 2006, Thm 1 (after Behrend, PNAS 32, 1946).

This file: Admissible data exist for large x; Behrend sets and class-group pigeonhole as inputs. -/


open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- Behrend: let φ : G → H map commutative groups, L > 0, (LM)ⁿ ≤ ord φ(g). Some finite T ⊆
{cgᵉ} has |T| ≥ Mⁿ/(nM²), and σ, σy, σz ∈ T, φ(y)ʲ = φ(z)ⁱ, 0 < i < j ≤ L force φ(y) = 1.

Known result: Behrend's construction for several equations at once. -/
lemma exists_three_term_free {G H} [CommGroup G] [CommGroup H] (φ : G →* H) c g (n M L : ℕ)
    (hL : 0 < L) (h : (L * M) ^ n ≤ orderOf (φ g)) : ∃ T, (∀ σ ∈ T, ∃ e, σ = c * g ^ e) ∧
    (M ^ n / (n * M ^ 2) : ℝ) ≤ #T ∧ ∀ i j, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T, φ
    (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1 := (exists_large_sphere n M).elim fun k _ ↦ by
  have := pow_injOn_Iio_orderOf.comp map_injOn fun _ k ↦ h.trans' (finFunctionFinEquiv (⟨_, k ·⟩)).2
  use image (c * g ^ map (L * M) ·) (sphere n M k)
  rw [card_image_iff.2 fun _ a _ b _ ↦ this.mono (fun v k ↦ show ∀ i, _ from fun i ↦ ?_)
    a b ?_] <;> simp_all
    [← map_pow, sphere, Behrend.box, -map_apply, ↓forall_mem_image] <;> try nlinarith [k.1 i]
  intro i j _ o _ u hu _ v hv _ w hw _ H
  obtain ⟨a, ha, rfl⟩ := lt_iff_exists_add.1 o
  have e := @this ((i + a) • v) (by simp; nlinarith [hv ·]) (i • w + a • u)
    (by simp; nlinarith [hu ·, hw ‹_›]) (by simpa [pow_add, pow_mul', ↓div_pow,
    div_eq_iff_eq_mul, ← mul_assoc, -map_apply, -nsmul_eq_mul] using H)
  simp [by simpa [← mul_sum, *, ← add_mul, ha.ne', mul_left_comm i] using show
    ∑ l, (i + a) * (a * Int.natAbs (u l - v l) ^ 2 + i * v l ^ 2) =
    ∑ l, i * (i * w l ^ 2 + a * u l ^ 2) by simp [funext_iff] at e; zify at *; grind]

/-- Pigeonhole in the class group: among h + 1 pairs of prime ideals (I_i, J_i) of a number
field of class number h, with every I_i J_i principal, there are i ≠ j with I_i J_j
principal. -/
lemma exists_mul_principal {K} [Field K] [NumberField K] {I J : Fin (classNumber K + 1) → FinPlace
  K} (H : ∀ i, ((I i).1 * (J i).1).IsPrincipal) : ∃ i j, i ≠ j ∧ ((I i).1 * (J j).1).IsPrincipal :=
  let c (v : FinPlace K) := mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero v.3⟩
  have e v w : _ ↔ c v * c w = 1 := by rw [← map_mul, mk0_eq_one_iff]
  by simp_all; grind [Fintype.exists_ne_map_eq_of_card_lt (c ∘ I) (card_fin _).ge]

/-- Let 0 < ε < 1/100. For all large x there are admissible data with scale x, log x₁ = x^{ε/6}
≥ (10⁶ log x)², log log b = ε log x, and at least 3^c 2^s / log b thick places. -/
lemma exists_data P {ε : ℝ} (e0 : 0 < ε / 6) (e1 : ε < 1 / 100) : ∀ᶠ x in atTop, ∃ D : Data P,
    D.x = x ∧ log D.x₁ = x ^ (ε / 6) ∧ (1e6 * log x) ^ 2 ≤ log D.x₁ ∧
    log (log D.b) = ε * log x ∧ towerDeg D.s / log D.b ≤ #D.thick := by
  have ⟨n, h⟩ := exists_nat_gt (99 * P.N₀ * P.d / (ε / 6) ⊔ 6)
  have E (k : ℕ) := tendsto_exp_mul_div_rpow_atTop k _ e0
  have ev k c := E k (mem_atTop c)
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [E 0 (exists_prime_modEq_one_log_mem (P.N₀ * P.d) n (by grind [Parameters])),
    ev 2 1e12, ev (n + 1)
    ((P.N₀ * 8019 + 2) * 10368 ^ n), mem_atTop 1, ev 0 (2 * classNumber P.K + 1e6), Ioi_mem_atTop 0,
    mem_atTop 2, ev 0 (1e12 * P.c).exp, ev 1 (8019 * 2 ^ n * n)] with x hg h3 hL lx h5 x0 _ hf hC
  simp_all [↓rpow_natCast, le_div_iff₀, div_lt_iff₀, ← exp_mul, mul_comm x]
  have N (x y : ℝ) (e : 1 ≤ x := by simp; bound) (h : 1 < y := by simp) := exists_nat_pow_near e h
  obtain ⟨⟨h, n0⟩, ⟨o, m1, m2⟩, e, r1, r2⟩ := h, N (x / 2).exp 2, N (5 * x).exp 3
  let s := (o + 1) * 22
  have s8 : s ≤ 32 * x := by simp [s, pow_le_iff_le_log, exp_pos] at *; nlinarith [log_two_gt_d9]
  have W0 := exp_pos (ε / 6 * x)
  have ⟨k, k1, k2⟩ := N (2 ^ s / _) (2 ^ n) ((one_le_div W0).2 (by
    grw [pow_mul, ← le_self_pow₀, ← m2, e1] <;> bound)) (mod_cast by grind)
  set W := exp (_ * x)
  have Y i j (h : i ≤ j := by lia) : W ^ i ≤ W ^ j := by bound
  have s6 := @pow_le_of_le_log ((P.N₀ * P.d) ^ ((s + 6) * 2)) W n W0 (by
    grw [log_pow, log_exp, ← mul_assoc, ← h, log_le_self] <;> simp [field]; grind)
  have s5 : 2 ^ s ≤ W ^ n := s6.trans' (mod_cast by gcongr <;> nlinarith only [P.lt_d, pos P.N₀])
  obtain ⟨hg, w2⟩ := hg _ (by lia) s6, Y 2 6
  simp [pow_mul, field] at hg k2
  choose i1 p hp hm l u using fun i : Fin (classNumber P.K + 1) ↦ have : 0 ≤ i * W ∧ (i + 1) * W * 2
    ≤ W ^ 2 := ⟨by bound, by grw [i.is_le]; nlinarith only [h5]⟩; And.intro this (hg (10 * W ^ 6
    + 2 * i * W) (by bound) (by nlinarith only [this, Y 7 n, w2, h5]))
  have hN i := (hm i).of_dvd (P.N₁_mul_d_dvd_M_omega.pow out)
  choose I J nI nJ eJ using fun i ↦ have := Fact.mk (hp i); (FinPlace.exists_natCast_mem P.K
      (p i)).imp fun w h ↦ (prime_inert_or_eq_mul w h).imp fun _ ↦
      (·.2.resolve_left (by simp [(q_eq_iff_legendreSym_ne_neg_one w h).2, sq,
      P.chiK_eq_one_of_modEq_one (hN i), (hp i).ne_one]))
  have ⟨i, j, ne, α, hα⟩ := exists_mul_principal (⟨_, eJ · |>.symm⟩)
  let M := P.N₀ * 3 ^ (Nat.log 3 s + 5)
  have := @Parameters.placeClass_placeOfInt P s (M + 1) (mod_cast by simp [M])
  have ⟨T, t1, t2, t⟩ := exists_three_term_free (P.placeClass P.two_pow_dvd_N₁) (P.placeOfInt s
    (-1)) (P.placeOfInt s (M + 1)) n (2 ^ k) (324 * s) (by lia) (le_of_mul_le_mul_left (.trans (by
    unfold M; norm_cast; grw [pow_add, Nat.pow_log_le_add_one]; rify
    grw [← (le_div_iff₀ W0).1 k1, lx, ← hL, s8, s8]; ring; rfl)
    (@two_pow_le_of_pow_eq_one (M + 1) (mod_cast by
    simp) _ s (orderOf_pos _) (this ▸ Units.ext_iff.1 (pow_orderOf_eq_one _)))) (pos _))
  refine ⟨⟨_, W ^ 6, W, s, _, _, s8, T, p ∘ ![i, j], α, ?_, ?_, ?_, ⟨o, rfl, rfl⟩, ⟨e, rfl⟩,
    fun _ k ↦ (by cases t1 · ·; simp [*, P.placeClass_placeOfInt isCoprime_one_left.neg_left,
    Units.ext_iff, (ZMod.natCast_eq_zero_iff M _).2 k]), t, ?_, ?_, fun _ ↦ (hm _).symm.dvd',
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    rify; grw [← log_lt_log_iff, u, ← l] <;> simp [(hp _).pos]; bound).injective.comp
    (by simpa), by
    simp [pow_le_iff_le_log, le_pow_iff_log_le, (hp _).pos, exp_pos]; grind, ?_, ?_⟩, ?_⟩ <;>
    simp [m2.le, r2.le, ← absNorm_span_eq_mul_star, ← hα, nI, nJ, hp, hN]
  simp [W]; and_intros <;> nlinarith only [e0, e1, w2, lx, h3, hf, h5]
  iterate 2 simpa [pow_succ']
  grw [← le_sqrt_of_sq_le w2]; intros
  apply hg <;> grind
  use by bound, by simp [W, field]
  grw [← t2, towerDeg, pow_add, Nat.pow_log_le_add_one]; simp; grw [k2, s8, pow_succ,
    pow_right_comm]
  field; grw [(lt_of_pow_lt_pow_left₀ n W0.le (by grw [← s5, pow_right_comm, k1]; bound) :), lx]
  nlinarith only [hC, Y 3 5]

```

## `LeanCutout/QUASIQUASI-RIEMANN-HYPOTHESIS/ae2d1401c94fa8d4c3c2d178d8a2965df0010718/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/AWPIRH/ThetaEntire.lean` (116 lines)
```lean
import AWPIRH.XiCore

/-!
Entire descent of the ACTUAL centered xi through the square map.

The principal square root is only used where its behavior has been justified.
At a nonzero center z0, sqrt(z0)*sqrt(z/z0) is differentiable at z0, because
z/z0 = 1 there. Its square is z everywhere. The previously proved theta_square
then identifies the resulting local expression with the literal theta.
At zero, continuity and the removable-singularity theorem finish the descent.
No nonvanishing assertion about xi away from the existing positive anchor enters.
-/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace AWPIRH

/-- The square root is differentiable at 1, a point of its slit domain. -/
theorem sqrt_differentiableAt_one :
    DifferentiableAt ℂ Complex.sqrt (1 : ℂ) := by
  have hslit : (1 : ℂ) ∈ Complex.slitPlane := by
    exact Or.inl (by norm_num)
  have h : DifferentiableAt ℂ (fun z : ℂ => z ^ (2 : ℂ)⁻¹) (1 : ℂ) :=
    differentiableAt_id.cpow_const hslit
  have hsqrt : Complex.sqrt = (fun z : ℂ => z ^ (2 : ℂ)⁻¹) := by
    funext z
    simp only [Complex.sqrt]
  rw [hsqrt]
  exact h

/-- At the branch point zero, only continuity is needed or claimed. -/
theorem sqrt_continuousAt_zero : ContinuousAt Complex.sqrt (0 : ℂ) := by
  have h : ContinuousAt (fun z : ℂ => z ^ (2 : ℂ)⁻¹) (0 : ℂ) :=
    Complex.continuousAt_cpow_const_of_re_pos
      (Or.inl (by norm_num)) (by norm_num)
  have hsqrt : Complex.sqrt = (fun z : ℂ => z ^ (2 : ℂ)⁻¹) := by
    funext z
    simp only [Complex.sqrt]
  rw [hsqrt]
  exact h

/-- A root normalized around a nonzero center; not a global analytic branch. -/
def normalizedSqrt (z0 z : ℂ) : ℂ :=
  Complex.sqrt z0 * Complex.sqrt (z / z0)

theorem normalizedSqrt_sq {z0 : ℂ} (hz0 : z0 ≠ 0) (z : ℂ) :
    (normalizedSqrt z0 z) ^ 2 = z := by
  rw [normalizedSqrt, mul_pow, complex_sqrt_sq, complex_sqrt_sq]
  field_simp [hz0] <;> ring

theorem normalizedSqrt_differentiableAt {z0 : ℂ} (hz0 : z0 ≠ 0) :
    DifferentiableAt ℂ (normalizedSqrt z0) z0 := by
  have hdiv : DifferentiableAt ℂ (fun z : ℂ => z / z0) z0 := by
    simpa only [div_eq_mul_inv] using
      (hasDerivAt_mul_const (𝕜 := ℂ) (x := z0) z0⁻¹).differentiableAt
  have hsqrt : DifferentiableAt ℂ Complex.sqrt (z0 / z0) := by
    rw [div_self hz0]
    exact sqrt_differentiableAt_one
  have hcomp : DifferentiableAt ℂ
      (fun z : ℂ => Complex.sqrt (z / z0)) z0 := by
    exact DifferentiableAt.fun_comp'
      (f := fun z : ℂ => z / z0) (g := Complex.sqrt) z0 hsqrt hdiv
  have hmul : DifferentiableAt ℂ
      (fun w : ℂ => Complex.sqrt z0 * w) (Complex.sqrt (z0 / z0)) :=
    (hasDerivAt_const_mul (𝕜 := ℂ)
      (x := Complex.sqrt (z0 / z0)) (Complex.sqrt z0)).differentiableAt
  change DifferentiableAt ℂ
    (fun z : ℂ => Complex.sqrt z0 * Complex.sqrt (z / z0)) z0
  exact DifferentiableAt.fun_comp'
    (f := fun z : ℂ => Complex.sqrt (z / z0))
    (g := fun w : ℂ => Complex.sqrt z0 * w) z0 hmul hcomp

theorem theta_eq_normalizedSqrt {z0 : ℂ} (hz0 : z0 ≠ 0) (z : ℂ) :
    theta z = centeredXi (normalizedSqrt z0 z) := by
  have h := theta_square (normalizedSqrt z0 z)
  simpa only [normalizedSqrt_sq hz0 z] using h

theorem theta_differentiableAt_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ theta z := by
  have heq : theta = fun w : ℂ => centeredXi (normalizedSqrt z w) := by
    funext w
    exact theta_eq_normalizedSqrt hz w
  rw [heq]
  exact (centeredXi_differentiable (normalizedSqrt z z)).comp z
    (normalizedSqrt_differentiableAt hz)

theorem theta_continuousAt_zero : ContinuousAt theta (0 : ℂ) := by
  change ContinuousAt (fun z : ℂ => centeredXi (Complex.sqrt z)) (0 : ℂ)
  exact (centeredXi_differentiable (Complex.sqrt 0)).continuousAt.comp
    sqrt_continuousAt_zero

theorem theta_analyticAt_zero : AnalyticAt ℂ theta (0 : ℂ) := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hpunct : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
    exact hpunct.mono (fun z hz => theta_differentiableAt_of_ne_zero hz)
  · exact theta_continuousAt_zero

theorem theta_differentiable : Differentiable ℂ theta := by
  intro z
  by_cases hz : z = 0
  · subst z
    exact theta_analyticAt_zero.differentiableAt
  · exact theta_differentiableAt_of_ne_zero hz

theorem theta_analyticAt (z : ℂ) : AnalyticAt ℂ theta z :=
  theta_differentiable.analyticAt z

theorem theta_entire : AnalyticOnNhd ℂ theta Set.univ := by
  intro z _
  exact theta_analyticAt z

theorem theta_continuous : Continuous theta :=
  theta_differentiable.continuous

end AWPIRH

```

## `LeanCutout/QUASIQUASI-RIEMANN-HYPOTHESIS/ae2d1401c94fa8d4c3c2d178d8a2965df0010718/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/AWPIRH/XiCore.lean` (139 lines)
```lean
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Actual Mathlib xi, not an arbitrary RH proposition or model zero predicate.
The completion and nonvanishing proofs adapt the supplied native archives.
-/

set_option autoImplicit false
noncomputable section
namespace AWPIRH

def xi (s : ℂ) : ℂ :=
  (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

def centeredXi (w : ℂ) : ℂ := xi ((1 / 2 : ℂ) + w)

def NontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧
    (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1

theorem xi_differentiable : Differentiable ℂ xi := by
  intro s
  have hL : DifferentiableAt ℂ completedRiemannZeta₀ s :=
    differentiable_completedZeta₀ s
  unfold xi
  fun_prop

theorem xi_reflection (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem centeredXi_differentiable : Differentiable ℂ centeredXi := by
  intro w
  unfold centeredXi
  exact (xi_differentiable ((1 / 2 : ℂ) + w)).comp w (by fun_prop)

theorem centeredXi_even (w : ℂ) : centeredXi (-w) = centeredXi w := by
  unfold centeredXi
  have h := xi_reflection ((1 / 2 : ℂ) + w)
  convert h using 1 <;> ring

theorem nontrivialZero_ne_zero {s : ℂ} (hs : NontrivialZero s) : s ≠ 0 := by
  intro h
  have hz := hs.1
  rw [h, riemannZeta_zero] at hz
  norm_num at hz

theorem gammaR_ne_zero_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) :
    s.Gammaℝ ≠ 0 := by
  intro hGamma
  rcases Complex.Gammaℝ_eq_zero_iff.mp hGamma with ⟨n, hn⟩
  cases n with
  | zero =>
      have hs0 : s = 0 := by simpa using hn
      exact nontrivialZero_ne_zero hs hs0
  | succ n =>
      apply hs.2.1
      refine ⟨n, ?_⟩
      simpa [Nat.cast_succ, neg_mul] using hn

theorem completedZeta_zero_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) :
    completedRiemannZeta s = 0 := by
  have hs0 := nontrivialZero_ne_zero hs
  have hg := gammaR_ne_zero_of_nontrivialZero hs
  have hd : completedRiemannZeta s / s.Gammaℝ = 0 := by
    calc
      _ = riemannZeta s := (riemannZeta_def_of_ne_zero hs0).symm
      _ = 0 := hs.1
  exact (div_eq_zero_iff.mp hd).resolve_right hg

theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) / 2) * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  unfold xi
  field_simp [hs0, h1s]
  <;> ring

theorem xi_zero_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) : xi s = 0 := by
  rw [xi_eq_completed (nontrivialZero_ne_zero hs) hs.2.2,
    completedZeta_zero_of_nontrivialZero hs]
  simp

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases h1 : s = 1
  · subst s
    norm_num [xi]
  · have hzeta : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
    intro hxi
    apply hzeta
    rw [riemannZeta_eq_mul_completedRiemannZeta₀]
    have hraw : 1 + s * (s - 1) * completedRiemannZeta₀ s = 0 := by
      simpa [xi] using hxi
    have h1ms : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hnum : s * completedRiemannZeta₀ s - 1 - s / (1 - s) = 0 := by
      calc
        _ = -(1 + s * (s - 1) * completedRiemannZeta₀ s) / (1 - s) := by
          field_simp [h1ms]
          <;> ring
        _ = 0 := by rw [hraw]; simp
    rw [hnum]
    simp

/-- Pointwise even descent; global analyticity is a separate implementation block. -/
def theta (z : ℂ) : ℂ := centeredXi (Complex.sqrt z)

theorem complex_sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  simpa [Complex.sqrt] using Complex.cpow_ofNat_inv_pow z 2

theorem theta_square (w : ℂ) : theta (w ^ 2) = centeredXi w := by
  have hsq : (Complex.sqrt (w ^ 2)) ^ 2 = w ^ 2 := complex_sqrt_sq _
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with h | h
  · simp [theta, h]
  · simpa [theta, h] using centeredXi_even w

theorem theta_one : theta 1 = xi (3 / 2 : ℂ) := by
  have h : (1 / 2 : ℂ) + 1 = 3 / 2 := by ring
  simpa [theta, centeredXi] using congrArg xi h

theorem theta_one_ne_zero : theta 1 ≠ 0 := by
  rw [theta_one]
  apply xi_ne_zero_of_one_le_re
  norm_num

theorem theta_zero_of_nontrivialZero {s : ℂ} (hs : NontrivialZero s) :
    theta ((s - 1 / 2) ^ 2) = 0 := by
  rw [theta_square]
  have hshift : (1 / 2 : ℂ) + (s - 1 / 2) = s := by ring
  simpa [centeredXi, hshift] using xi_zero_of_nontrivialZero hs

end AWPIRH

```
