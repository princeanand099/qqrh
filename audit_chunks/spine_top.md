# Spine Top-Level Files

## `extracted/qqrh-part-a/QQRH_PartA/Combined.lean`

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

## `extracted/qqrh-part-a/QQRH_PartA/main.lean`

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

## `extracted/rh-red/RHRed/LocalCap.lean`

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

## `extracted/rh-red/RHRed/Box.lean`

```lean
import Mathlib
import DonorReciprocal

/-! The finite set and multiplicities used by the truncated formula at
    conductor one. No zero location estimate is built into the definitions. -/

noncomputable section
namespace RHRed.Box

abbrev principal : DirichletCharacter ℂ 1 := 1

theorem primitive_one : principal.IsPrimitive :=
  DirichletCharacter.isPrimitive_one_level_one

def zeros (T : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < T ∧
    DirichletCharacter.LFunction principal z = 0}

def mult (z : ℂ) : ℝ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction principal) z : ℝ)

def weight (z : ℂ) : ℝ := mult z / ‖z‖ / ‖z + 1‖

def wave (z : ℂ) (u : ℝ) : ℂ := (mult z : ℂ) * ((u : ℂ) ^ z / z)

theorem zeros_finite {T : ℝ} (hT : 2 ≤ T) : (zeros T).Finite := by
  obtain ⟨_, _, h⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  exact (h 1 principal primitive_one T T hT le_rfl).1

theorem mult_nonneg (z : ℂ) : 0 ≤ mult z := Nat.cast_nonneg _

end RHRed.Box
end
```

## `extracted/rh-red/RHCriterion.lean`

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

## `extracted/rh-red/RHInterchange.lean`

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

