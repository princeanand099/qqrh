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
