import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SingularSeries
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SingularIntegral

/-!
# Major Arcs Lower Bound for `Cyc5`

Proves:
* `measurableSet_majorUnion`: measurability of the 4D major-arc union `majorUnion Q δ`
* Pairwise disjointness of 4D major arcs when `2 * δ < 1 / Q^2`
* 4D periodic-arc integral reduction on `[0, 1]^4` to `∑_{q ≤ Q} ∑_{a} ∫_{[-δ, δ]^4}`
* Pointwise major-arc approximation of `primeExpSum` via `BoxSiegelWalfiszProp` and
  an `M^4` sub-box partition (avoiding 4D Abel summation)
* `major_arcs_lower_bound`: unconditional lower bound `c_maj * N^2` on the real part
  of the 4D major-arc integral assuming `BoxSiegelWalfiszProp`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory intervalIntegral
open scoped Classical

/-! ### Section 1: `distToInt` Properties and Measurability of `majorUnion` -/

lemma maj_distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) :
    distToInt x ≤ |x - (k : ℝ)| := by
  unfold distToInt
  by_cases h : k = round x
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hz : (1 : ℤ) ≤ |round x - k| := by
        have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        rcases lt_or_gt_of_ne hne with h1 | h1
        · rw [abs_of_neg h1]; omega
        · rw [abs_of_pos h1]; omega
      exact_mod_cast hz
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]
      linarith [abs_sub (x - (k : ℝ)) (x - (round x : ℝ))]
    have hhalf := abs_sub_round x
    linarith

lemma maj_distToInt_add_int (x : ℝ) (k : ℤ) :
    distToInt (x + (k : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (k : ℝ))
        ≤ |(x + (k : ℝ)) - ((round x + k : ℤ) : ℝ)| := maj_distToInt_le_abs_sub_int _ _
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToInt x := rfl
  · calc distToInt x
        ≤ |x - ((round (x + (k : ℝ)) - k : ℤ) : ℝ)| := maj_distToInt_le_abs_sub_int _ _
      _ = |(x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToInt (x + (k : ℝ)) := rfl

lemma maj_distToInt_add_one (x : ℝ) : distToInt (x + 1) = distToInt x := by
  simpa using maj_distToInt_add_int x 1

lemma maj_distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x)
        ≤ |-x - ((-round x : ℤ) : ℝ)| := maj_distToInt_le_abs_sub_int _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distToInt x := by rw [abs_neg]; rfl
  · calc distToInt x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := maj_distToInt_le_abs_sub_int _ _
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distToInt (-x) := by rw [abs_neg]; rfl

lemma maj_distToInt_sub_le (x y : ℝ) :
    distToInt (x - y) ≤ distToInt x + distToInt y := by
  calc distToInt (x - y)
      ≤ |(x - y) - ((round x - round y : ℤ) : ℝ)| := maj_distToInt_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_sub _ _
    _ = distToInt x + distToInt y := rfl

lemma maj_distToInt_eq_abs {x : ℝ} (hx : |x| < 1 / 2) :
    distToInt x = |x| := by
  have hle : distToInt x ≤ |x| := by
    simpa using maj_distToInt_le_abs_sub_int x 0
  have hge : |x| ≤ distToInt x := by
    by_cases h0 : round x = 0
    · unfold distToInt; simp [h0]
    · exfalso
      have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
        have hz : (1 : ℤ) ≤ |round x| := by
          rcases lt_or_gt_of_ne h0 with hlt | hgt
          · rw [abs_of_neg hlt]; omega
          · rw [abs_of_pos hgt]; omega
        exact_mod_cast hz
      have htri : |(round x : ℝ)| ≤ |x| + |x - (round x : ℝ)| := by
        have heq : (round x : ℝ) = x - (x - (round x : ℝ)) := by ring
        conv_lhs => rw [heq]
        exact abs_sub _ _
      linarith [abs_sub_round x]
  exact le_antisymm hle hge

lemma maj_continuous_distToInt : Continuous distToInt := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : distToInt y - distToInt x ≤ |y - x| := by
    have := maj_distToInt_le_abs_sub_int y (round x)
    have htri : |y - (round x : ℝ)| ≤ |y - x| + |x - (round x : ℝ)| := by
      have heq : y - (round x : ℝ) = (y - x) + (x - (round x : ℝ)) := by ring
      rw [heq]; exact abs_add_le _ _
    unfold distToInt at *; linarith
  have h2 : distToInt x - distToInt y ≤ |y - x| := by
    have := maj_distToInt_le_abs_sub_int x (round y)
    have htri : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := by
      have heq : x - (round y : ℝ) = (x - y) + (y - (round y : ℝ)) := by ring
      rw [heq]; exact abs_add_le _ _
    rw [abs_sub_comm x y] at htri
    unfold distToInt at *; linarith
  exact (abs_lt.mpr ⟨by linarith, by linarith⟩)

lemma maj_measurableSet_majorArc (q a0 a1 a2 a3 : ℕ) (δ : ℝ) :
    MeasurableSet (majorArc q a0 a1 a2 a3 δ) := by
  have hclosed : IsClosed (majorArc q a0 a1 a2 a3 δ) := by
    unfold majorArc
    have h0 : IsClosed {t : ℝ × ℝ × ℝ × ℝ | distToInt (t.1 - (a0 : ℝ) / q) ≤ δ} :=
      isClosed_le (maj_continuous_distToInt.comp (continuous_fst.sub continuous_const)) continuous_const
    have h1 : IsClosed {t : ℝ × ℝ × ℝ × ℝ | distToInt (t.2.1 - (a1 : ℝ) / q) ≤ δ} :=
      isClosed_le (maj_continuous_distToInt.comp ((continuous_fst.comp continuous_snd).sub continuous_const))
        continuous_const
    have h2 : IsClosed {t : ℝ × ℝ × ℝ × ℝ | distToInt (t.2.2.1 - (a2 : ℝ) / q) ≤ δ} :=
      isClosed_le (maj_continuous_distToInt.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const)) continuous_const
    have h3 : IsClosed {t : ℝ × ℝ × ℝ × ℝ | distToInt (t.2.2.2 - (a3 : ℝ) / q) ≤ δ} :=
      isClosed_le (maj_continuous_distToInt.comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const)) continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  exact hclosed.measurableSet

/-! ### Section 2: Disjointness of Major Arcs and 4D Periodic-Arc Integration -/

lemma maj_majorArc_disjoint {Q : ℕ} {δ : ℝ} (_hQ : 1 ≤ Q) (hsep : 2 * δ < 1 / (Q : ℝ) ^ 2)
    {q1 q2 : ℕ} (hq1 : q1 ∈ Finset.Icc 1 Q) (hq2 : q2 ∈ Finset.Icc 1 Q)
    {a1 a2 : ℕ × ℕ × ℕ × ℕ} (ha1 : a1 ∈ majorCenters q1) (ha2 : a2 ∈ majorCenters q2)
    (hne : (q1, a1) ≠ (q2, a2)) :
    Disjoint (majorArc q1 a1.1 a1.2.1 a1.2.2.1 a1.2.2.2 δ)
             (majorArc q2 a2.1 a2.2.1 a2.2.2.1 a2.2.2.2 δ) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rw [Finset.mem_Icc] at hq1 hq2
  rw [sing_mem_majorCenters] at ha1 ha2
  have hcoord : ∀ (x1 x2 : ℕ) (u : ℝ),
      x1 < q1 → x2 < q2 →
      distToInt (u - (x1 : ℝ) / q1) ≤ δ → distToInt (u - (x2 : ℝ) / q2) ≤ δ →
      x1 * q2 = x2 * q1 := by
    intro x1 x2 u hx1 hx2 hu1 hu2
    have hdiff : distToInt ((x1 : ℝ) / q1 - (x2 : ℝ) / q2) ≤ 2 * δ := by
      have heq : (x1 : ℝ) / q1 - (x2 : ℝ) / q2 = (u - (x2 : ℝ) / q2) - (u - (x1 : ℝ) / q1) := by ring
      rw [heq]
      linarith [maj_distToInt_sub_le (u - (x2 : ℝ) / q2) (u - (x1 : ℝ) / q1)]
    have hq12_pos : (0 : ℝ) < (q1 : ℝ) * (q2 : ℝ) := by
      have : (1 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hq1.1
      have : (1 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hq2.1
      positivity
    have hq12_le : (q1 : ℝ) * (q2 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (q1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq1.2
      have h2 : (q2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq2.2
      nlinarith
    have hlt_inv : 2 * δ < 1 / ((q1 : ℝ) * (q2 : ℝ)) :=
      lt_of_lt_of_le hsep (one_div_le_one_div_of_le hq12_pos hq12_le)
    have hlt : distToInt ((x1 : ℝ) / q1 - (x2 : ℝ) / q2) < 1 / ((q1 : ℝ) * (q2 : ℝ)) :=
      lt_of_le_of_lt hdiff hlt_inv
    set k := round ((x1 : ℝ) / q1 - (x2 : ℝ) / q2)
    have hnum_lt : |((x1 : ℤ) * (q2 : ℤ) - (x2 : ℤ) * (q1 : ℤ) - k * ((q1 : ℤ) * (q2 : ℤ)) : ℝ)| < 1 := by
      have hq1_ne : (q1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : q1 ≠ 0)
      have hq2_ne : (q2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : q2 ≠ 0)
      have hfac : ((x1 : ℝ) / q1 - (x2 : ℝ) / q2 - (k : ℝ)) * ((q1 : ℝ) * (q2 : ℝ)) =
          ((x1 : ℤ) * (q2 : ℤ) - (x2 : ℤ) * (q1 : ℤ) - k * ((q1 : ℤ) * (q2 : ℤ)) : ℝ) := by
        push_cast; field_simp [hq1_ne, hq2_ne]
      rw [← hfac, abs_mul, abs_of_pos hq12_pos]
      have hlt' : |(x1 : ℝ) / q1 - (x2 : ℝ) / q2 - (k : ℝ)| < 1 / ((q1 : ℝ) * (q2 : ℝ)) := hlt
      calc |(x1 : ℝ) / q1 - (x2 : ℝ) / q2 - (k : ℝ)| * ((q1 : ℝ) * (q2 : ℝ))
          < (1 / ((q1 : ℝ) * (q2 : ℝ))) * ((q1 : ℝ) * (q2 : ℝ)) :=
            mul_lt_mul_of_pos_right hlt' hq12_pos
        _ = 1 := one_div_mul_cancel hq12_pos.ne'
    have hnum_zero : (x1 : ℤ) * (q2 : ℤ) - (x2 : ℤ) * (q1 : ℤ) - k * ((q1 : ℤ) * (q2 : ℤ)) = 0 := by
      have hz : |((x1 : ℤ) * (q2 : ℤ) - (x2 : ℤ) * (q1 : ℤ) - k * ((q1 : ℤ) * (q2 : ℤ)))| < 1 := by
        exact_mod_cast hnum_lt
      rw [abs_lt] at hz
      omega
    have hk0 : k = 0 := by
      have h1 : -((q1 : ℤ) * (q2 : ℤ)) < (x1 : ℤ) * (q2 : ℤ) - (x2 : ℤ) * (q1 : ℤ) := by nlinarith
      have h2 : (x1 : ℤ) * (q2 : ℤ) - (x2 : ℤ) * (q1 : ℤ) < (q1 : ℤ) * (q2 : ℤ) := by nlinarith
      nlinarith
    rw [hk0, zero_mul, sub_zero] at hnum_zero
    exact_mod_cast (sub_eq_zero.mp hnum_zero)
  have he0 := hcoord a1.1 a2.1 t.1 ha1.1 ha2.1 ht1.1 ht2.1
  have he1 := hcoord a1.2.1 a2.2.1 t.2.1 ha1.2.1 ha2.2.1 ht1.2.1 ht2.2.1
  have he2 := hcoord a1.2.2.1 a2.2.2.1 t.2.2.1 ha1.2.2.1 ha2.2.2.1 ht1.2.2.1 ht2.2.2.1
  have he3 := hcoord a1.2.2.2 a2.2.2.2 t.2.2.2 ha1.2.2.2.1 ha2.2.2.2.1 ht1.2.2.2 ht2.2.2.2
  have hq1_dvd_q2 : q1 ∣ q2 := by
    have hd0 : q1 ∣ a1.1 * q2 := ⟨a2.1, by linarith⟩
    have hd1 : q1 ∣ a1.2.1 * q2 := ⟨a2.2.1, by linarith⟩
    have hd2 : q1 ∣ a1.2.2.1 * q2 := ⟨a2.2.2.1, by linarith⟩
    have hd3 : q1 ∣ a1.2.2.2 * q2 := ⟨a2.2.2.2, by linarith⟩
    have hd4 : q1 ∣ q1 * q2 := dvd_mul_right q1 q2
    have hdg := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hd0 hd1) hd2) hd3) hd4
    rw [Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right,
      ha1.2.2.2.2, one_mul] at hdg
    exact hdg
  have hq2_dvd_q1 : q2 ∣ q1 := by
    have hd0 : q2 ∣ a2.1 * q1 := ⟨a1.1, by linarith⟩
    have hd1 : q2 ∣ a2.2.1 * q1 := ⟨a1.2.1, by linarith⟩
    have hd2 : q2 ∣ a2.2.2.1 * q1 := ⟨a1.2.2.1, by linarith⟩
    have hd3 : q2 ∣ a2.2.2.2 * q1 := ⟨a1.2.2.2, by linarith⟩
    have hd4 : q2 ∣ q2 * q1 := dvd_mul_right q2 q1
    have hdg := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hd0 hd1) hd2) hd3) hd4
    rw [Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right,
      ha2.2.2.2.2, one_mul] at hdg
    exact hdg
  have hq_eq : q1 = q2 := Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1
  subst hq_eq
  have ha0 : a1.1 = a2.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q1) he0
  have ha1' : a1.2.1 = a2.2.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q1) he1
  have ha2' : a1.2.2.1 = a2.2.2.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q1) he2
  have ha3' : a1.2.2.2 = a2.2.2.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q1) he3
  apply hne
  rcases a1 with ⟨x0, x1, x2, x3⟩; rcases a2 with ⟨y0, y1, y2, y3⟩
  simp only at ha0 ha1' ha2' ha3'
  subst ha0; subst ha1'; subst ha2'; subst ha3'
  rfl

lemma maj_intervalIntegrable_arc_1D (c δ : ℝ) {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t => if distToInt (t - c) ≤ δ then g t else 0) volume a b := by
  have hs : MeasurableSet {t : ℝ | distToInt (t - c) ≤ δ} :=
    (isClosed_le (maj_continuous_distToInt.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hfun : (fun t => if distToInt (t - c) ≤ δ then g t else 0) =
      Set.indicator {t : ℝ | distToInt (t - c) ≤ δ} g := by
    ext t; simp [Set.indicator]
  rw [hfun]
  have hint := hg.intervalIntegrable (μ := volume) a b
  exact ⟨hint.1.indicator hs, hint.2.indicator hs⟩

/-- 1D periodic-arc integral identity: handles wrap-around at `0` and `1` automatically. -/
lemma maj_integral_arc_1D (c : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    (∫ t in (0 : ℝ)..1, if distToInt (t - c) ≤ δ then g t else 0) =
      ∫ β in (-δ)..δ, g (c + β) := by
  let h : ℝ → ℂ := fun t => if distToInt (t - c) ≤ δ then g t else 0
  have hh_per : Function.Periodic h 1 := by
    intro t
    simp only [h]
    have hd : distToInt (t + 1 - c) = distToInt (t - c) := by
      have : t + 1 - c = (t - c) + 1 := by ring
      rw [this, maj_distToInt_add_one]
    rw [hd, hg_per t]
  have hshift := hh_per.intervalIntegral_add_eq (0 : ℝ) (c - 1 / 2)
  have h01 : (0 : ℝ) + 1 = 1 := by norm_num
  have hc1 : c - 1 / 2 + 1 = c + 1 / 2 := by ring
  rw [h01, hc1] at hshift
  change ∫ t in (0 : ℝ)..1, h t = _
  rw [hshift]
  have hcomp : (∫ t in (c - 1 / 2)..(c + 1 / 2), h t) =
      ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), h (c + β) := by
    have := intervalIntegral.integral_comp_add_left h c (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    have ha : c + -(1 / 2 : ℝ) = c - 1 / 2 := by ring
    rw [ha] at this
    exact this.symm
  rw [hcomp]
  have hh_int : ∀ a b : ℝ, IntervalIntegrable (fun β => h (c + β)) volume a b := by
    intro a b
    have hsub : (fun β => h (c + β)) = fun β => if distToInt (β - 0) ≤ δ then g (c + β) else 0 := by
      ext β; simp [h]
    rw [hsub]
    exact maj_intervalIntegrable_arc_1D 0 δ (hg_cont.comp (continuous_const.add continuous_id)) a b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hh_int (-(1 / 2 : ℝ)) (-δ)) (hh_int (-δ) δ)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hh_int (-(1 / 2 : ℝ)) δ) (hh_int δ (1 / 2 : ℝ))
  have hleft : ∫ β in (-(1 / 2 : ℝ))..(-δ), h (c + β) = 0 := by
    rw [← intervalIntegral.integral_zero (a := -(1 / 2 : ℝ)) (b := -δ) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ β ∂volume, β ≠ -δ := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with β hβne hβmem
    rw [Set.uIoc_of_le (by linarith)] at hβmem
    have hlt_neg : β < -δ := lt_of_le_of_ne hβmem.2 hβne
    have habs_lt : |β| < 1 / 2 := abs_lt.mpr ⟨hβmem.1, by linarith⟩
    have hd : distToInt β = |β| := maj_distToInt_eq_abs habs_lt
    have hgt : δ < |β| := by
      have : |β| = -β := abs_of_neg (by linarith)
      linarith
    simp only [h, add_sub_cancel_left, hd, ite_eq_right (not_le.mpr hgt)]
  have hright : ∫ β in δ..(1 / 2 : ℝ), h (c + β) = 0 := by
    rw [← intervalIntegral.integral_zero (a := δ) (b := 1 / 2) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ β ∂volume, β ≠ (1 / 2 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with β hβne hβmem
    rw [Set.uIoc_of_le hδhalf.le] at hβmem
    have hlt_half : β < 1 / 2 := lt_of_le_of_ne hβmem.2 hβne
    have habs_lt : |β| < 1 / 2 := abs_lt.mpr ⟨by linarith [hβmem.1], hlt_half⟩
    have hd : distToInt β = |β| := maj_distToInt_eq_abs habs_lt
    have hgt : δ < |β| := by
      have : |β| = β := abs_of_pos (lt_trans hδ0 hβmem.1)
      linarith [hβmem.1]
    simp only [h, add_sub_cancel_left, hd, ite_eq_right (not_le.mpr hgt)]
  have hmid : ∫ β in (-δ)..δ, h (c + β) = ∫ β in (-δ)..δ, g (c + β) := by
    refine intervalIntegral.integral_congr fun β hβ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hβ
    have habs_le : |β| ≤ δ := abs_le.mpr hβ
    have hd : distToInt β = |β| := maj_distToInt_eq_abs (lt_of_le_of_lt habs_le hδhalf)
    simp only [h, add_sub_cancel_left, hd, ite_eq_left habs_le]
  rw [← hsplit2, ← hsplit1, hleft, hright, hmid, zero_add, add_zero]

/-- Continuity of a parametric interval integral `t ↦ ∫ β in a..b, F (t, β)` for jointly continuous `F`. -/
lemma maj_continuous_param_integral {X : Type*} [TopologicalSpace X] {a b : ℝ}
    {F : X → ℝ → ℂ} (hF : Continuous (fun p : X × ℝ => F p.1 p.2)) :
    Continuous (fun x => ∫ β in a..b, F x β) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b

lemma maj_continuous_snd_slice {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℂ}
    (hf : Continuous (fun q : X × ℝ => f q.1 q.2)) (x : X) :
    Continuous (fun t => f x t) :=
  hf.comp (Continuous.prodMk continuous_const continuous_id)

lemma maj_continuous_param_shift {X : Type*} [TopologicalSpace X] {a b c : ℝ}
    {G : X → ℝ → ℂ} (hG : Continuous (fun p : X × ℝ => G p.1 p.2)) :
    Continuous (fun x => ∫ β in a..b, G x (c + β)) :=
  maj_continuous_param_integral (F := fun x β => G x (c + β))
    (hG.comp (Continuous.prodMk continuous_fst (continuous_const.add continuous_snd)))

/-- Reduction of the 4D `[0, 1]^4` integral over `majorUnion Q δ` to a sum over `(q, a)`
of integrals over `[-δ, δ]^4`. -/
lemma maj_integral_majorUnion_eq_sum {Q : ℕ} {δ : ℝ}
    (hQ : 1 ≤ Q) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) (hsep : 2 * δ < 1 / (Q : ℝ) ^ 2)
    {F : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hF_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hF_per0 : ∀ t0 t1 t2 t3, F (t0 + 1) t1 t2 t3 = F t0 t1 t2 t3)
    (hF_per1 : ∀ t0 t1 t2 t3, F t0 (t1 + 1) t2 t3 = F t0 t1 t2 t3)
    (hF_per2 : ∀ t0 t1 t2 t3, F t0 t1 (t2 + 1) t3 = F t0 t1 t2 t3)
    (hF_per3 : ∀ t0 t1 t2 t3, F t0 t1 t2 (t3 + 1) = F t0 t1 t2 t3) :
    (∫ t0 in (0 : ℝ)..1, ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, ∫ t3 in (0 : ℝ)..1,
      if (t0, t1, t2, t3) ∈ majorUnion Q δ then F t0 t1 t2 t3 else 0) =
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ majorCenters q,
      ∫ β0 in (-δ)..δ, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, ∫ β3 in (-δ)..δ,
        F ((a.1 : ℝ) / q + β0) ((a.2.1 : ℝ) / q + β1)
          ((a.2.2.1 : ℝ) / q + β2) ((a.2.2.2 : ℝ) / q + β3) := by
  classical
  let idx := (Finset.Icc 1 Q).sigma (fun q => majorCenters q)
  have hpointwise : ∀ t0 t1 t2 t3 : ℝ,
      (if (t0, t1, t2, t3) ∈ majorUnion Q δ then F t0 t1 t2 t3 else 0) =
      ∑ p ∈ idx,
        if (t0, t1, t2, t3) ∈ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ
        then F t0 t1 t2 t3 else 0 := by
    intro t0 t1 t2 t3
    by_cases hmem : (t0, t1, t2, t3) ∈ majorUnion Q δ
    · rw [ite_eq_left hmem]
      unfold majorUnion at hmem
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨q, hq, a, ha, ht⟩
      have hp_mem : (⟨q, a⟩ : Sigma (fun _ : ℕ => ℕ × ℕ × ℕ × ℕ)) ∈ idx := by
        simp [idx, hq, ha]
      symm
      rw [Finset.sum_eq_single (⟨q, a⟩ : Sigma (fun _ : ℕ => ℕ × ℕ × ℕ × ℕ))]
      · simp [ht]
      · intro p hp hpne
        have hpq : p.1 ∈ Finset.Icc 1 Q := (Finset.mem_sigma.mp hp).1
        have hpa : p.2 ∈ majorCenters p.1 := (Finset.mem_sigma.mp hp).2
        have hpair_ne : (p.1, p.2) ≠ (q, a) := by
          intro heq
          apply hpne
          rcases p with ⟨q', a'⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩; rfl
        have hdisj := maj_majorArc_disjoint hQ hsep hpq hq hpa ha hpair_ne
        have hnot : (t0, t1, t2, t3) ∉ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ :=
          fun h => Set.disjoint_left.mp hdisj h ht
        simp [hnot]
      · intro hnot; exact absurd hp_mem hnot
    · rw [ite_eq_right hmem]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : (t0, t1, t2, t3) ∉ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ := by
        intro ht
        apply hmem
        unfold majorUnion
        simp only [Set.mem_iUnion]
        exact ⟨p.1, (Finset.mem_sigma.mp hp).1, p.2, (Finset.mem_sigma.mp hp).2, ht⟩
      simp [hnot]
  simp_rw [hpointwise]
  -- Define successive partially-integrated continuous functions for each p ∈ idx
  let F3 : Sigma (fun _ : ℕ => ℕ × ℕ × ℕ × ℕ) → ℝ → ℝ → ℝ → ℂ := fun p t0 t1 t2 =>
    ∫ β3 in (-δ)..δ, F t0 t1 t2 ((p.2.2.2.2 : ℝ) / p.1 + β3)
  let F2 : Sigma (fun _ : ℕ => ℕ × ℕ × ℕ × ℕ) → ℝ → ℝ → ℂ := fun p t0 t1 =>
    ∫ β2 in (-δ)..δ, F3 p t0 t1 ((p.2.2.2.1 : ℝ) / p.1 + β2)
  let F1 : Sigma (fun _ : ℕ => ℕ × ℕ × ℕ × ℕ) → ℝ → ℂ := fun p t0 =>
    ∫ β1 in (-δ)..δ, F2 p t0 ((p.2.2.1 : ℝ) / p.1 + β1)
  have hF3_cont : ∀ p, Continuous (fun q : (ℝ × ℝ × ℝ) => F3 p q.1 q.2.1 q.2.2) := fun p =>
    maj_continuous_param_shift (G := fun (q : ℝ × ℝ × ℝ) u => F q.1 q.2.1 q.2.2 u)
      (hF_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk ((continuous_fst.comp continuous_snd).comp continuous_fst)
          (Continuous.prodMk ((continuous_snd.comp continuous_snd).comp continuous_fst)
            continuous_snd))))
  have hF2_cont : ∀ p, Continuous (fun q : ℝ × ℝ => F2 p q.1 q.2) := fun p =>
    maj_continuous_param_shift (G := fun (q : ℝ × ℝ) u => F3 p q.1 q.2 u)
      ((hF3_cont p).comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)))
  have hF1_cont : ∀ p, Continuous (F1 p) := fun p =>
    maj_continuous_param_shift (G := F2 p) (hF2_cont p)
  -- Step 3: integrate out t3
  have hstep3 : ∀ t0 t1 t2 : ℝ,
      (∫ t3 in (0 : ℝ)..1, ∑ p ∈ idx,
        if (t0, t1, t2, t3) ∈ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ
        then F t0 t1 t2 t3 else 0) =
      ∑ p ∈ idx,
        if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
           distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
           distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ
        then F3 p t0 t1 t2 else 0 := by
    intro t0 t1 t2
    rw [integral_finset_sum_01]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hc : distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
          distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
          distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ
      · rw [ite_eq_left hc]
        have heq : (fun t3 => if (t0, t1, t2, t3) ∈ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ
            then F t0 t1 t2 t3 else 0) =
            fun t3 => if distToInt (t3 - (p.2.2.2.2 : ℝ) / p.1) ≤ δ then F t0 t1 t2 t3 else 0 := by
          ext t3; simp [majorArc, hc.1, hc.2.1, hc.2.2]
        rw [heq]
        exact maj_integral_arc_1D _ hδ0 hδhalf
          (hF_cont.comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id))))
          (fun t3 => hF_per3 t0 t1 t2 t3)
      · rw [ite_eq_right hc]
        have heq : (fun t3 => if (t0, t1, t2, t3) ∈ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ
            then F t0 t1 t2 t3 else 0) = fun _ => 0 := by
          ext t3; rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1⟩
        rw [heq]; simp
    · intro p _
      by_cases hc : distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
          distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
          distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ
      · have heq : (fun t3 => if (t0, t1, t2, t3) ∈ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ
            then F t0 t1 t2 t3 else 0) =
            fun t3 => if distToInt (t3 - (p.2.2.2.2 : ℝ) / p.1) ≤ δ then F t0 t1 t2 t3 else 0 := by
          ext t3; simp [majorArc, hc.1, hc.2.1, hc.2.2]
        rw [heq]
        exact maj_intervalIntegrable_arc_1D _ δ
          (hF_cont.comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id)))) 0 1
      · have heq : (fun t3 => if (t0, t1, t2, t3) ∈ majorArc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 δ
            then F t0 t1 t2 t3 else 0) = fun _ => 0 := by
          ext t3; rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1, h.2.2.1⟩
        rw [heq]; exact intervalIntegrable_const
  simp_rw [hstep3]
  -- Step 2: integrate out t2
  have hstep2 : ∀ t0 t1 : ℝ,
      (∫ t2 in (0 : ℝ)..1, ∑ p ∈ idx,
        if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
           distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
           distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ
        then F3 p t0 t1 t2 else 0) =
      ∑ p ∈ idx,
        if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
           distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ
        then F2 p t0 t1 else 0 := by
    intro t0 t1
    rw [integral_finset_sum_01]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hc : distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
          distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ
      · rw [ite_eq_left hc]
        have heq : (fun t2 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ then F3 p t0 t1 t2 else 0) =
            fun t2 => if distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ then F3 p t0 t1 t2 else 0 := by
          ext t2; simp [hc.1, hc.2]
        rw [heq]
        exact maj_integral_arc_1D _ hδ0 hδhalf
          ((hF3_cont p).comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id)))
          (fun t2 => by simp only [F3]; congr 1; ext β3; exact hF_per2 t0 t1 t2 _)
      · rw [ite_eq_right hc]
        have heq : (fun t2 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ then F3 p t0 t1 t2 else 0) = fun _ => 0 := by
          ext t2; rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1⟩
        rw [heq]; simp
    · intro p _
      by_cases hc : distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
          distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ
      · have heq : (fun t2 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ then F3 p t0 t1 t2 else 0) =
            fun t2 => if distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ then F3 p t0 t1 t2 else 0 := by
          ext t2; simp [hc.1, hc.2]
        rw [heq]
        exact maj_intervalIntegrable_arc_1D _ δ
          ((hF3_cont p).comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id))) 0 1
      · have heq : (fun t2 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t2 - (p.2.2.2.1 : ℝ) / p.1) ≤ δ then F3 p t0 t1 t2 else 0) = fun _ => 0 := by
          ext t2; rw [ite_eq_right]; intro h; exact hc ⟨h.1, h.2.1⟩
        rw [heq]; exact intervalIntegrable_const
  simp_rw [hstep2]
  -- Step 1: integrate out t1
  have hstep1 : ∀ t0 : ℝ,
      (∫ t1 in (0 : ℝ)..1, ∑ p ∈ idx,
        if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
           distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ
        then F2 p t0 t1 else 0) =
      ∑ p ∈ idx,
        if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ then F1 p t0 else 0 := by
    intro t0
    rw [integral_finset_sum_01]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hc : distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ
      · rw [ite_eq_left hc]
        have heq : (fun t1 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ then F2 p t0 t1 else 0) =
            fun t1 => if distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ then F2 p t0 t1 else 0 := by
          ext t1; simp [hc]
        rw [heq]
        exact maj_integral_arc_1D _ hδ0 hδhalf
          (maj_continuous_snd_slice (f := F2 p) (hF2_cont p) t0)
          (fun t1 => by simp only [F2, F3]; congr 1; ext β2; congr 1; ext β3; exact hF_per1 t0 t1 _ _)
      · rw [ite_eq_right hc]
        have heq : (fun t1 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ then F2 p t0 t1 else 0) = fun _ => 0 := by
          ext t1; rw [ite_eq_right]; intro h; exact hc h.1
        rw [heq]; simp
    · intro p _
      by_cases hc : distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ
      · have heq : (fun t1 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ then F2 p t0 t1 else 0) =
            fun t1 => if distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ then F2 p t0 t1 else 0 := by
          ext t1; simp [hc]
        rw [heq]
        exact maj_intervalIntegrable_arc_1D _ δ
          (maj_continuous_snd_slice (f := F2 p) (hF2_cont p) t0) 0 1
      · have heq : (fun t1 => if distToInt (t0 - (p.2.1 : ℝ) / p.1) ≤ δ ∧
            distToInt (t1 - (p.2.2.1 : ℝ) / p.1) ≤ δ then F2 p t0 t1 else 0) = fun _ => 0 := by
          ext t1; rw [ite_eq_right]; intro h; exact hc h.1
        rw [heq]; exact intervalIntegrable_const
  simp_rw [hstep1]
  -- Step 0: integrate out t0
  rw [integral_finset_sum_01]
  · rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    exact maj_integral_arc_1D _ hδ0 hδhalf (hF1_cont ⟨q, a⟩)
      (fun t0 => by
        simp only [F1, F2, F3]
        congr 1; ext β1; congr 1; ext β2; congr 1; ext β3; exact hF_per0 t0 _ _ _)
  · intro p _
    exact maj_intervalIntegrable_arc_1D _ δ (hF1_cont p) 0 1

/-! ### Section 3: Phase Bounds, Box Partition, and Major-Arc Pointwise Approximation -/

lemma maj_norm_e1_sub_one_le (t : ℝ) : ‖e1 t - 1‖ ≤ 2 * Real.pi * |t| := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt e1 (((2 * Real.pi : ℝ) : ℂ) * Complex.I * e1 u) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) u := by
      have hid := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (((2 * Real.pi : ℝ) : ℂ) * Complex.I)
      convert hid using 1
      · ext v; simp only [Complex.ofRealCLM_apply]; push_cast; ring
      · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    have h2 := h1.cexp
    have hfun : (fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) = e1 := by
      ext x; unfold e1; congr 1
    have hfunu : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) = e1 u := congrFun hfun u
    rw [hfun, hfunu] at h2
    convert h2 using 1
    ring
  have hcont : Continuous (fun u : ℝ => ((2 * Real.pi : ℝ) : ℂ) * Complex.I * e1 u) := by
    unfold e1; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume) 0 t)
  rw [e1_zero] at hftc
  rw [← hftc]
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := 2 * Real.pi) (f := fun u : ℝ => ((2 * Real.pi : ℝ) : ℂ) * Complex.I * e1 u)
    (fun u _ => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_I, mul_one, norm_e1, mul_one])
  simpa using hnorm_le

lemma maj_norm_e4_sub_le (β0 β1 β2 β3 : ℝ) (x y : Cyc5) :
    ‖e4 β0 β1 β2 β3 x - e4 β0 β1 β2 β3 y‖ ≤
      2 * Real.pi * (|β0| * |((x.c0 - y.c0 : ℤ) : ℝ)| + |β1| * |((x.c1 - y.c1 : ℤ) : ℝ)| +
        |β2| * |((x.c2 - y.c2 : ℤ) : ℝ)| + |β3| * |((x.c3 - y.c3 : ℤ) : ℝ)|) := by
  have hfac : e4 β0 β1 β2 β3 x - e4 β0 β1 β2 β3 y =
      e4 β0 β1 β2 β3 y * (e4 β0 β1 β2 β3 (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e4_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_e4, one_mul]
  unfold e4
  refine (maj_norm_e1_sub_one_le _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Cyc5.sub_c0, Cyc5.sub_c1, Cyc5.sub_c2, Cyc5.sub_c3]
  calc |β0 * ↑(x.c0 - y.c0) + β1 * ↑(x.c1 - y.c1) + β2 * ↑(x.c2 - y.c2) + β3 * ↑(x.c3 - y.c3)|
      ≤ |β0 * ↑(x.c0 - y.c0) + β1 * ↑(x.c1 - y.c1) + β2 * ↑(x.c2 - y.c2)| + |β3 * ↑(x.c3 - y.c3)| :=
        abs_add_le _ _
    _ ≤ |β0 * ↑(x.c0 - y.c0) + β1 * ↑(x.c1 - y.c1)| + |β2 * ↑(x.c2 - y.c2)| + |β3 * ↑(x.c3 - y.c3)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |β0 * ↑(x.c0 - y.c0)| + |β1 * ↑(x.c1 - y.c1)| + |β2 * ↑(x.c2 - y.c2)| + |β3 * ↑(x.c3 - y.c3)| := by
        gcongr; exact abs_add_le _ _
    _ = _ := by simp only [abs_mul]

/-- Bound on `∑_{x ∈ primeBox z, ¬ IsCoprime x q} cLambda x` via `cPrimaryBall (q^4)`
and `unit_shift_of_mem_primeBox`. -/
lemma maj_noncoprime_sum_le {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    {q : ℕ} (hq : 1 ≤ q) :
    ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x ≤
      2 * 10 ^ 6 * (q : ℝ) ^ 4 * (Real.log (cyc5Norm z : ℝ) + 2) ^ 2 := by
  let K : ℕ := ⌊Real.log (cyc5Norm z : ℝ)⌋₊ + 2
  let S_src := ((cPrimaryBall (q ^ 4) ×ˢ Finset.Icc 1 K) ×ˢ (Finset.univ : Finset (Fin 10))) ×ˢ
    Finset.Icc (-6 : ℤ) 6
  let f : ((Cyc5 × ℕ) × Fin 10) × ℤ → Cyc5 :=
    fun t => toPrimary (t.1.1.1 ^ t.1.1.2) * (negZeta ^ t.1.2.val * phiZpow t.2)
  have hsub : (primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ IsCoprime x (q : Cyc5)) ⊆ S_src.image f := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxbox, hlam, hncop⟩
    obtain ⟨pr, k, hpr, hk1, hass⟩ := (cLambda_pos_iff x).mp hlam
    let p0 : Cyc5 := toPrimary pr
    have hp0_prim : IsPrimary p0 := isPrimary_toPrimary hpr.ne_zero
    have hp0_prime : Prime p0 := (toPrimary_associated hpr.ne_zero).prime hpr
    have hass_pow : Associated (pr ^ k) (p0 ^ k) := by
      rcases toPrimary_associated hpr.ne_zero with ⟨u, hu⟩
      exact ⟨u ^ k, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
    have hass0 : Associated x (p0 ^ k) := hass.trans hass_pow
    -- Since ¬ IsCoprime x q and x ~ p0^k, we have p0 ∣ q, hence cyc5Norm p0 ≤ q^4
    have hp0_ncop : ¬ IsCoprime p0 (q : Cyc5) := by
      intro hcop
      apply hncop
      have hcop_pow : IsCoprime (p0 ^ k) (q : Cyc5) := hcop.pow_left
      rcases hass0.symm with ⟨u, hu⟩
      rcases hcop_pow with ⟨a, b, hab⟩
      refine ⟨a * (u⁻¹ : Cyc5ˣ), b, ?_⟩
      have h1 : a * ((u⁻¹ : Cyc5ˣ) : Cyc5) * x = a * p0 ^ k := by
        rw [← hu]; calc a * (u⁻¹ : Cyc5ˣ) * (p0 ^ k * (u : Cyc5ˣ))
            = a * p0 ^ k * ((u⁻¹ : Cyc5ˣ) * (u : Cyc5ˣ)) := by ring
          _ = a * p0 ^ k := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      linear_combination h1 + hab
    have hp0_dvd_q : p0 ∣ (q : Cyc5) := by
      have hmax : (Ideal.span {p0}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hp0_prime.irreducible
      by_contra hndvd
      have hnotmem : (q : Cyc5) ∉ Ideal.span {p0} := by
        rw [Ideal.mem_span_singleton]; exact hndvd
      have htop : Ideal.span {p0} ⊔ Ideal.span {(q : Cyc5)} = ⊤ := by
        by_contra hne_top
        have heq := hmax.eq_of_le hne_top le_sup_left
        exact hnotmem (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
      have h1mem : (1 : Cyc5) ∈ Ideal.span {p0} ⊔ Ideal.span {(q : Cyc5)} := by rw [htop]; trivial
      rw [Submodule.mem_sup] at h1mem
      rcases h1mem with ⟨a, ha, b, hb, hab⟩
      rw [Ideal.mem_span_singleton] at ha hb
      rcases ha with ⟨u, rfl⟩; rcases hb with ⟨v, rfl⟩
      exact hp0_ncop ⟨u, v, by linear_combination hab⟩
    have hp0_norm : cyc5Norm p0 ≤ q ^ 4 := by
      rcases hp0_dvd_q with ⟨c, hc⟩
      have hq0 : (q : Cyc5) ≠ 0 := by
        intro h0; have := congrArg Cyc5.c0 h0; simp at this; omega
      have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hq0 hc
      have hmul : cyc5Norm (q : Cyc5) = cyc5Norm p0 * cyc5Norm c := by
        rw [hc, cyc5Norm_mul]
      rw [cyc5Norm_natCast] at hmul
      have hcpos := cyc5Norm_pos hc0
      nlinarith
    have hNx : cyc5Norm x ≤ cyc5Norm z := (cyc5Norm_bounds_of_mem_primeBox hz hN hxbox).2
    have hpow_le : cyc5Norm p0 ^ k ≤ cyc5Norm z := by
      rw [← cyc5Norm_pow, ← cyc5Norm_of_associated hass0]; exact hNx
    have hk_le_K : k ≤ K := by
      have h5 := five_le_cyc5Norm_of_prime hp0_prime
      have h5k : 5 ^ k ≤ cyc5Norm z := le_trans (Nat.pow_le_pow_left h5 k) hpow_le
      have hlog5 : (1 : ℝ) < Real.log 5 := by
        have : Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
      have h5kR : (k : ℝ) * Real.log 5 ≤ Real.log (cyc5Norm z : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast h5k)
      have hk_le_log : (k : ℝ) ≤ Real.log (cyc5Norm z : ℝ) := by nlinarith
      have hfl : k ≤ ⌊Real.log (cyc5Norm z : ℝ)⌋₊ := Nat.le_floor hk_le_log
      omega
    obtain ⟨r, j, hjlo, hjhi, hxeq⟩ := unit_shift_of_mem_primeBox hz hN hxbox
    have htp : toPrimary x = toPrimary (p0 ^ k) := toPrimary_eq_of_associated hass0
    refine Finset.mem_image.mpr ⟨(((p0, k), r), j), ?_, ?_⟩
    · simp only [S_src, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true, mem_cPrimaryBall]
      exact ⟨⟨⟨hp0_prim, hp0_norm⟩, ⟨hk1, hk_le_K⟩⟩, ⟨hjlo, hjhi⟩⟩
    · simp only [f, ← htp, ← hxeq]
  have hsum_eq : ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : Cyc5)), cLambda x =
      ∑ x ∈ (primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ IsCoprime x (q : Cyc5)), cLambda x := by
    symm
    refine Finset.sum_subset (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩) fun x hx hnot => ?_
    simp only [Finset.mem_filter] at hx hnot
    have hle0 : cLambda x ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hnot ⟨hx.1, hgt, hx.2⟩
    exact le_antisymm hle0 (cLambda_nonneg x)
  rw [hsum_eq]
  have hlogN_nn : 0 ≤ Real.log (cyc5Norm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z))
  have hball_card : ((cPrimaryBall (q ^ 4)).card : ℝ) ≤ 10000 * (q : ℝ) ^ 4 := by
    have hc1 : (cPrimaryBall (q ^ 4)).card ≤ (cPrimaryBox (q ^ 4)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hc2 : (cPrimaryBox (q ^ 4)).card ≤ (2 * Nat.ceil (3 * ((q ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) + 1) ^ 4 := by
      unfold cPrimaryBox
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_product, Int.card_Icc]
      have h : ∀ n : ℕ, ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := fun n => by omega
      simp only [h]
      exact le_of_eq (by ring)
    have hq4_root : ((q ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (q : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
      norm_num
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hceil : (Nat.ceil (3 * ((q ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ 3 * (q : ℝ) + 1 := by
      rw [hq4_root]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hside : 2 * (Nat.ceil (3 * ((q ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1 ≤ 9 * (q : ℝ) := by
      linarith
    calc ((cPrimaryBall (q ^ 4)).card : ℝ)
        ≤ ((2 * Nat.ceil (3 * ((q ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) + 1) ^ 4 : ℕ) := by
          exact_mod_cast hc1.trans hc2
      _ = (2 * (Nat.ceil (3 * ((q ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) : ℝ) + 1) ^ 4 := by push_cast; rfl
      _ ≤ (9 * (q : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hside 4
      _ = 6561 * (q : ℝ) ^ 4 := by ring
      _ ≤ 10000 * (q : ℝ) ^ 4 := by nlinarith [pow_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) 4]
  have hS_card : (S_src.card : ℝ) ≤ 1300000 * (q : ℝ) ^ 4 * (Real.log (cyc5Norm z : ℝ) + 2) := by
    have hsc : S_src.card = (cPrimaryBall (q ^ 4)).card * (Finset.Icc 1 K).card * 10 * 13 := by
      simp only [S_src, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have h13 : (Finset.Icc (-6 : ℤ) 6).card = 13 := by decide
      rw [h13]
    have hK_card : ((Finset.Icc 1 K).card : ℝ) ≤ Real.log (cyc5Norm z : ℝ) + 2 := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel, K]
      push_cast
      linarith [Nat.floor_le hlogN_nn]
    rw [hsc]; push_cast
    have hmul := mul_le_mul hball_card hK_card (by positivity) (by positivity)
    linarith
  calc ∑ x ∈ (primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ IsCoprime x (q : Cyc5)), cLambda x
      ≤ ∑ _x ∈ (primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ IsCoprime x (q : Cyc5)),
          Real.log (cyc5Norm z : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxbox : x ∈ primeBox z := (Finset.mem_filter.mp hx).1
        have hNx := (cyc5Norm_bounds_of_mem_primeBox hz hN hxbox).2
        have hx0 := ne_zero_of_mem_primeBox hz hN hxbox
        exact (cLambda_le_log_cyc5Norm x).trans
          (Real.log_le_log (by exact_mod_cast cyc5Norm_pos hx0) (by exact_mod_cast hNx))
    _ = (((primeBox z).filter (fun x => 0 < cLambda x ∧ ¬ IsCoprime x (q : Cyc5))).card : ℝ) *
          Real.log (cyc5Norm z : ℝ) := by simp
    _ ≤ (S_src.card : ℝ) * Real.log (cyc5Norm z : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlogN_nn
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ (1300000 * (q : ℝ) ^ 4 * (Real.log (cyc5Norm z : ℝ) + 2)) * (Real.log (cyc5Norm z : ℝ) + 2) := by
        refine mul_le_mul hS_card (by linarith) hlogN_nn (by positivity)
    _ ≤ 2 * 10 ^ 6 * (q : ℝ) ^ 4 * (Real.log (cyc5Norm z : ℝ) + 2) ^ 2 := by
        have hnn : 0 ≤ (q : ℝ) ^ 4 * (Real.log (cyc5Norm z : ℝ) + 2) ^ 2 := by positivity
        nlinarith

/-- 1D interval partition of `Icc a (a + L - 1)` into `M` disjoint sub-intervals of diameter `≤ L / M + 1`. -/
lemma maj_partition_1D (a : ℤ) (L M : ℕ) (_hL : 1 ≤ L) (hM : 1 ≤ M) :
    let lo : ℕ → ℤ := fun j => a + ((j * L / M : ℕ) : ℤ)
    let hi : ℕ → ℤ := fun j => a + (((j + 1) * L / M : ℕ) : ℤ) - 1
    (Finset.range M).biUnion (fun j => Finset.Icc (lo j) (hi j)) = Finset.Icc a (a + (L : ℤ) - 1) ∧
    Pairwise (fun j1 j2 : ℕ => Disjoint (Finset.Icc (lo j1) (hi j1)) (Finset.Icc (lo j2) (hi j2))) ∧
    ∀ j < M, ∀ m ∈ Finset.Icc (lo j) (hi j), 0 ≤ m - lo j ∧ m - lo j ≤ ((L / M + 1 : ℕ) : ℤ) := by
  intro lo hi
  have hmono : ∀ j1 j2 : ℕ, j1 ≤ j2 → j1 * L / M ≤ j2 * L / M := fun j1 j2 h =>
    Nat.div_le_div_right (Nat.mul_le_mul_right L h)
  have hind : ∀ k : ℕ, (Finset.range k).biUnion (fun j => Finset.Icc (lo j) (hi j)) =
      Finset.Icc a (a + ((k * L / M : ℕ) : ℤ) - 1) := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.biUnion_empty, zero_mul, Nat.zero_div, Nat.cast_zero, add_zero]
      ext m; simp only [Finset.notMem_empty, Finset.mem_Icc, false_iff]; omega
    | succ r ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ih]
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc, lo, hi]
      have hle : r * L / M ≤ (r + 1) * L / M := hmono r (r + 1) (Nat.le_succ r)
      have h0 : (0 : ℤ) ≤ ((r * L / M : ℕ) : ℤ) := Int.natCast_nonneg _
      have hleZ : ((r * L / M : ℕ) : ℤ) ≤ (((r + 1) * L / M : ℕ) : ℤ) := by exact_mod_cast hle
      omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hind M, Nat.mul_div_cancel_left L (by omega : 0 < M)]
  · intro j1 j2 hne
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc, lo, hi] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j1 + 1) * L / M ≤ j2 * L / M := hmono (j1 + 1) j2 hlt
      have hleZ : (((j1 + 1) * L / M : ℕ) : ℤ) ≤ ((j2 * L / M : ℕ) : ℤ) := by exact_mod_cast hle
      omega
    · have hle : (j2 + 1) * L / M ≤ j1 * L / M := hmono (j2 + 1) j1 hgt
      have hleZ : (((j2 + 1) * L / M : ℕ) : ℤ) ≤ ((j1 * L / M : ℕ) : ℤ) := by exact_mod_cast hle
      omega
  · intro j _ m hm
    simp only [Finset.mem_Icc, lo, hi] at hm
    have hdiv_add : (j + 1) * L / M ≤ j * L / M + L / M + 1 := by
      have heq : (j + 1) * L = j * L + L := by ring
      rw [heq]
      have h1 := Nat.div_add_mod (j * L) M
      have h2 := Nat.div_add_mod L M
      have hm1 : (j * L) % M < M := Nat.mod_lt _ (by omega)
      have hm2 : L % M < M := Nat.mod_lt _ (by omega)
      have hlt : j * L + L < M * (j * L / M + L / M + 2) := by nlinarith
      have hle' : (j * L + L) / M < j * L / M + L / M + 2 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      omega
    have hdiv_addZ : (((j + 1) * L / M : ℕ) : ℤ) ≤ ((j * L / M : ℕ) : ℤ) + ((L / M + 1 : ℕ) : ℤ) := by
      exact_mod_cast hdiv_add
    dsimp only [lo]
    omega


end Cyc5Mitsui
