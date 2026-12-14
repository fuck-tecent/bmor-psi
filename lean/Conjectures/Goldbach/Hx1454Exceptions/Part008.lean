import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.Hx1454Exceptions.Part006
import Conjectures.Goldbach.Hx1454Exceptions.Part007
import Conjectures.Goldbach.KcDeviationGridMeanSquare.Lemma5Grid
import Mathlib

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.GridGeometry -/
section
namespace HXEX19.ArcChoice

open ExtendedModel AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

private theorem multiples {j k : ℕ} (hj : j < 4*X) (hk : k < 4*X)
    (hne : j ≠ k) (z : ℤ) :
    (1 : ℝ) ≤ |(j:ℝ) - (k:ℝ) - (z:ℝ) * (4*(X:ℝ))| := by
  have hn : (j:ℤ) - (k:ℤ) - z * (4*(X:ℤ)) ≠ 0 := by
    have h0 : 0 ≤ 4*(X:ℤ) := by positivity
    rcases lt_trichotomy z 0 with h | h | h
    · have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) h0
      omega
    · rw [h,zero_mul]
      omega
    · have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ z by omega) h0
      omega
  have ha := abs_pos.mpr hn
  have hp : (1:ℤ) ≤ |(j:ℤ) - (k:ℤ) - z * (4*(X:ℤ))| := ha
  exact_mod_cast hp

theorem Block.separated (h : Block ψ X δ t J V P)
    {j k : ℕ} (hj : j ∈ J) (hk : k ∈ J) (hne : j ≠ k) :
    1 / (4*(X:ℝ)) ≤ dist (t + sample X j) (t + sample X k) := by
  have hj' := mem_range.mp (h.1 hj)
  have hk' := mem_range.mp (h.1 hk)
  have hx : 0 < X := by omega
  have h4 : 0 < 4*(X:ℝ) := by positivity
  rw [dist_eq_norm, add_sub_add_left_eq_sub, sample, sample,
    ← AddCircle.coe_sub, AddCircle.norm_eq, inv_one, one_mul, mul_one]
  let z := round ((j:ℝ)/(4*X) - (k:ℝ)/(4*X))
  apply (div_le_iff₀ h4).mpr
  apply (multiples hj' hk' hne z).trans_eq
  rw [← abs_of_pos h4, ← abs_mul]
  congr 1
  dsimp only [z]
  simp only [abs_of_pos h4]
  field_simp

theorem Block.comparison (h : Block ψ X δ t J V P) {j : ℕ} (hj : j ∈ J)
    (i : ℕ × ℕ) (hi : i ∈ GoldbachDensityCircle.majorArcIndices (4*X)) :
    let x := t + sample X j
    V ≤ 2 * ‖discrepancy ψ X (fun _ => i) x‖ ∧
      ‖discrepancy ψ X (fun _ => i) x‖ < 3 * V := by
  let x := t + sample X j
  let M := localModel ψ X (fun _ => i) x
  let S := signal ψ X x
  obtain ⟨_,hd,⟨hv,hv'⟩,_⟩ := h.2.2.2 j hj
  have hm : 2*‖M‖ ≤ ‖S‖ := hd i hi
  change V ≤ ‖S‖ at hv
  change ‖S‖ < 2*V at hv'
  change V ≤ 2 * ‖S - M‖ ∧ ‖S - M‖ < 3*V
  constructor
  · linarith only [norm_sub_norm_le S M, hm, hv]
  · linarith only [norm_sub_le S M, hm, hv']

end HXEX19.ArcChoice
end

/- Goldbach19.ReducePhase -/
section
namespace HXEX19.Additive

open GoldbachDensity GoldbachDensityCircle ArithmeticFunction

private theorem principal_pullback {h q : ℕ} [NeZero h] [NeZero q] (hd : q ∣ h)
    (f : (ZMod q)ˣ → ℂ) :
    charCoefficient (fun u => f (ZMod.unitsMap hd u)) 1 = charCoefficient f 1 := by
  let π := ZMod.unitsMap hd
  have hleft (v : (ZMod q)ˣ) : ∑ u, f (v * π u) = ∑ u, f (π u) := by
    obtain ⟨w, rfl⟩ := (show Function.Surjective π from ZMod.unitsMap_surjective hd) v
    simp_rw [← map_mul]
    exact (Group.mulLeft_bijective w).sum_comp (fun u => f (π u))
  have hright (u : (ZMod h)ˣ) : ∑ v, f (v * π u) = ∑ v, f v :=
    (Group.mulRight_bijective (π u)).sum_comp f
  have ht (n : ℕ) [NeZero n] : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  simp [charCoefficient]
  apply (div_eq_div_iff (ht h) (ht q)).mpr
  calc
    _ = ∑ v, ∑ u, f (v * π u) := by
      simp only [hleft, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        nsmul_eq_mul]
      exact mul_comm _ _
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [hright, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        nsmul_eq_mul]
      exact mul_comm _ _

private theorem phase_pullback {h b q a : ℕ} [NeZero h] [NeZero q] (hd : q ∣ h)
    (he : (b : ℝ) / h = (a : ℝ) / q) (u : (ZMod h)ˣ) :
    rationalAdditivePhase h b u = rationalAdditivePhase q a (ZMod.unitsMap hd u) := by
  have hcast : (b : ℂ) / h = (a : ℂ) / q := by
    simpa using congrArg Complex.ofReal he
  have hu := rationalAdditivePhase_nat h b (u : ZMod h).val
  rw [ZMod.natCast_zmod_val] at hu
  rw [hu, ZMod.unitsMap_val, ← ZMod.natCast_val, rationalAdditivePhase_nat]
  congr 1
  rw [mul_right_comm _ (b : ℂ), mul_right_comm _ (a : ℂ), mul_div_assoc,
    mul_div_assoc _ _ (q : ℂ), hcast]

theorem reduce_phase (h b : ℕ) [NeZero h] (hb : b < h) :
    ∃ q a : ℕ, 0 < q ∧ q ≤ h ∧ a < q ∧ a.Coprime q ∧
      (b:ℝ) / (h:ℝ) = (a:ℝ) / (q:ℝ) ∧
      charCoefficient (fun u : (ZMod h)ˣ => rationalAdditivePhase h b u) 1 =
        ((moebius q : ℤ) : ℂ) / (q.totient : ℂ) := by
  obtain ⟨g, a, q, hg, hcop, hb', hh'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_right b (NeZero.pos h))
  have haq : a < q := Nat.lt_of_mul_lt_mul_right (a := g) (by rwa [← hb', ← hh'])
  have hq : 0 < q := Nat.zero_lt_of_lt haq
  let : NeZero q := ⟨hq.ne'⟩
  have hd : q ∣ h := ⟨g, hh'⟩
  have he : (b : ℝ) / h = (a : ℝ) / q := by
    rw [hb', hh', Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]
  refine ⟨q, a, hq, Nat.le_of_dvd (NeZero.pos h) hd, haq, hcop, he, ?_⟩
  simp_rw [phase_pullback hd he]
  exact (principal_pullback hd (fun u => rationalAdditivePhase q a u)).trans
    (rationalAdditive_principal q a hcop)

end HXEX19.Additive
end

/- Goldbach19.Cumulative -/
section
namespace HXEX19.Additive

open MeasureTheory

private lemma reflect_integral {F : ℝ → ℝ} (hF : Continuous F) (r : ℝ) :
    (∫ x in -r..r, F x) = ∫ x in 0..r, F (-x) + F x := by
  have hn : Continuous (fun x => F (-x)) := hF.comp continuous_neg
  rw [intervalIntegral.integral_add (hn.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg F, neg_zero]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm

private lemma weighted_primitive {Y A T : ℝ} {f : ℝ → ℝ}
    (hY : 0 ≤ Y) (hT : 0 < T) (hf : Continuous f)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ T → (∫ x in 0..r, f x) ≤ A * Y * r) :
    (∫ x in 0..T, f x / (1 + Y * x)) ≤ A * Real.log (1 + Y * T) := by
  let D (x : ℝ) := 1 + Y * x
  let H (x : ℝ) := (∫ u in 0..x, f u) - A * Y * x
  have hD (x : ℝ) (hx : 0 ≤ x) : 0 < D x := by unfold D; positivity
  have hH (x : ℝ) (hx : 0 < x) (hxT : x ≤ T) : H x ≤ 0 :=
    sub_nonpos.mpr (hbound x hx hxT)
  
  
  let G (x : ℝ) := A * Real.log (D x) + H x / D x
  let G' (x : ℝ) := f x / D x - H x * Y / D x ^ 2
  have hG (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G (G' x) x := by
    have hd : HasDerivAt D Y x := by
      simpa only [D, mul_one] using ((hasDerivAt_id' x).const_mul Y).const_add 1
    have hlin : HasDerivAt (fun t => A * Y * t) (A * Y) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (A * Y)
    have hh : HasDerivAt H (f x - A * Y) x :=
      (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
        (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).fun_sub hlin
    have hne := (hD x hx).ne'
    have hder := ((hd.log hne).const_mul A).fun_add (hh.fun_div hd hne)
    have heq : G' x = A * (Y / D x) + ((f x - A * Y) * D x - H x * Y) / D x ^ 2 := by
      unfold G'
      field_simp
      ring
    rw [heq]
    exact hder
  have hcont : ContinuousOn G (Set.Icc 0 T) :=
    fun x hx => (hG x hx.1).continuousAt.continuousWithinAt
  have hweight : ContinuousOn (fun x => f x / D x) (Set.Icc 0 T) :=
    hf.continuousOn.div (by unfold D; fun_prop) (fun x hx => (hD x hx.1).ne')
  calc
    (∫ x in 0..T, f x / (1 + Y * x)) ≤ G T - G 0 := by
      refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := G') hT.le
        hcont (fun x hx => (hG x hx.1.le).hasDerivWithinAt) hweight.integrableOn_Icc ?_
      intro x hx
      exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hH x hx.1 hx.2.le) hY) (sq_nonneg _)))
    _ ≤ A * Real.log (1 + Y * T) := by
      have hzero : G 0 = 0 := by simp [G, H, D]
      rw [hzero, sub_zero]
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (hH T hT le_rfl) (hD T hT.le).le)

theorem cumulative :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y A : ℝ) (F : ℝ → ℝ), 4 ≤ Y → 0 ≤ A →
      Continuous F → (∀ u, 0 ≤ F u) →
      (∀ r : ℝ, 0 < r → r ≤ 1/2 → (∫ u in -r..r, F u) ≤ A * Y * r) →
      (∫ u : ℝ in -(1/2)..(1/2), F u / (1+Y*|u|)) ≤ C * A * Real.log (3*Y) := by
  refine ⟨1, one_pos, ?_⟩
  intro Y A F hY hA hF _ hbound
  have hY0 : 0 ≤ Y := by linarith
  let f (x : ℝ) := F (-x) + F x
  have hf : Continuous f := (hF.comp continuous_neg).add hF
  have hw : Continuous (fun x => F x / (1 + Y * |x|)) :=
    hF.div (by fun_prop) (fun x => by positivity)
  have ht : (0 : ℝ) < 1/2 := by norm_num
  rw [reflect_integral hw, one_mul]
  calc
    _ = ∫ x in (0 : ℝ)..(1/2), f x / (1 + Y * x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.le
      intro x hx
      simp only [f, abs_neg, abs_of_pos hx.1, add_div]
    _ ≤ A * Real.log (1 + Y * (1/2)) := by
      apply weighted_primitive hY0 ht hf
      intro r hr hrT
      simpa only [reflect_integral hF, f] using hbound r hr hrT
    _ ≤ A * Real.log (3 * Y) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hA

end HXEX19.Additive
end

/- Goldbach19.KernelPacking -/
section
namespace HXEX19.Additive

open GoldbachDensityCircle ArcChoice Damped AddCircle Finset
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ι : Type*} {Y R : ℝ} {s : Finset ι} {x : ι → AddCircle (1:ℝ)}

noncomputable def offset (x : AddCircle (1:ℝ)) : ℝ := arcCoordinate (1,0) x

theorem offset_coe (x : AddCircle (1:ℝ)) : (offset x : AddCircle (1:ℝ)) = x := by
  simpa only [offset,arcCenter,Nat.cast_zero,zero_div,add_zero] using lift_arcCoordinate (1,0) x

theorem offset_norm (x : AddCircle (1:ℝ)) : |offset x| = ‖x‖ := by
  have hb : |offset x| ≤ |(1:ℝ)| / 2 := by
    rw [abs_one]
    exact coordinate_half _ _
  have h := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hb
  rw [offset_coe] at h
  exact h.symm

theorem geometric_decay (hY : 1 ≤ Y) (t : AddCircle (1:ℝ)) :
    ‖geom Y t‖ ≤ 4*Y / (1 + Y*‖t‖) := by
  have h := geom_decay hY (show |offset t| ≤ 1/2 from coordinate_half _ _)
  rwa [offset_coe,offset_norm] at h

theorem separated_sum (hY : 4 ≤ Y)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j))
    (z : AddCircle (1:ℝ)) :
    ∑ j ∈ s, 1 / (1 + Y*‖z - x j‖) ≤ 4 * Real.log (3*Y) := by
  have hy : 0 < Y := by linarith
  let a := fun j => offset (z - x j)
  let d := fun j => 1 + Y*‖z - x j‖
  have ha (j) : |a j| = ‖z - x j‖ := offset_norm _
  have hh (j) : ‖z - x j‖ ≤ 1/2 := by
    rw [← ha]
    exact coordinate_half _ _
  have hb (j : ι) : 1 ≤ d j ∧ d j + 1 ≤ 3*Y ∧ (0:ℝ) < 1 ∧ 1 ≤ d j := by
    unfold d
    have h := mul_nonneg hy.le (norm_nonneg (z - x j))
    have h' := mul_le_mul_of_nonneg_left (hh j) hy.le
    exact ⟨by linarith, by linarith,zero_lt_one, by linarith⟩
  have side (u : Finset ι) (hu : u ⊆ s)
      (hs : ∀ i ∈ u, ∀ j ∈ u, |a i - a j| = |‖z-x i‖ - ‖z-x j‖|) :
      ∑ j ∈ u, 1 / d j ≤ 2 * Real.log (3*Y) := by
    have hlog := interval_sum_first u d (fun _ => 1) zero_lt_one
      (show 1 ≤ 3*Y by linarith) (fun i _ => hb i)
    rw [Real.log_one, sub_zero] at hlog
    apply hlog
    intro i hi j hj hn hle
    have hsmall : |a i - a j| ≤ |(1:ℝ)|/2 := by
      rw [hs i hi j hj, abs_one, abs_le]
      constructor <;> linarith [hh i, hh j, norm_nonneg (z - x i), norm_nonneg (z - x j)]
    have he := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hsmall
    rw [AddCircle.coe_sub, hs i hi j hj] at he
    unfold a at he
    rw [offset_coe, offset_coe, sub_sub_sub_cancel_left] at he
    have hd := hsep i (hu hi) j (hu hj) hn
    rw [dist_comm,dist_eq_norm, he] at hd
    have hor : ‖z - x i‖ ≤ ‖z - x j‖ := by
      unfold d at hle
      exact le_of_mul_le_mul_left (le_of_add_le_add_left hle) hy
    rw [abs_of_nonpos (sub_nonpos.mpr hor), div_le_iff₀ hy] at hd
    unfold d
    linarith
  let p (i : ι) := 0 ≤ a i
  have h1 := side (s.filter p) (filter_subset _ _) (by
    intro i hi j hj
    rw [← ha, ← ha, abs_of_nonneg (show 0 ≤ a i from (mem_filter.mp hi).2),
      abs_of_nonneg (show 0 ≤ a j from (mem_filter.mp hj).2)])
  have h2 := side (s.filter fun i => ¬ p i) (filter_subset _ _) (by
    intro i hi j hj
    rw [← ha, ← ha, abs_of_neg (show a i < 0 from lt_of_not_ge (mem_filter.mp hi).2),
      abs_of_neg (show a j < 0 from lt_of_not_ge (mem_filter.mp hj).2),neg_sub_neg, abs_sub_comm])
  change (∑ j ∈ s, 1 / d j) ≤ _
  rw [← sum_filter_add_sum_filter_not s p]
  linarith only [h1,h2]

theorem geometric_sum (hY : 4 ≤ Y) (hr : 0 ≤ R)
    (hs : ∀ i ∈ s, ‖x i‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j))
    (z : AddCircle (1:ℝ)) :
    ∑ i ∈ s, ‖geom Y (z - x i)‖^2 ≤
      64 * Y^2 * (1 + Y*R) * Real.log (3*Y) / (1 + Y*‖z‖) := by
  have hy : 0 < Y := by linarith
  let L := 16 * Y^2 * (1 + Y*R) / (1 + Y*‖z‖)
  have hL : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ L * ∑ i ∈ s, 1 / (1 + Y*‖z - x i‖) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      apply (pow_le_pow_left₀ (norm_nonneg _) (geometric_decay (by linarith : 1 ≤ Y) (z - x i)) 2).trans
      have hn : ‖z‖ ≤ ‖z - x i‖ + R := by
        linarith only [norm_sub_norm_le z (x i),hs i hi]
      have ht : 1 + Y*‖z‖ ≤ (1+Y*R) * (1+Y*‖z - x i‖) := by
        linarith only [mul_le_mul_of_nonneg_left hn hy.le,
          show 0 ≤ Y^2 * R * ‖z-x i‖ by positivity]
      unfold L
      field_simp
      nlinarith only [ht]
    _ ≤ L * (4 * Real.log (3*Y)) := mul_le_mul_of_nonneg_left (separated_sum hY hsep z) hL
    _ = _ := by unfold L; ring

end HXEX19.Additive
end

/- Goldbach19.ExponentialGrid -/
section
namespace HXEX19.Additive

open GoldbachDensity GoldbachDensityCircle KcDeviation Damped AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def residual (Y : ℝ) (q a : ℕ) [NeZero q] (t : AddCircle (1:ℝ)) : ℂ :=
  positiveFrequencySeries (mangoldtWeight Y) (t + ((a / (q : ℝ) : ℝ) : AddCircle (1:ℝ))) -
    ramanujanCoeff q a * (geom Y t - 1)

variable {Y r : ℝ}

theorem coeff_le (q a : ℕ) [NeZero q] : ‖ramanujanCoeff q a‖ ≤ 1 := by
  let g := fun u : (ZMod q)ˣ => rationalAdditivePhase q a u
  have hh := charCoefficient_sq_sum g (fun u => norm_rationalAdditivePhase q a u)
  have h : ‖charCoefficient g 1‖^2 ≤ 1 := by
    rw [← hh]
    exact single_le_sum (f := fun χ => ‖charCoefficient g χ‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ 1)
  change ‖charCoefficient g 1‖ ≤ 1
  nlinarith

theorem log_ge_one (hY : 4 ≤ Y) : 1 ≤ Real.log (3*Y) :=
  (Real.le_log_iff_exp_le (by linarith : 0 < 3*Y)).mpr (by linarith [Real.exp_one_lt_d9])

theorem continuous_geom (hy : 0 < Y) : Continuous (geom Y) := by
  rw [← funext (geom_eq hy)]
  exact series_continuous (geom_summable hy)

theorem residual_continuous (hY : 1 ≤ Y) (q a : ℕ) [NeZero q] :
    Continuous (residual Y q a) := by
  have h := series_continuous (mangoldtWeight_summable hY)
  exact (h.comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul ((continuous_geom (by linarith : 0 < Y)).sub continuous_const))

private theorem phase_positive (hy : 0 < Y) (u : ℝ) : 0 < ‖phase Y u‖ := by
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [phase_re]
  positivity

theorem pole_uniform (hY : 4 ≤ Y) {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖geom Y (u : AddCircle (1:ℝ)) - 1 - (wLine Y u)⁻¹‖ ≤ 321 := by
  have hy : 0 < Y := by linarith
  have hp := phase_positive hy u
  change ‖geom Y (u : AddCircle (1:ℝ)) - 1 - (phase Y u)⁻¹‖ ≤ _
  by_cases hs : |u| ≤ 1/64
  · have hb : Y⁻¹ ≤ 1/4 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hY
    rw [geom_phase hy]
    exact (pole_error hp (by linarith [phase_bound hy u])).trans (by norm_num)
  have hi : |u| ≤ ‖phase Y u‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    have him : (phase Y u).im = -(2 * Real.pi * u) := by
      norm_num [phase,Complex.mul_re]
    rw [him,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have h1 : ‖(phase Y u)⁻¹‖ ≤ 64 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hp]
    linarith
  have h2 : ‖geom Y (u : AddCircle (1:ℝ))‖ ≤ 256 := by
    apply (geom_decay (show 1 ≤ Y by linarith) hu).trans
    apply (div_le_iff₀ (by positivity : 0 < 1 + Y * |u|)).mpr
    linarith only [mul_le_mul_of_nonneg_left (lt_of_not_ge hs).le hy.le]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) h1).trans
  rw [norm_one]
  linarith

noncomputable def poleResidual (Y : ℝ) (q a : ℕ) [NeZero q] (u : ℝ) : ℂ :=
  positiveFrequencySeries (mangoldtWeight Y)
    ((u + (a:ℝ) / (q:ℝ) : ℝ) : AddCircle (1:ℝ)) - ramanujanCoeff q a * (wLine Y u)⁻¹

private theorem pole_continuous (hY : 1 ≤ Y) (q a : ℕ) [NeZero q] :
    Continuous (poleResidual Y q a) := by
  have hc : Continuous (fun u : ℝ => (u : AddCircle (1:ℝ))) := AddCircle.continuous_mk' 1
  have hw : Continuous (fun u : ℝ => wLine Y u) := by
    unfold wLine
    exact continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hz : ∀ u, wLine Y u ≠ 0 := fun u => norm_pos_iff.mp
    (phase_positive (by linarith : 0 < Y) u)
  have h := series_continuous (mangoldtWeight_summable hY)
  exact (h.comp (hc.comp (continuous_id.add continuous_const))).sub
    (continuous_const.mul (hw.inv₀ hz))

private theorem pole_comparison (hY : 4 ≤ Y) (q a : ℕ) [NeZero q] {u : ℝ} (hu : |u| ≤ 1/2) :
    ‖residual Y q a (u : AddCircle (1:ℝ))‖^2 ≤ 2 * ‖poleResidual Y q a u‖^2 + 210000 := by
  have he : residual Y q a (u : AddCircle (1:ℝ)) = poleResidual Y q a u -
      ramanujanCoeff q a * (geom Y (u : AddCircle (1:ℝ)) - 1 - (wLine Y u)⁻¹) := by
    rw [residual,poleResidual,AddCircle.coe_add]
    ring
  have h : ‖residual Y q a (u : AddCircle (1:ℝ))‖ ≤ ‖poleResidual Y q a u‖ + 321 := by
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add le_rfl
      ((mul_le_of_le_one_left (norm_nonneg _) (coeff_le q a)).trans (pole_uniform hY hu))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith only [sq_nonneg (‖poleResidual Y q a u‖ - 321)]

theorem periodic_grid (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y r : ℝ), 4 ≤ Y → (q:ℝ) ≤ Y →
      0 < r → r ≤ 1/2 →
      (∫ u : ℝ in -r..r, ∑ a ∈ range q, ‖residual Y q a (u : AddCircle (1:ℝ))‖^2) ≤
        C * (q:ℝ) * Real.log (3*Y)^2 * Y * r := by
  obtain ⟨C,hC,h⟩ := lemma5_additive_grid_l2 hg
  refine ⟨2*C+420000, by positivity, ?_⟩
  intro q hq Y r hY hqY hr hr'
  have h1 : 1 ≤ Y := by linarith
  have h2 : 0 < Y := by linarith
  have hK := h q Y r (by linarith) hqY hr (by linarith)
  have hc : Continuous (fun u : ℝ => (u : AddCircle (1:ℝ))) := AddCircle.continuous_mk' 1
  let F (a : ℕ) (u : ℝ) := ‖residual Y q a (u : AddCircle (1:ℝ))‖^2
  let G (a : ℕ) (u : ℝ) := ‖poleResidual Y q a u‖^2
  have hf (a : ℕ) : Continuous (F a) := ((residual_continuous h1 q a).comp hc).norm.pow _
  have hl (a : ℕ) : Continuous (G a) := (pole_continuous h1 q a).norm.pow _
  have hi (a : ℕ) : (∫ u in -r..r, F a u) ≤ 2 * (∫ u in -r..r, G a u) + 420000*r := by
    have hg' : Continuous (fun u => 2 * G a u + 210000) :=
      (continuous_const.mul (hl a)).add continuous_const
    apply (intervalIntegral.integral_mono_on (by linarith : -r ≤ r)
      ((hf a).intervalIntegrable _ _) (hg'.intervalIntegrable _ _) ?_).trans_eq
    · rw [intervalIntegral.integral_add (show IntervalIntegrable (fun u => 2 * G a u) volume (-r) r from
        (continuous_const.mul (hl a)).intervalIntegrable _ _)
        (show IntervalIntegrable (fun _ => (210000:ℝ)) volume (-r) r from continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    intro u hu
    exact pole_comparison hY q a (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  rw [intervalIntegral.integral_finsetSum (f := F) (fun a _ => (hf a).intervalIntegrable _ _)]
  apply (sum_le_sum (s := range q) fun a _ => hi a).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range]
  have hh : (q:ℝ) * (420000*r) ≤ 420000 * (q:ℝ) * Real.log (3*Y)^2 * Y * r := by
    have hle : 1 ≤ Real.log (3*Y)^2 * Y :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (log_ge_one hY)) h1
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (q:ℝ)*r by positivity)]
  change (∑ a ∈ range q, ∫ u in -r..r, G a u) ≤ _ at hK
  linarith only [hh,hK]

end HXEX19.Additive
end
