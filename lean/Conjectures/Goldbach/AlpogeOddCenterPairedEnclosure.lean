import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation

open Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace Conjectures.Goldbach.OddCenterPaired

noncomputable section

private theorem cpow_sub_bound {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(u : ℂ) ^ (-s) - (v : ℂ) ^ (-s)‖ ≤
      ‖s‖ * u ^ (-s.re - 1) * (v - u) := by
  have hsn : s ≠ 0 := fun h => by simp [h] at hs
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc u v) :
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s))
        ((-s) * (x : ℂ) ^ (-s - 1)) (Set.Icc u v) x :=
    (hasDerivAt_ofReal_cpow_const (hu.trans_le hx.1).ne'
      (neg_ne_zero.mpr hsn)).hasDerivWithinAt
  rw [norm_sub_rev]
  apply norm_image_sub_le_of_norm_deriv_le_segment' hderiv _ v ⟨huv, le_rfl⟩
  intro x hx
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (hu.trans_le hx.1),
    Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hu hx.1 (by linarith)) (norm_nonneg _)

private def hurwitzPair (a b : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ((k : ℝ) + a : ℝ) ^ (-s) - ((k : ℝ) + b : ℝ) ^ (-s)

private theorem hurwitzPair_bound {a b ε M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hε : 0 < ε) (s : ℂ) (hs : ε ≤ s.re) (hM : ‖s‖ ≤ M) (k : ℕ) :
    ‖hurwitzPair a b (k + 1) s‖ ≤ (M * (b - a)) * (↑(k + 1) : ℝ) ^ (-ε - 1) := by
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hb' : 0 ≤ b - a := sub_nonneg.mpr hab
  unfold hurwitzPair
  calc
    _ ≤ ‖s‖ * ((↑(k + 1) : ℝ) + a) ^ (-s.re - 1) *
        (((↑(k + 1) : ℝ) + b) - ((↑(k + 1) : ℝ) + a)) :=
      cpow_sub_bound (by positivity) (by linarith) (hε.trans_le hs)
    _ ≤ M * ((↑(k + 1) : ℝ) + a) ^ (-s.re - 1) * (b - a) := by
      rw [show ((↑(k+1) : ℝ) + b) - ((↑(k+1) : ℝ) + a) = b - a by ring]
      gcongr
    _ ≤ M * (↑(k + 1) : ℝ) ^ (-ε - 1) * (b - a) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans hM)) hb'
      exact (Real.rpow_le_rpow_of_nonpos hk' (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
    _ = _ := by ring

private theorem hurwitzPair_majorant_summable (c ε : ℝ) (hε : 0 < ε) :
    Summable (fun k : ℕ => c * (↑(k + 1) : ℝ) ^ (-ε - 1)) :=
  ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))).mul_left c

private theorem hurwitzPair_absSummable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hs : 0 < s.re) : Summable (fun k => ‖hurwitzPair a b k s‖) := by
  apply (summable_nat_add_iff 1).1
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (hurwitzPair_bound ha hab hs s le_rfl le_rfl)
    (hurwitzPair_majorant_summable _ _ hs)

private theorem hurwitzPair_entire (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    Differentiable ℂ (hurwitzPair a b k) := by
  unfold hurwitzPair
  have ha' : (0 : ℝ) < (k : ℝ) + a := by positivity
  have hb' : (0 : ℝ) < (k : ℝ) + b := by linarith
  exact (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha'.ne'))).sub
    (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hb'.ne')))

private theorem hurwitzPair_differentiableOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    DifferentiableOn ℂ (fun s => ∑' k, hurwitzPair a b k s) {s : ℂ | 0 < s.re} := by
  intro z hz
  change 0 < z.re at hz
  let ε := z.re / 2
  let M := ‖z‖ + 1
  let U := {s : ℂ | ε < s.re} ∩ {s : ℂ | ‖s‖ < M}
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := by
    change ε < z.re ∧ ‖z‖ < M
    dsimp [ε, M]
    constructor <;> linarith
  have hUpos (s : ℂ) (hs : s ∈ U) : 0 < s.re := hε.trans hs.1
  have hd : DifferentiableOn ℂ (fun s => ∑' k : ℕ, hurwitzPair a b (k + 1) s) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (hurwitzPair_majorant_summable (M * (b - a)) ε hε)
      (fun k => (hurwitzPair_entire a b ha hab (k + 1)).differentiableOn) hU
      (fun k s hs => hurwitzPair_bound ha hab hε s hs.1.le hs.2.le k)
  have heq : (fun s => hurwitzPair a b 0 s + ∑' k : ℕ, hurwitzPair a b (k + 1) s) =ᶠ[𝓝 z]
      (fun s => ∑' k, hurwitzPair a b k s) := by
    filter_upwards [hU.mem_nhds hzU] with s hs
    exact ((hurwitzPair_absSummable ha hab (hUpos s hs)).of_norm.tsum_eq_zero_add).symm
  exact (((hurwitzPair_entire a b ha hab 0).differentiableAt.add
    (hd.differentiableAt (hU.mem_nhds hzU))).congr_of_eventuallyEq heq.symm).differentiableWithinAt

private theorem hurwitzPair_identity {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (b : UnitAddCircle) s = ∑' k, hurwitzPair a b k s := by
  let U := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hA : AnalyticOnNhd ℂ (fun s =>
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (b : UnitAddCircle) s) U :=
    (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _).differentiableOn.analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (fun s => ∑' k, hurwitzPair a b k s) U :=
    (hurwitzPair_differentiableOn ha hab).analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hbig : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  refine (hA.eqOn_of_preconnected_of_eventuallyEq hB hpre h2 ?_) (show s ∈ U from hs)
  filter_upwards [hbig] with z hz
  have ha' : a ∈ Set.Icc 0 1 := ⟨ha.le, hab.trans hb⟩
  have hb' : b ∈ Set.Icc 0 1 := ⟨ha.le.trans hab, hb⟩
  have hsa := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha' hz
  have hsb := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hb' hz
  simpa only [hurwitzPair, Complex.ofReal_add, Complex.ofReal_natCast, Complex.cpow_neg, one_div] using
    (hsa.sub hsb).tsum_eq.symm

private def realPair (d a b t : ℝ) : ℝ :=
  (Real.sqrt (d * t + a))⁻¹ - (Real.sqrt (d * t + b))⁻¹

private def pairPrimitive (d a b t : ℝ) : ℝ :=
  (2 / d) * (Real.sqrt (d * t + a) - Real.sqrt (d * t + b))

private theorem pair_sqrt_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
  apply (eq_div_iff (by positivity)).2
  nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

private theorem realPair_eq_div {d a b t : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    realPair d a b t = (b - a) /
      (Real.sqrt (d*t+a) * Real.sqrt (d*t+b) *
        (Real.sqrt (d*t+a) + Real.sqrt (d*t+b))) := by
  have hX : 0 < d*t+a := by positivity
  have hY : 0 < d*t+b := by linarith
  have hX' : 0 < Real.sqrt (d*t+a) := Real.sqrt_pos_of_pos hX
  have hY' : 0 < Real.sqrt (d*t+b) := Real.sqrt_pos_of_pos hY
  have hS := pair_sqrt_sub hY hX
  unfold realPair
  calc
    _ = (Real.sqrt (d*t+b) - Real.sqrt (d*t+a)) /
        (Real.sqrt (d*t+a) * Real.sqrt (d*t+b)) := by
      field_simp
    _ = _ := by rw [hS, div_div]; ring_nf

private theorem realPair_nonneg {d a b t : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (ht : 0 ≤ t) : 0 ≤ realPair d a b t := by
  rw [realPair_eq_div hd ha hab ht]
  have hb : 0 < b := ha.trans_le hab
  exact div_nonneg (sub_nonneg.mpr hab) (by positivity)

private theorem realPair_antitone {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b) :
    AntitoneOn (realPair d a b) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hb : 0 < b := ha.trans_le hab
  rw [realPair_eq_div hd ha hab hy, realPair_eq_div hd ha hab hx]
  have hxa : Real.sqrt (d * x + a) ≤ Real.sqrt (d * y + a) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hxb : Real.sqrt (d * x + b) ≤ Real.sqrt (d * y + b) :=
    Real.sqrt_le_sqrt (by gcongr)
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) (by gcongr)

private theorem pairPrimitive_deriv {d a b t : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (ht : 0 ≤ t) :
    HasDerivAt (pairPrimitive d a b) (realPair d a b t) t := by
  have hX : 0 < d*t+a := by positivity
  have hY : 0 < d*t+b := by linarith
  have hX' : 0 < Real.sqrt (d*t+a) := Real.sqrt_pos_of_pos hX
  have hY' : 0 < Real.sqrt (d*t+b) := Real.sqrt_pos_of_pos hY
  have h1 : HasDerivAt (fun t => Real.sqrt (d*t+a)) (d / (2 * Real.sqrt (d*t+a))) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul d).add_const a).sqrt hX.ne'
  have h2 : HasDerivAt (fun t => Real.sqrt (d*t+b)) (d / (2 * Real.sqrt (d*t+b))) t := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul d).add_const b).sqrt hY.ne'
  have heq : (2/d)*(d/(2*Real.sqrt (d*t+a))-d/(2*Real.sqrt (d*t+b))) =
      realPair d a b t := by
    unfold realPair
    field_simp
  rw [← heq]
  exact (h1.sub h2).const_mul _

private theorem pairPrimitive_tendsto {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (pairPrimitive d a b) atTop (𝓝 0) := by
  have hz (c : ℝ) : Tendsto (fun t : ℝ => Real.sqrt (d*t+c)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop c (tendsto_id.const_mul_atTop hd))
  have hden : Tendsto (fun t : ℝ => Real.sqrt (d*t+a) + Real.sqrt (d*t+b)) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hz a)
  have hout : Tendsto (fun t : ℝ =>
      (2/d) * ((a-b) / (Real.sqrt (d*t+a) + Real.sqrt (d*t+b)))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a-b)).div_atTop hden).const_mul (2/d)
  apply hout.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold pairPrimitive
  congr 1
  have hb : 0 < b := ha.trans_le hab
  rw [pair_sqrt_sub (by positivity : 0 < d*t+a) (by positivity : 0 < d*t+b)]
  congr 1
  ring

private theorem realPair_tail {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (hsum : Summable (fun k : ℕ => realPair d a b k)) (K : ℕ) :
    |(∑' k : ℕ, realPair d a b k) -
       ((∑ k ∈ Finset.range K, realPair d a b k) - pairPrimitive d a b K)| ≤
       realPair d a b K := by
  let f := realPair d a b
  let P := pairPrimitive d a b
  have hn (t : ℝ) (ht : t ∈ Set.Ioi (K : ℝ)) : 0 ≤ f t :=
    realPair_nonneg hd ha hab ((Nat.cast_nonneg K).trans ht.le)
  have hf' (t : ℝ) (ht : t ∈ Set.Ici (K : ℝ)) : HasDerivAt P (f t) t :=
    pairPrimitive_deriv hd ha hab ((Nat.cast_nonneg K).trans ht)
  have hi := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hf' hn (pairPrimitive_tendsto hd ha hab)
  have hcalc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hf' hn (pairPrimitive_tendsto hd ha hab)
  rw [zero_sub] at hcalc
  have hanti : AntitoneOn f (Set.Ici (K : ℝ)) :=
    (realPair_antitone hd ha hab).mono (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg K))
  have hs' : Summable (fun k : ℕ => f ((k+K : ℕ) : ℝ)) := (summable_nat_add_iff K).2 hsum
  have hL := hanti.integral_le_tsum_comp_add K hsum hn
  have hU := hanti.tsum_comp_add_le_integral K hi hn
  have hS := hs'.tsum_eq_zero_add
  change |(∑' k : ℕ, f k) - ((∑ k ∈ Finset.range K, f k) - P K)| ≤ f K
  rw [← hsum.sum_add_tsum_nat_add K]
  rw [hcalc] at hL hU
  rw [abs_of_nonneg (by linarith [hL])]
  simp only [Nat.zero_add, Nat.add_right_comm _ 1 K] at hS
  linarith

private theorem cpow_half_inv {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt x)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, Complex.ofReal_inv, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

private theorem hurwitzPair_scaled {d a b : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ d) :
    (d : ℂ) ^ (-(1/2 : ℂ)) *
      (HurwitzZeta.hurwitzZeta (((a/d : ℝ)) : UnitAddCircle) (1/2 : ℂ) -
        HurwitzZeta.hurwitzZeta (((b/d : ℝ)) : UnitAddCircle) (1/2 : ℂ)) =
      (↑(∑' k : ℕ, realPair d a b k) : ℂ) ∧
    Summable (fun k : ℕ => realPair d a b k) := by
  let s : ℂ := 1 / 2
  have hS : 0 < s.re := by norm_num [s]
  have ha' := div_pos ha hd
  have hab' := div_le_div_of_nonneg_right hab hd.le
  have hb' := (div_le_one hd).2 hb
  have hterm (k : ℕ) (c : ℝ) (hc : 0 < c) :
      (d : ℂ) ^ (-s) * (((k : ℝ) + c/d : ℝ) : ℂ) ^ (-s) =
        (↑((Real.sqrt (d*(k : ℝ)+c))⁻¹) : ℂ) := by
    rw [← Complex.mul_cpow_ofReal_nonneg hd.le (by positivity)]
    have hprod : d*((k : ℝ)+c/d) = d*(k : ℝ)+c := by field_simp
    rw [← Complex.ofReal_mul, hprod]
    exact cpow_half_inv (by positivity)
  have hscaled (k : ℕ) : (d : ℂ) ^ (-s) * hurwitzPair (a/d) (b/d) k s =
      (realPair d a b k : ℂ) := by
    rw [hurwitzPair, mul_sub, hterm k a ha, hterm k b (ha.trans_le hab),
      ← Complex.ofReal_sub]
    rfl
  have hsum := ((hurwitzPair_absSummable ha' hab' hS).of_norm).mul_left ((d : ℂ) ^ (-s))
  simp_rw [hscaled] at hsum
  refine ⟨?_, Complex.summable_ofReal.mp hsum⟩
  change _ * (HurwitzZeta.hurwitzZeta (((a / d : ℝ)) : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (((b / d : ℝ)) : UnitAddCircle) s) = _
  rw [hurwitzPair_identity ha' hab' hb' hS, ← tsum_mul_left, Complex.ofReal_tsum]
  exact tsum_congr hscaled

private def lowerResidues (d : ℕ) : Finset ℕ :=
  (Finset.Ico 1 d).filter (fun a => 2*a < d)

private def lowerClasses (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  Finset.univ.filter (fun a => 0 < a.val ∧ 2*a.val < d)

private theorem odd_character_neg {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hodd : χ (-1) = -1) (x : ZMod d) : χ (-x) = -χ x := by
  rw [← neg_one_mul x, map_mul, hodd, neg_one_mul]

private theorem sum_odd_pairs {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hodd : χ (-1) = -1) (F : ZMod d → ℂ) :
    (∑ j : ZMod d, χ j * F j) =
      ∑ a ∈ lowerResidues d, χ (a : ZMod d) * (F (a : ZMod d) - F (-(a : ZMod d))) := by
  classical
  let S := lowerClasses d
  let R := S.image (Neg.neg : ZMod d → ZMod d)
  have hS (a : ZMod d) : a ∈ S ↔ 0 < a.val ∧ 2*a.val < d := by
    simp [S, lowerClasses]
  have hneg (a : ZMod d) (ha : a ≠ 0) : (-a).val = d - a.val := by
    let _ : NeZero a := ⟨ha⟩
    exact ZMod.val_neg_of_ne_zero a
  have hne (a : ZMod d) (ha : 0 < a.val) : a ≠ 0 :=
    fun he => by simp [he] at ha
  have hdis : Disjoint S R := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hjR
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hjR
    have hm := (hS x).mp hx
    have hm' := (hS (-x)).mp hj
    rw [hneg x (hne x hm.1)] at hm'
    omega
  have hfixed (j : ZMod d) (hj : j ∉ S ∪ R) : -j = j := by
    by_cases hj0 : j = 0
    · simp [hj0]
    have hval : 0 < j.val := ZMod.val_pos.mpr hj0
    have hf : ¬ j ∈ S := fun h => hj (Finset.mem_union_left _ h)
    have hf' : ¬ -j ∈ S := fun h => hj (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-j,h,neg_neg j⟩))
    have hnegval := hneg j hj0
    have hval_lt := j.val_lt
    have h₂ : d ≤ 2*j.val := by
      by_contra! h
      exact hf ((hS j).mpr ⟨hval,h⟩)
    have h₂' : d ≤ 2*(d - j.val) := by
      by_contra! h
      exact hf' ((hS (-j)).mpr ⟨by omega,by omega⟩)
    exact ZMod.val_injective d (by omega)
  have hsumR : (∑ j ∈ R, χ j * F j) = ∑ j ∈ S, χ (-j) * F (-j) := by
    unfold R
    rw [Finset.sum_image]
    exact fun x _ y _ he => neg_injective he
  calc
    _ = ∑ j ∈ S ∪ R, χ j * F j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hh := odd_character_neg χ hodd j
      rw [hfixed j hj] at hh
      have hz : χ j = 0 := by linear_combination hh / 2
      rw [hz, zero_mul]
    _ = ∑ j ∈ S, χ j * (F j - F (-j)) := by
      rw [Finset.sum_union hdis, hsumR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [odd_character_neg χ hodd j]
      ring
    _ = _ := by
      apply Finset.sum_bij (fun j _ => j.val)
      · intro j hj
        rcases (hS j).mp hj with ⟨hpos, hlt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, j.val_lt⟩, hlt⟩
      · intro j _ k _ heq
        exact ZMod.val_injective d heq
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨hr, hlt⟩
        rcases Finset.mem_Ico.mp hr with ⟨hpos, hlt'⟩
        refine ⟨(a : ZMod d), (hS _).mpr ?_, ZMod.val_natCast_of_lt hlt'⟩
        rw [ZMod.val_natCast_of_lt hlt']
        exact ⟨hpos, hlt⟩
      · intro j _
        rw [ZMod.natCast_zmod_val]

private theorem odd_lfunction_series {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hodd : χ (-1) = -1) :
    DirichletCharacter.LFunction χ (1/2 : ℂ) =
      ∑ a ∈ lowerResidues d, χ (a : ZMod d) *
        (↑(∑' k : ℕ, realPair d a (d-a : ℕ) k) : ℂ) := by
  unfold DirichletCharacter.LFunction ZMod.LFunction
  rw [sum_odd_pairs χ hodd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rcases Finset.mem_filter.mp ha with ⟨haI, hlt⟩
  rcases Finset.mem_Ico.mp haI with ⟨ha0, had⟩
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha0
  have hdR : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hdif : (d-a : ℕ) ≤ d := Nat.sub_le ..
  have hle : a ≤ d-a := by omega
  have haval := ZMod.val_natCast_of_lt (n := d) had
  have hane : (a : ZMod d) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at haval
    omega
  let _ : NeZero (a : ZMod d) := ⟨hane⟩
  rw [ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, ZMod.val_neg_of_ne_zero, haval]
  rw [← mul_left_comm]
  congr 1
  exact (hurwitzPair_scaled hdR haR (by exact_mod_cast hle) (by exact_mod_cast hdif)).1

private theorem odd_lfunction_error {d : ℕ} [NeZero d] (K : ℕ)
    (χ : DirichletCharacter ℂ d) (hodd : χ (-1) = -1) :
    ‖DirichletCharacter.LFunction χ (1/2 : ℂ) -
      ∑ a ∈ lowerResidues d, χ (a : ZMod d) *
        (↑((∑ k ∈ Finset.range K, realPair d a (d-a : ℕ) k) -
          pairPrimitive d a (d-a : ℕ) K) : ℂ)‖ ≤
      ∑ a ∈ lowerResidues d, realPair d a (d-a : ℕ) K := by
  rw [odd_lfunction_series χ hodd, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨haI, hlt⟩
  rcases Finset.mem_Ico.mp haI with ⟨ha0, had⟩
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha0
  have hdR : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hdif : (d-a : ℕ) ≤ d := Nat.sub_le ..
  have hle : a ≤ d-a := by omega
  have hsum := (hurwitzPair_scaled (b := ((d-a : ℕ) : ℝ)) hdR haR (by exact_mod_cast hle) (by exact_mod_cast hdif)).2
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans
    (realPair_tail hdR haR (by exact_mod_cast hle) hsum K)

end
end Conjectures.Goldbach.OddCenterPaired

theorem Conjectures.Goldbach.AlpogeOddCenterPairedEnclosure : (by
  classical
  exact
    let residues : ℕ → Finset ℕ := fun d =>
      (Finset.Ico 1 d).filter (fun a => 2*a < d)
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    let approximation : (d : ℕ) → ℕ → DirichletCharacter ℂ d → ℂ := fun d K χ =>
      ∑ a ∈ residues d, χ (a : ZMod d) *
        (((∑ k ∈ Finset.range K, delta d k a) + correction d K a : ℝ) : ℂ)
    let radius : ℕ → ℕ → ℝ := fun d K =>
      ∑ a ∈ residues d, delta d K a
    ∀ d K : ℕ, 0 < K → ∀ inst : NeZero d, ∀ χ : DirichletCharacter ℂ d,
      χ (-1 : ZMod d) = -1 →
      ‖@DirichletCharacter.LFunction d inst χ (1/2 : ℂ) - approximation d K χ‖ ≤ radius d K) := by
  classical
  dsimp only
  intro d K _ inst χ hodd
  let _ : NeZero d := inst
  open Conjectures.Goldbach.OddCenterPaired in
    simpa only [lowerResidues, realPair, pairPrimitive, Nat.cast_add, Nat.cast_mul,
      mul_comm (d : ℝ), sub_eq_add_neg, ← mul_neg, neg_add, neg_neg, add_comm]
      using odd_lfunction_error K χ hodd
