import Conjectures.Goldbach.R20RingRelationLatticeRank.Part119
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part095
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part121

section
namespace PrimeRelations.SignedBridge.Shortcut

open Finset MeasureTheory Real
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc (unitMean phase)
open scoped ComplexConjugate

noncomputable section
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open private numerators height arc cutoff_le arcs_disjoint mean_eq mean_norm box_norm
  point centerFactor character_on_arc cutoff_range height_le from Conjectures.Goldbach.R20RingRelationLatticeRank.Part119
open private kernel_cont from Conjectures.Goldbach.R20RingRelationLatticeRank.Part095

private theorem major_integral_split {p : ℕ} (hp : 10^20 ≤ (p : ℝ)) :
    (∫ α in majorSet p, sineIntegrand p α ∂AddCircle.haarAddCircle) =
      ∑ q ∈ Icc 1 (cutoff p), ∑ a ∈ numerators q,
        ∫ α in arc p q a, sineIntegrand p α ∂AddCircle.haarAddCircle := by
  let row := fun q => ⋃ a ∈ numerators q, arc p q a
  have eq : majorSet p = ⋃ q ∈ Icc 1 (cutoff p), row q := by
    simp only [majorSet, row, arc, height, div_div, numerators]
  have inte := (sineIntegrand_cont p).integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (.of_compactSpace _)
  have dis : Set.PairwiseDisjoint (↑(Icc 1 (cutoff p)) : Set ℕ) row := by
    intro q hq r hr diff
    simp only [row, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    intro b hb a ha
    exact arcs_disjoint hp hq hr ha hb (Or.inl diff)
  rw [eq, integral_biUnion_finset _ (fun q _ => by dsimp [row, arc]; measurability) dis
    (fun _ _ => inte.integrableOn)]
  refine sum_congr rfl fun q hq => integral_biUnion_finset _ (fun _ _ => measurableSet_closedBall)
    (fun _ ha _ hb diff => arcs_disjoint hp hq hq ha hb (Or.inr diff)) (fun _ _ => inte.integrableOn)

private def sample (p q a : ℕ) (t : ℝ) : ℂ := sineIntegrand p (point p q a t) / (p : ℂ)^3
private def errorBudget (p q : ℕ) : ℝ :=
  let L := log (p : ℝ)
  let m := 1 / (q.totient : ℝ)
  let d := (L^2 / √p) * (q.totient + 13*L) / 2
  3*m^2*d + 3*m*d^2 + d^3

private theorem anchor_norm (t : ℝ) : ‖Sine.anchor t‖ ≤ 1 := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (fun u _ => ?_)).trans_eq
  · norm_num
  · rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,mul_one,
      sub_zero,sub_self,add_zero,Real.exp_zero, Complex.norm_real, Sine.weight,
      Real.norm_eq_abs,abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one (π*u)) 2

private theorem sample_error (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q a : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : q ∈ Icc 1 (cutoff p))
    (ha : a ∈ numerators q) {t : ℝ} (ht : |t| ≤ height p q) :
    ‖sample p q a t - centerFactor p q a * Sine.model t‖ ≤ errorBudget p q := by
  have pos : 0 < p := Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) hp)
  have q1 : 0 < q := (mem_Icc.mp hq).1
  have cop := (mem_filter.mp ha).2
  have cut := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (cutoff_le p)
  have smaller := (rational_major_arc_discrepancies gm grh hp q1 cop cut ht).1
  have sharp : ‖sharpFourierSum p (point p q a t) / p -
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / q.totient) * box t‖ ≤
      ((log p)^2 / √p) * (q.totient + 13*log p) / 2 := by
    apply smaller.trans
    have nonneg : 0 ≤ (log (p:ℝ))^2 / √p * (q.totient + 13*log p) := by
      have lp : 0 ≤ log (p:ℝ) := (by norm_num : (0:ℝ)≤46).trans (log_bridge_range hp)
      positivity
    simp only [div_eq_mul_inv,mul_inv_rev] at nonneg ⊢
    linarith only [nonneg]
  have anchor := sine_discrepancy gm grh hp q1 cop cut ht
  rw [← mean_eq q1 cop] at sharp anchor
  have mulBound {V : ℂ} (v : ‖V‖ ≤ 1) : ‖unitMean q a * V‖ ≤ 1 / (q.totient : ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans (by simpa using mean_norm q1 cop)
  have prod := product_replacement (mulBound (box_norm t)) (mulBound (anchor_norm t)) sharp anchor
  let α := point p q a t
  let χ := fourier (-(p : ℤ)) α
  have normalized : sample p q a t =
      (sharpFourierSum p α / p)^2 * conj (sineSum p α / p) * χ := by
    unfold sample sineIntegrand
    simp only [map_div₀, map_natCast]
    dsimp only [α, χ]
    ring
  have model : centerFactor p q a * Sine.model t =
      (unitMean q a * box t)^2 * conj (unitMean q a * Sine.anchor t) * χ := by
    dsimp only [χ, α]
    rw [character_on_arc pos, centerFactor, Sine.model, map_mul]
    ring
  rw [normalized, model, ← sub_mul, norm_mul, show ‖χ‖ = 1 by
    dsimp only [χ]; rw [fourier_apply, Circle.norm_coe], mul_one]
  exact prod

private theorem sample_continuous {p : ℕ} (_hp : 0 < p) (q a : ℕ) :
    Continuous (sample p q a) := by
  have ht : Continuous (point p q a) := by unfold point; fun_prop
  exact ((sineIntegrand_cont p).comp ht).div_const _

private theorem row_pointwise (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : q ∈ Icc 1 (cutoff p)) (cop : p.Coprime q)
    {t : ℝ} (ht : |t| ≤ height p q) :
    (centerSum q p).re * Sine.kernel t - ∑ a ∈ numerators q, (sample p q a t).re ≤
      (q.totient : ℝ) * errorBudget p q := by
  have eq : (centerSum q p).re * Sine.kernel t =
      ∑ a ∈ numerators q, (centerFactor p q a * Sine.model t).re := by
    rw [← Complex.re_sum, ← sum_mul]
    change _ = (centerSum q p * Sine.model t).re
    rw [centerSum_eval (mem_Icc.mp hq).1 cop, Complex.ofReal_re, Complex.re_ofReal_mul]
    exact congrArg (_ * ·) (Sine.signed_transform t).symm
  have card : (numerators q).card = q.totient := by
    simp [numerators, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  rw [eq, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ numerators q, errorBudget p q := by
      apply sum_le_sum
      intro a ha
      rw [← Complex.sub_re]
      exact (Complex.re_le_norm _).trans ((norm_sub_rev ..).le.trans (sample_error gm grh hp hq ha ht))
    _ = _ := by simp [card, nsmul_eq_mul]

private theorem arc_integral_re {p q : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : 0 < q) (a : ℕ) :
    (∫ α in arc p q a, sineIntegrand p α ∂AddCircle.haarAddCircle).re =
      (p : ℝ)^2 * ∫ t in -height p q..height p q, (sample p q a t).re := by
  have pp : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp
  have pos := Nat.cast_pos.mp pp
  have lp : 0 ≤ log (p : ℝ) := (by norm_num : (0 : ℝ) ≤ 46).trans (log_bridge_range hp)
  have hn : 0 ≤ height p q := by unfold height; positivity
  have small : height p q / p < 1/2 := by
    rw [div_lt_iff₀ pp]
    linarith only [height_le lp hq, (cutoff_range hp).2.2]
  rw [arc, integral_on_scaled_arc _ _ _ _ pp hn small]
  let H := height p q
  have reInt := Complex.reCLM.intervalIntegral_comp_comm
    ((sample_continuous pos q a).intervalIntegrable (-H) H (μ := volume))
  change (∫ t in -H..H, (sample p q a t).re) = (∫ t in -H..H, sample p q a t).re at reInt
  rw [reInt]
  have factor (t : ℝ) : sineIntegrand p (point p q a t) = (p : ℝ)^3 • sample p q a t := by
    rw [sample, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast]
    field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast pos.ne']
  change ((p : ℝ)⁻¹ • ∫ t in -H..H, sineIntegrand p (point p q a t)).re = _
  simp_rw [factor]
  rw [intervalIntegral.integral_smul, smul_smul, Complex.real_smul, Complex.re_ofReal_mul]
  field_simp [pp.ne']

private theorem row_integral_error (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : q ∈ Icc 1 (cutoff p)) (cop : p.Coprime q) :
    (p : ℝ)^2 * Sine.denominatorMass (log p) q p -
      (∑ a ∈ numerators q, ∫ α in arc p q a, sineIntegrand p α ∂AddCircle.haarAddCircle).re ≤
      (p : ℝ)^2 * (4 * log p * errorBudget p q) := by
  let H := height p q
  have pp : 0 < p := Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) hp)
  have lp : 0 ≤ log (p : ℝ) := (by norm_num : (0 : ℝ) ≤ 46).trans (log_bridge_range hp)
  have h0 : 0 ≤ H := by dsimp [H, height]; positivity
  have fi : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1)
  let S := fun t => ∑ a ∈ numerators q, (sample p q a t).re
  have cs (a : ℕ) : Continuous (fun t => (sample p q a t).re) :=
    Complex.continuous_re.comp (sample_continuous pp q a)
  have sumC : Continuous S := continuous_finsetSum _ fun a _ => cs a
  have modelC := kernel_cont.const_mul (centerSum q p).re
  have bound := intervalIntegral.integral_mono_on (μ := volume) (show -H ≤ H by linarith)
    ((modelC.sub sumC).intervalIntegrable ..) (g := fun _ => (q.totient : ℝ) * errorBudget p q)
    (continuous_const.intervalIntegrable ..) (fun t ht => row_pointwise gm grh hp hq cop (abs_le.mpr ht))
  simp only [Pi.sub_apply] at bound
  rw [intervalIntegral.integral_sub (modelC.intervalIntegrable ..) (sumC.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at bound
  have len : (H - -H) * ((q.totient : ℝ) * errorBudget p q) = 4 * log p * errorBudget p q := by
    dsimp [H, height]
    field_simp [fi.ne']
    ring
  rw [len] at bound
  have summed : (∑ a ∈ numerators q, ∫ α in arc p q a, sineIntegrand p α ∂AddCircle.haarAddCircle).re =
      (p : ℝ)^2 * ∫ t in -H..H, S t := by
    rw [Complex.re_sum, show (∫ t in -H..H, S t) = _ from
      intervalIntegral.integral_finsetSum (fun a (_ : a ∈ numerators q) => (cs a).intervalIntegrable ..),
      mul_sum]
    exact sum_congr rfl fun a _ => arc_integral_re hp (mem_Icc.mp hq).1 a
  rw [summed, ← mul_sub]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

theorem major_model_replacement (gm : PrefixGMInput) (grh : PrefixGRH)
    {p : ℕ} (hp : 18888854245460153466880 < p) (prime : p.Prime) :
    (p : ℝ)^2 * (∑ q ∈ Icc 1 (cutoff p), Sine.denominatorMass (log p) q p) -
      (∫ α in majorSet p, sineIntegrand p α ∂AddCircle.haarAddCircle).re ≤ 0.104 * (p : ℝ)^2 := by
  have pr : (10 : ℝ)^20 ≤ p := by exact_mod_cast (show 10^20 ≤ p by omega)
  have rangeP := cutoff_range pr
  have cop (q : ℕ) (hq : q ∈ Icc 1 (cutoff p)) : p.Coprime q :=
    prime.coprime_iff_not_dvd.mpr fun d => (Nat.not_le_of_lt ((mem_Icc.mp hq).2.trans_lt rangeP.2.1))
      (Nat.le_of_dvd (mem_Icc.mp hq).1 d)
  have total := sum_le_sum (fun q (hq : q ∈ Icc 1 (cutoff p)) => row_integral_error gm grh pr hq (cop q hq))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at total
  have budget : 4 * log p * (∑ q ∈ Icc 1 (cutoff p), errorBudget p q) < 0.104 :=
    Shortcut.summed_replacement (by exact_mod_cast (show 10^22 ≤ p by omega)) (Nat.le_trans (by decide : 1 ≤ 2) rangeP.1) (cutoff_le p)
  rw [major_integral_split pr, Complex.re_sum, mul_comm (0.104 : ℝ)]
  exact total.trans (mul_le_mul_of_nonneg_left budget.le (sq_nonneg _))

theorem sine_major_lower_bound (gm : PrefixGMInput) (grh : PrefixGRH)
    {p : ℕ} (hp : 18888854245460153466880 < p) (prime : p.Prime) :
    0.393 * (p : ℝ)^2 < (∫ α in majorSet p, sineIntegrand p α ∂AddCircle.haarAddCircle).re := by
  have pr : (10 : ℝ)^20 ≤ p := by exact_mod_cast (show 10^20 ≤ p by omega)
  have pos : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) pr
  have rangeP := cutoff_range pr
  have model := Sine.major_model_floor_at_scale prime rangeP.2.1 rangeP.1 hp
  have scaled := mul_lt_mul_of_pos_left model (sq_pos_of_pos pos)
  linarith only [scaled, major_model_replacement gm grh hp prime]

end
end PrimeRelations.SignedBridge.Shortcut
end
