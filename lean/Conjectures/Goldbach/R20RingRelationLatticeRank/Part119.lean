import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part094
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part118

section
namespace PrimeRelations.SignedBridge

open Finset MeasureTheory Real
open ArithmeticFunction (moebius moebius_apply_of_squarefree moebius_eq_zero_of_not_squarefree)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc (unitMean phase)
open scoped ComplexConjugate

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def numerators (q : ℕ) := (range q).filter (fun a => a.Coprime q)
private def height (p q : ℕ) : ℝ := 2 * log p / q.totient
private def arc (p q a : ℕ) : Set UnitCircle :=
  Metric.closedBall (((a : ℝ) / q : ℝ) : UnitCircle) (height p q / p)

private theorem cutoff_le (p : ℕ) : (cutoff p : ℝ) ≤ 1.1 * (log p)^2 :=
  Nat.floor_le (by positivity)

private theorem widths_fit {p : ℕ} (hp : 10^20 ≤ (p : ℝ)) :
    4 * log p * (1.1 * (log p)^2)^2 < p := by
  let L := log (p : ℝ)
  have hL : 46 ≤ L := log_bridge_range hp
  have lp : 0 < L := by linarith
  have h := Real.pow_div_factorial_le_exp L lp.le 9
  rw [show exp L = p from exp_log (lt_of_lt_of_le (by norm_num) hp)] at h
  norm_num [Nat.factorial] at h
  have low := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46) hL 4
  have prod := mul_le_mul_of_nonneg_right low (pow_nonneg lp.le 5)
  change 4 * L * (1.1 * L^2)^2 < _
  nlinarith only [h, prod, pow_pos lp 5]

private theorem height_le {p q : ℕ} (lp : 0 ≤ log (p : ℝ)) (hq : 0 < q) :
    height p q ≤ 2 * log p := by
  exact div_le_self (mul_nonneg (by norm_num) lp) (by exact_mod_cast Nat.totient_pos.mpr hq)

private theorem arcs_disjoint {p q r a b : ℕ} (hp : 10^20 ≤ (p : ℝ))
    (hq : q ∈ Icc 1 (cutoff p)) (hr : r ∈ Icc 1 (cutoff p))
    (ha : a ∈ numerators q) (hb : b ∈ numerators r) (diff : q ≠ r ∨ a ≠ b) :
    Disjoint (arc p q a) (arc p r b) := by
  have pp : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp
  have lp : 0 ≤ log (p : ℝ) := (by norm_num : (0 : ℝ) ≤ 46).trans (log_bridge_range hp)
  obtain ⟨q1,qQ⟩ := mem_Icc.mp hq
  obtain ⟨r1,rQ⟩ := mem_Icc.mp hr
  obtain ⟨aq,ca⟩ := mem_filter.mp ha
  obtain ⟨br,cb⟩ := mem_filter.mp hb
  have sep := center_separation q1 r1 (mem_range.mp aq) (mem_range.mp br) ca cb diff
  apply Metric.closedBall_disjoint_closedBall
  apply lt_of_lt_of_le _ sep
  have den : (0 : ℝ) < (q : ℝ) * r := mul_pos (Nat.cast_pos.mpr q1) (Nat.cast_pos.mpr r1)
  have qq : (q : ℝ) ≤ 1.1 * (log p)^2 := (Nat.cast_le.mpr qQ).trans (cutoff_le p)
  have rr : (r : ℝ) ≤ 1.1 * (log p)^2 := (Nat.cast_le.mpr rQ).trans (cutoff_le p)
  have qr := mul_le_mul qq rr (Nat.cast_nonneg _) (by positivity)
  rw [← add_div, div_lt_div_iff₀ pp den, one_mul]
  apply lt_of_le_of_lt _ (widths_fit hp)
  rw [sq (1.1 * _)]
  exact mul_le_mul (by linarith only [height_le lp q1, height_le lp r1]) qr den.le (by positivity)

private theorem integrand_continuous {p : ℕ} (hp : 0 < p) : Continuous (integrand p) := by
  have sharp : Continuous (sharpFourierSum p) :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (fourier _).continuous
  have anchor : Continuous (anchorFourierSum p) := by
    apply continuous_tsum (fun n => continuous_const.mul (fourier _).continuous) (summable_anchorWeight hp)
    intro n α
    change ‖(anchorWeight p n : ℂ) * fourier (n : ℤ) α‖ ≤ _
    simp [fourier_apply, Circle.norm_coe, Real.norm_of_nonneg (anchorWeight_nonneg p n)]
  exact (((sharp.pow 2).mul (Complex.continuous_conj.comp anchor)).mul (fourier _).continuous)

private theorem major_integral_split {p : ℕ} (hp : 10^20 ≤ (p : ℝ)) :
    (∫ α in majorSet p, integrand p α ∂AddCircle.haarAddCircle) =
      ∑ q ∈ Icc 1 (cutoff p), ∑ a ∈ numerators q,
        ∫ α in arc p q a, integrand p α ∂AddCircle.haarAddCircle := by
  let row := fun q => ⋃ a ∈ numerators q, arc p q a
  have eq : majorSet p = ⋃ q ∈ Icc 1 (cutoff p), row q := by
    simp only [majorSet, row, arc, height, div_div, numerators]
  have inte := (integrand_continuous (Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) hp))
    ).integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle) (.of_compactSpace _)
  have dis : Set.PairwiseDisjoint (↑(Icc 1 (cutoff p)) : Set ℕ) row := by
    intro q hq r hr diff
    simp only [row, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    intro b hb a ha
    exact arcs_disjoint hp hq hr ha hb (Or.inl diff)
  rw [eq, integral_biUnion_finset _ (fun q _ => by dsimp [row, arc]; measurability) dis
    (fun _ _ => inte.integrableOn)]
  refine sum_congr rfl fun q hq => integral_biUnion_finset _ (fun _ _ => measurableSet_closedBall)
    (fun _ ha _ hb diff => arcs_disjoint hp hq hq ha hb (Or.inr diff)) (fun _ _ => inte.integrableOn)

private theorem mean_eq {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    unitMean q a = ((moebius q : ℤ) : ℂ) / q.totient := by
  have arith := congrArg (conj : ℂ → ℂ) (GoldbachDensity.coprime_ramanujan_eq_moebius hq ha)
  simp only [map_sum, map_intCast] at arith
  apply congrArg (fun z : ℂ => z / q.totient)
  refine Eq.trans (sum_congr rfl fun n _ => ?_) arith
  rw [GoldbachDensity.rationalPhase, ← Complex.exp_conj, phase]
  apply congrArg Complex.exp
  simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Complex.ofReal_div]
  ring

private theorem mean_norm {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ‖unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
  rw [mean_eq hq ha, norm_div, Complex.norm_natCast, Complex.norm_intCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have bound : |(moebius q : ℤ)| ≤ 1 := by
    by_cases hs : Squarefree q
    · simp [moebius_apply_of_squarefree hs]
    · simp [moebius_eq_zero_of_not_squarefree hs]
  exact_mod_cast bound

private theorem box_norm (t : ℝ) : ‖box t‖ ≤ 1 := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (fun u _ => ?_)).trans_eq
  · norm_num
  · rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]

private theorem laplace_norm (t : ℝ) : ‖laplace t‖ ≤ 1 := by
  unfold laplace
  apply (norm_integral_le_integral_norm _).trans_eq
  have e (u : ℝ) : ‖Complex.exp ((-1 + 2 * ((π*t : ℝ) : ℂ) * Complex.I) * u)‖ = exp (-u) := by
    simp [Complex.norm_exp, Complex.mul_re]
  simp_rw [e]
  simpa using integral_exp_neg_Ioi (0 : ℝ)

private def point (p q a : ℕ) (t : ℝ) : UnitCircle := ((a / q + t / p : ℝ) : UnitCircle)
private def sample (p q a : ℕ) (t : ℝ) : ℂ := integrand p (point p q a t) / (p : ℂ)^3
private def centerFactor (p q a : ℕ) : ℂ :=
  (unitMean q a)^2 * conj (unitMean q a) * phase (-(p : ℝ) * ((a : ℝ) / q))
private def transform (t : ℝ) : ℂ :=
  Complex.exp (-(2 * ((π*t : ℝ) : ℂ) * Complex.I)) * box t^2 * conj (laplace t)
private def errorBudget (p q : ℕ) : ℝ :=
  let L := log (p : ℝ)
  let m := 1 / (q.totient : ℝ)
  let d := (L^2 / √p) * (q.totient + 13*L) / 4
  3*m^2*d + 3*m*d^2 + d^3

private theorem character_on_arc {p : ℕ} (hp : 0 < p) (q a : ℕ) (t : ℝ) :
    fourier (-(p : ℤ)) (point p q a t) = phase (-(p : ℝ) * ((a : ℝ)/q)) *
      Complex.exp (-(2 * ((π*t : ℝ) : ℂ) * Complex.I)) := by
  rw [point, fourier_coe_apply, phase, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  have nz : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  ring_nf
  simp [nz, mul_assoc, mul_left_comm, mul_comm]

private theorem sample_error (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q a : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : q ∈ Icc 1 (cutoff p))
    (ha : a ∈ numerators q) {t : ℝ} (ht : |t| ≤ height p q) :
    ‖sample p q a t - centerFactor p q a * transform t‖ ≤ errorBudget p q := by
  have pos : 0 < p := Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) hp)
  have q1 : 0 < q := (mem_Icc.mp hq).1
  have cop := (mem_filter.mp ha).2
  have cut := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (cutoff_le p)
  obtain ⟨sharp, anchor⟩ := rational_major_arc_discrepancies gm grh hp q1 cop cut ht
  rw [← mean_eq q1 cop] at sharp anchor
  have mulBound {V : ℂ} (v : ‖V‖ ≤ 1) : ‖unitMean q a * V‖ ≤ 1 / (q.totient : ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans (by simpa using mean_norm q1 cop)
  have prod := product_replacement (mulBound (box_norm t)) (mulBound (laplace_norm t)) sharp anchor
  let α := point p q a t
  let χ := fourier (-(p : ℤ)) α
  have normalized : sample p q a t =
      (sharpFourierSum p α / p)^2 * conj (anchorFourierSum p α / p) * χ := by
    unfold sample integrand
    simp only [map_div₀, map_natCast]
    dsimp only [α, χ]
    ring
  have model : centerFactor p q a * transform t =
      (unitMean q a * box t)^2 * conj (unitMean q a * laplace t) * χ := by
    dsimp only [χ, α]
    rw [character_on_arc pos, centerFactor, transform, map_mul]
    ring
  rw [normalized, model, ← sub_mul, norm_mul, show ‖χ‖ = 1 by
    dsimp only [χ]; rw [fourier_apply, Circle.norm_coe], mul_one]
  apply prod.trans_eq
  dsimp only [errorBudget]
  ring

private theorem sample_continuous {p : ℕ} (hp : 0 < p) (q a : ℕ) :
    Continuous (sample p q a) := by
  have ht : Continuous (point p q a) := by unfold point; fun_prop
  exact ((integrand_continuous hp).comp ht).div_const _

private theorem row_pointwise (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : q ∈ Icc 1 (cutoff p)) (cop : p.Coprime q)
    {t : ℝ} (ht : |t| ≤ height p q) :
    (centerSum q p).re * kernel t - ∑ a ∈ numerators q, (sample p q a t).re ≤
      (q.totient : ℝ) * errorBudget p q := by
  have eq : (centerSum q p).re * kernel t =
      ∑ a ∈ numerators q, (centerFactor p q a * transform t).re := by
    rw [← Complex.re_sum, ← sum_mul]
    change _ = (centerSum q p * transform t).re
    rw [centerSum_eval (mem_Icc.mp hq).1 cop, Complex.ofReal_re, Complex.re_ofReal_mul]
    exact congrArg (_ * ·) (signed_transform t).symm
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

private theorem cutoff_range {p : ℕ} (hp : 10^20 ≤ (p : ℝ)) :
    2 ≤ cutoff p ∧ cutoff p < p ∧ 4 * log p < p := by
  let L := log (p : ℝ)
  let C := 1.1 * L^2
  have lo : 46 ≤ L := log_bridge_range hp
  have cTwo : 2 ≤ C := by dsimp [C]; nlinarith only [lo, sq_nonneg (L-1)]
  have c1 : 1 ≤ C := one_le_two.trans cTwo
  have l1 : 1 ≤ 4*L := by linarith
  have c2 := le_mul_of_one_le_right (le_trans zero_le_one c1) c1
  have c3 : 1 ≤ C^2 := by rw [sq]; exact c1.trans c2
  have fit : 4*L*C^2 < p := widths_fit hp
  refine ⟨Nat.le_floor (by simpa using cTwo), ?_, ?_⟩
  · apply Nat.cast_lt.mp (lt_of_le_of_lt (cutoff_le p) _)
    apply lt_of_le_of_lt _ fit
    exact (show C ≤ C^2 by simpa only [sq] using c2).trans (le_mul_of_one_le_left (sq_nonneg C) l1)
  · exact lt_of_le_of_lt (le_mul_of_one_le_right (by linarith : 0 ≤ 4*L) c3) fit

private theorem arc_integral_re {p q : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : 0 < q) (a : ℕ) :
    (∫ α in arc p q a, integrand p α ∂AddCircle.haarAddCircle).re =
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
  have factor (t : ℝ) : integrand p (point p q a t) = (p : ℝ)^3 • sample p q a t := by
    rw [sample, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast]
    field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast pos.ne']
  change ((p : ℝ)⁻¹ • ∫ t in -H..H, integrand p (point p q a t)).re = _
  simp_rw [factor]
  rw [intervalIntegral.integral_smul, smul_smul, Complex.real_smul, Complex.re_ofReal_mul]
  field_simp [pp.ne']

private theorem row_integral_error (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : q ∈ Icc 1 (cutoff p)) (cop : p.Coprime q) :
    (p : ℝ)^2 * denominatorMass (log p) q p -
      (∑ a ∈ numerators q, ∫ α in arc p q a, integrand p α ∂AddCircle.haarAddCircle).re ≤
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
  have modelC := kernel_continuous.const_mul (centerSum q p).re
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
  have summed : (∑ a ∈ numerators q, ∫ α in arc p q a, integrand p α ∂AddCircle.haarAddCircle).re =
      (p : ℝ)^2 * ∫ t in -H..H, S t := by
    rw [Complex.re_sum, show (∫ t in -H..H, S t) = _ from
      intervalIntegral.integral_finsetSum (fun a (_ : a ∈ numerators q) => (cs a).intervalIntegrable ..),
      mul_sum]
    exact sum_congr rfl fun a _ => arc_integral_re hp (mem_Icc.mp hq).1 a
  rw [summed, ← mul_sub]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

theorem major_model_replacement (gm : PrefixGMInput) (grh : PrefixGRH)
    {p : ℕ} (hp : 10^20 ≤ p) (prime : p.Prime) :
    (p : ℝ)^2 * (∑ q ∈ Icc 1 (cutoff p), denominatorMass (log p) q p) -
      (∫ α in majorSet p, integrand p α ∂AddCircle.haarAddCircle).re ≤ 0.35 * (p : ℝ)^2 := by
  have pr : (10 : ℝ)^20 ≤ p := by exact_mod_cast hp
  have rangeP := cutoff_range pr
  have cop (q : ℕ) (hq : q ∈ Icc 1 (cutoff p)) : p.Coprime q :=
    prime.coprime_iff_not_dvd.mpr fun d => (Nat.not_le_of_lt ((mem_Icc.mp hq).2.trans_lt rangeP.2.1))
      (Nat.le_of_dvd (mem_Icc.mp hq).1 d)
  have total := sum_le_sum (fun q (hq : q ∈ Icc 1 (cutoff p)) => row_integral_error gm grh pr hq (cop q hq))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at total
  have budget : 4 * log p * (∑ q ∈ Icc 1 (cutoff p), errorBudget p q) < 0.35 :=
    summed_replacement pr (Nat.le_trans (by decide : 1 ≤ 2) rangeP.1) (cutoff_le p)
  rw [major_integral_split pr, Complex.re_sum, mul_comm (0.35 : ℝ)]
  exact total.trans (mul_le_mul_of_nonneg_left budget.le (sq_nonneg _))

theorem exponential_major_lower_bound (gm : PrefixGMInput) (grh : PrefixGRH)
    {p : ℕ} (hp : 10^20 ≤ p) (prime : p.Prime) :
    0.19 * (p : ℝ)^2 < (∫ α in majorSet p, integrand p α ∂AddCircle.haarAddCircle).re := by
  have pr : (10 : ℝ)^20 ≤ p := by exact_mod_cast hp
  have pos : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) pr
  have rangeP := cutoff_range pr
  have model := major_model_floor prime rangeP.2.1 rangeP.1
    (show 1 ≤ log (p : ℝ) from (by norm_num : (1 : ℝ) ≤ 46).trans (log_bridge_range pr))
  have scaled := mul_lt_mul_of_pos_left model (sq_pos_of_pos pos)
  linarith only [scaled, major_model_replacement gm grh hp prime]

theorem rank_from_exponential_minor (gm : PrefixGMInput) (grh : DirichletLNonvanishingRightOfHalf)
    (table : ShortGapPairTable 1700000000000 50000)
    (minor : ∀ p : ℕ, 10^20 < p → p.Prime → ∀ α ∉ majorSet p,
      ‖anchorFourierSum p α‖ ≤ 0.18*p/log p) : ∀ m : ℕ, 5 ≤ m → rankGoal m :=
  rank_from_model_replacement grh table (fun _ hp prime => major_model_replacement gm grh hp.le prime) minor

end
end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.SignedBridge

theorem rank_from_finite_and_minor (grh : DirichletLNonvanishingRightOfHalf)
    (table : ShortGapPairTable 1700000000000 50000)
    (minor : ∀ p : ℕ, 10^20 < p → p.Prime → ∀ α ∉ majorSet p,
      ‖anchorFourierSum p α‖ ≤ 0.18*p/Real.log p) : ∀ m : ℕ, 5 ≤ m → rankGoal m :=
  rank_from_exponential_minor Conjectures.Goldbach.GmUnsmoothPsiAp grh table minor

end PrimeRelations.SignedBridge
end
