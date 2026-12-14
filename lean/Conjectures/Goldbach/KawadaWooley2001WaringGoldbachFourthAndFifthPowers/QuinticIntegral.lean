import Mathlib

/- Real-side singular integral from Kawada and Wooley, §7, equations (7.24)–(7.29).
The parameter Q lists the remaining twenty scales after eliminating the first variable. -/
namespace KawadaQuinticIntegral
open MeasureTheory Set Finset
noncomputable section

abbrev Point := Fin 20 → ℝ

def residual (n : ℝ) (x : Point) : ℝ := n - ∑ i, x i

def weight (t : ℝ) : ℝ := (t ^ (4 / 5 : ℝ) * Real.log t)⁻¹

def region (P n : ℝ) (Q : Point) : Set Point :=
  Icc (fun i => Q i ^ 5) (fun i => (2 * Q i) ^ 5) ∩
    residual n ⁻¹' Icc (P^5) ((2*P)^5)

def kernel (n : ℝ) (x : Point) : ℝ := weight (residual n x) * ∏ i, weight (x i)

def physicalIntegral (P n : ℝ) (Q : Point) : ℝ := ∫ x in region P n Q, kernel n x

lemma weight_pos {x : ℝ} (hx : 1 < x) : 0 < weight x := by
  exact inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hx))

lemma weight_anti {x y : ℝ} (hx : 1 < x) (h : x ≤ y) : weight y ≤ weight x := by
  apply inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) _) (Real.log_pos hx))
  exact mul_le_mul (Real.rpow_le_rpow (by linarith) h (by norm_num))
    (Real.log_le_log (by linarith) h) (Real.log_pos hx).le (Real.rpow_nonneg (by linarith) _)

lemma weight_cont {x : ℝ} (hx : 1 < x) : ContinuousAt weight x := by
  have hx0 : 0 < x := by linarith
  apply ContinuousAt.inv₀
  · exact (continuousAt_id.rpow_const (Or.inl hx0.ne')).mul (Real.continuousAt_log hx0.ne')
  · exact (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.log_pos hx)).ne'

private lemma residual_cont (n : ℝ) : Continuous (residual n) := by
  unfold residual
  fun_prop

/-- Quantitative box lower bound for the integral on the right of (5.20).
The endpoint assumptions guarantee that the subbox [Q_i^5,2 Q_i^5] lies inside (5.21). -/
theorem physicalIntegral_lower_bound {P n : ℝ} (Q : Point)
    (hP : 1 < P) (hQ : ∀ i, 1 < Q i)
    (hlo : P^5 + 2 * (∑ i, Q i ^ 5) ≤ n)
    (hhi : n ≤ (2*P)^5 + ∑ i, Q i ^ 5) :
    weight ((2*P)^5) * (∏ i, weight ((2*Q i)^5)) * (∏ i, Q i^5) ≤
      physicalIntegral P n Q := by
  let box : Set Point := Icc (fun i => Q i ^ 5) (fun i => 2 * Q i ^ 5)
  have hPl : 1 < P^5 := one_lt_pow₀ hP (by decide)
  have hQl (i : Fin 20) : 1 < Q i ^ 5 := one_lt_pow₀ (hQ i) (by decide)
  have hbnd (i : Fin 20) : 2 * Q i ^ 5 ≤ (2*Q i)^5 := by
    rw [mul_pow]
    nlinarith only [(zero_lt_one.trans (hQl i)).le]
  have hsub : box ⊆ region P n Q := by
    intro x hx
    have hl : ∑ i, Q i ^ 5 ≤ ∑ i, x i := sum_le_sum fun i _ => hx.1 i
    have hu : ∑ i, x i ≤ 2 * ∑ i, Q i ^ 5 := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => hx.2 i
    refine ⟨⟨hx.1, fun i => (hx.2 i).trans (hbnd i)⟩, ?_⟩
    change P^5 ≤ n - ∑ i, x i ∧ n - ∑ i, x i ≤ (2*P)^5
    constructor <;> linarith
  have hcompact : IsCompact (region P n Q) :=
    isCompact_Icc.inter_right (isClosed_Icc.preimage (residual_cont n))
  have hkpos (x : Point) (hx : x ∈ region P n Q) : 0 < kernel n x :=
    mul_pos (weight_pos (hPl.trans_le hx.2.1))
      (prod_pos fun i _ => weight_pos ((hQl i).trans_le (hx.1.1 i)))
  have hkint : IntegrableOn (kernel n) (region P n Q) := by
    apply ContinuousOn.integrableOn_compact hcompact
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hc (i : Fin 20) : ContinuousAt (fun y : Point => weight (y i)) x :=
      ContinuousAt.comp (f := fun y : Point => y i)
        (weight_cont ((hQl i).trans_le (hx.1.1 i))) (continuous_apply i).continuousAt
    unfold kernel
    exact ((weight_cont (hPl.trans_le hx.2.1)).comp (residual_cont n).continuousAt).mul
      (by fun_prop)
  have hkmin (x : Point) (hx : x ∈ box) :
      weight ((2*P)^5) * (∏ i, weight ((2*Q i)^5)) ≤ kernel n x := by
    have hxD := hsub hx
    apply mul_le_mul (weight_anti (hPl.trans_le hxD.2.1) hxD.2.2)
    · exact prod_le_prod₀ (fun i _ =>
          (weight_pos ((hQl i).trans_le ((hx.1 i).trans (hxD.1.2 i)))).le)
        (fun i _ => weight_anti ((hQl i).trans_le (hx.1 i)) (hxD.1.2 i))
    · exact prod_nonneg fun i _ =>
        (weight_pos ((hQl i).trans_le ((hx.1 i).trans (hxD.1.2 i)))).le
    · exact (weight_pos (hPl.trans_le hxD.2.1)).le
  have hboxvol : volume.real box = (∏ i, Q i ^ 5) := by
    rw [Measure.real, show (volume box).toReal = ∏ i, (2 * Q i^5 - Q i^5) from
      Real.volume_Icc_pi_toReal (fun i => by dsimp; linarith [hQl i])]
    simp only [two_mul, add_sub_cancel_left]
  rw [← hboxvol]
  refine (setIntegral_ge_of_const_le_real measurableSet_Icc isCompact_Icc.measure_ne_top
    hkmin (hkint.mono_set hsub)).trans ?_
  apply setIntegral_mono_set hkint _ (Filter.Eventually.of_forall hsub)
  exact (ae_restrict_mem hcompact.measurableSet).mono fun x hx => (hkpos x hx).le

private lemma endpoint_weight (Q : ℝ) (hQ : 1 < Q) :
    weight ((2*Q)^5) = (80 * Q^4 * Real.log (2*Q))⁻¹ := by
  have hp : (0:ℝ) ≤ 2*Q := by linarith
  have hpow : ((2*Q)^5 : ℝ) ^ (4/5 : ℝ) = (2*Q)^4 := by
    rw [← Real.rpow_natCast_mul hp]
    norm_num
  unfold weight
  rw [hpow, Real.log_pow]
  apply congrArg Inv.inv
  push_cast
  ring

/-- A uniform lower estimate with the full scale and the twenty-one logarithmic weights. -/
theorem physicalIntegral_scale_bound {P n : ℝ} (Q : Point)
    (hP : 1 < P) (hQ : ∀ i, 1 < Q i)
    (hlo : P^5 + 2 * (∑ i, Q i ^ 5) ≤ n)
    (hhi : n ≤ (2*P)^5 + ∑ i, Q i ^ 5) :
    (80 * P^4 * Real.log (2*P))⁻¹ * (∏ i, Q i / (80 * Real.log (2*Q i))) ≤
      physicalIntegral P n Q := by
  refine le_trans (le_of_eq ?_) (physicalIntegral_lower_bound Q hP hQ hlo hhi)
  rw [endpoint_weight P hP, mul_assoc _ (∏ i, weight ((2*Q i)^5)) _, ← prod_mul_distrib]
  apply congrArg ((80 * P^4 * Real.log (2*P))⁻¹ * ·)
  refine prod_congr rfl fun i _ => ?_
  rw [endpoint_weight _ (hQ i)]
  have h1 : Q i ≠ 0 := by linarith [hQ i]
  have h2 := (Real.log_pos (by linarith [hQ i] : 1 < 2*Q i)).ne'
  field_simp


/-- The nine scales of (6.1)–(6.3), with the indexing used by the sieve. -/
def rangeExponent (j : ℕ) : ℝ :=
  if j ≤ 6 then (33/40:ℝ)^(j-1)
  else if j=7 then (33/40:ℝ)^5*(136/163)
  else if j=8 then (33/40:ℝ)^5*(576/815)
  else (33/40:ℝ)^5*(512/815)

def rangeSize (P : ℝ) (j : ℕ) : ℝ := P ^ rangeExponent j

/-- The twenty prime variables of (7.2), paired in ranges 1–8 with a final
group of four. The additional sifted variable has scale P. -/
def rangeIndex (i : Fin 20) : ℕ := min (i.val/2+1) 9

def scales (P : ℝ) (i : Fin 20) : ℝ := rangeSize P (rangeIndex i)

theorem exponent_bounds (i : Fin 20) :
    1/5 ≤ rangeExponent (rangeIndex i) ∧ rangeExponent (rangeIndex i) ≤ 1 := by
  fin_cases i <;> norm_num [rangeExponent,rangeIndex]

theorem scales_gt {P : ℝ} (hP : 1 < P) (i : Fin 20) :
    1 < scales P i := Real.one_lt_rpow hP (by linarith only [(exponent_bounds i).1])

theorem sieve_scale_bounds {P : ℝ} (hP : 32 ≤ P) (i : Fin 20) :
    2 ≤ scales P i ∧ scales P i ≤ P := by
  have hp : 1 ≤ P := by linarith
  obtain ⟨hl,hu⟩ := exponent_bounds i
  constructor
  · calc (2:ℝ) = ((2:ℝ)^5)^(1/5:ℝ) := by
           rw [←Real.rpow_natCast_mul (by norm_num)]; norm_num
         _ ≤ P^(1/5:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp hl
  · exact Real.rpow_le_self_of_one_le hp hu

theorem first_scales (P : ℝ) : scales P 0=P ∧ scales P 1=P := by
  norm_num [scales,rangeSize,rangeExponent,rangeIndex]

/-- Lower bound at the paper's target n=(2P)^5, retaining every dyadic logarithm. -/
theorem diminishing_ranges_lower_bound {P : ℝ} (hP : 16 ≤ P) :
    (80 * P^4 * Real.log (2*P))⁻¹ *
      (∏ i, scales P i / (80 * Real.log (2*scales P i))) ≤
    physicalIntegral P ((2*P)^5) (scales P) := by
  have hp1 : 1 < P := by linarith
  have hp0 : 0 < P := by linarith
  apply physicalIntegral_scale_bound _ hp1 (scales_gt hp1)
  · have hpart (i : Fin 20) : (scales P i)^5 ≤
          (if i.val < 2 then 1 else (1/2:ℝ))*P^5 := by
      by_cases hi : i.val < 2
      · obtain hi'|hi' : i=0 ∨ i=1 := by apply Or.imp (Fin.ext ·) (Fin.ext ·); omega
        all_goals subst i; simp [first_scales,scales,rangeSize,rangeExponent,rangeIndex]
      rw [if_neg hi]
      have he : rangeExponent (rangeIndex i) ≤ 33/40 := by
        fin_cases i <;> norm_num [rangeExponent,rangeIndex] at *
      have htwo : (2:ℝ) ≤ P^(7/8:ℝ) := by
        have hs : (2:ℝ) ≤ Real.sqrt P := (Real.le_sqrt (by norm_num) hp0.le).mpr (by linarith)
        rw [Real.sqrt_eq_rpow] at hs
        exact hs.trans (Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num))
      have hy : (scales P i)^5*2 ≤ P^5 := by
        calc _ ≤ (scales P i)^5*P^(7/8:ℝ) := mul_le_mul_of_nonneg_left htwo (pow_nonneg (zero_lt_one.trans (scales_gt hp1 i)).le 5)
             _ = P^(rangeExponent (rangeIndex i)*5+7/8) := by
               rw [scales,rangeSize,←Real.rpow_mul_natCast hp0.le,←Real.rpow_add hp0]; norm_num
             _ ≤ P^(5:ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
             _ = _ := by norm_num
      linarith
    have hs := sum_le_sum (s := univ) (fun i _ => hpart i)
    rw [←sum_mul] at hs
    have hn : (∑ i : Fin 20, if i.val < 2 then 1 else (1/2:ℝ))=11 := by
      norm_num [Fin.sum_univ_succ]
    rw [hn] at hs
    rw [mul_pow]
    nlinarith only [hs,pow_nonneg hp0.le 5]
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ => pow_nonneg (zero_lt_one.trans (scales_gt hp1 i)).le _)

end
end KawadaQuinticIntegral
