import Conjectures.TwinPrimes.ChenAllRangeGrh.Core1G

namespace SwitchedSpectralCoreProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Topology
theorem triple_family_primitive_conductor_bound
    {x d r : ℕ} [NeZero d] [NeZero r] (hx : 1 < x) (hd_odd : Odd d) (hd_sq : Squarefree d)
    (hrd : r ∣ d) (hr1 : 1 < r) {b : ℝ} (hb : 2 / 3 ≤ b)
    (Q_set : Finset ℕ) (c1 : ℕ → ℝ) (hc0 : ∀ q ∈ Q_set, 0 ≤ c1 q) (hc1 : ∀ q ∈ Q_set, c1 q ≤ 1)
    {qLo qHi Hq : ℝ} (hq_width : qLo ≤ qHi)
    (hQ_odd : ∀ q ∈ Q_set, Odd q ∧ qLo ≤ (q : ℝ) ∧ (q : ℝ) ≤ qHi ∧ q.Coprime r)
    (hQ_pos : ∀ q ∈ Q_set, 0 < q)
    (hHq : ∑ q ∈ Q_set, (1 / (q : ℝ)) ≤ Hq)
    {lo2 a2 b2 hi2 lo3 a3 b3 hi3 : ℝ}
    (h2_1 : lo2 < a2) (h2_2 : a2 ≤ b2) (h2_3 : b2 < hi2)
    (h3_1 : lo3 < a3) (h3_2 : a3 ≤ b3) (h3_3 : b3 < hi3)
    {A2 B2 A3 B3 : ℝ} (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2) (hA3 : 0 ≤ A3) (hB3 : 0 ≤ B3)
    (hBd2 : ∀ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r, ∀ t : ℝ,
      ‖smoothPurePrimeSum lo2 a2 b2 hi2 t (ChenSections.TailConductor.induce r d ξ)‖ ≤
        A2 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B2)
    (hBd3 : ∀ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r, ∀ t : ℝ,
      ‖smoothPurePrimeSum lo3 a3 b3 hi3 t (ChenSections.TailConductor.induce r d ξ)‖ ≤
        A3 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B3)
    {M0 M1 M2 : ℝ}
    (hM0 : ∫ t : ℝ, ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ ≤ M0)
    (hM1 : ∫ t : ℝ, Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2) ≤ M1)
    (hM2 : ∫ t : ℝ, (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2) ≤ M2) :
    let fam := ChenSections.PrimitiveCharacters.primitiveFamily r
    let P2 := (Finset.Icc 2 ⌊Real.exp hi2⌋₊).filter Nat.Prime
    let P3 := (Finset.Icc 2 ⌊Real.exp hi3⌋₊).filter Nat.Prime
    let tripleChar := fun (ξ : DirichletCharacter ℂ r) =>
      let χ := ChenSections.TailConductor.induce r d ξ
      ∑ q ∈ Q_set, ∑ p2 ∈ P2, ∑ p3 ∈ P3,
        (((c1 q * trapW lo2 a2 b2 hi2 (Real.log (p2 : ℝ)) * trapW lo3 a3 b3 hi3 (Real.log (p3 : ℝ)) *
            ChenMidRange.profile x b (q * p2 * p3)) : ℝ) : ℂ) *
          (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d))
    let qFac := ChenSections.SharedWindows.density r * Real.sqrt Hq +
      Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) *
        Real.sqrt (Hq * (qHi - qLo) / 2)
    let C2 := A2 * Real.log (r : ℝ) + B2
    let C3 := A3 * Real.log (r : ℝ) + B3
    ‖∑ ξ ∈ fam, tripleChar ξ‖ ≤
      (Real.log (x : ℝ) * Real.sqrt (x : ℝ) / (2 * Real.pi)) * (r.totient : ℝ) * qFac *
        (M0 * (C2 * C3) + M1 * (A2 * C3 + C2 * A3) + M2 * (A2 * A3)) := by
  classical
  intro fam P2 P3 tripleChar qFac C2 C3
  have hr_odd : Odd r := hd_odd.of_dvd_nat hrd
  have hr_sq : Squarefree r := hd_sq.squarefree_of_dvd hrd
  have hx0 : 0 < x := by omega
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  let Qfn : DirichletCharacter ℂ r → ℝ → ℂ := fun ξ t =>
    let χ := ChenSections.TailConductor.induce r d ξ
    ∑ q ∈ Q_set, ((c1 q : ℝ) : ℂ) * χ (q : ZMod d) * (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
  have hQfn_ind : ∀ ξ ∈ fam, ∀ t : ℝ,
      Qfn ξ t = ∑ q ∈ Q_set.filter (fun q => q.Coprime d),
        ((c1 q : ℝ) : ℂ) * ξ (q : ZMod r) * (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) := fun ξ _ t => by
    dsimp [Qfn]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hcd : q.Coprime d
    · rw [ite_eq_left hcd, induce_apply_of_coprime_nat hrd ξ q hcd]
    · rw [ite_eq_right hcd]
      have hnu : ¬ IsUnit ((q : ℕ) : ZMod d) := fun hu => hcd ((ZMod.isUnit_iff_coprime q d).mp hu)
      rw [MulChar.map_nonunit _ hnu, mul_zero, zero_mul]
  let integrand : DirichletCharacter ℂ r → ℝ → ℂ := fun ξ t =>
    let χ := ChenSections.TailConductor.induce r d ξ
    star (χ (2 : ZMod d)) * ((x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
      Qfn ξ t * smoothPurePrimeSum lo2 a2 b2 hi2 t χ * smoothPurePrimeSum lo3 a3 b3 hi3 t χ *
      profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hcont_K : Continuous (fun t : ℝ => profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    unfold profileKernel
    have hs : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hne1 : ∀ t : ℝ, ((1 / 2 : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := fun t =>
      Complex.ne_zero_of_re_pos (by simp; norm_num)
    have hne2 : ∀ t : ℝ, ((1 / 2 : ℂ) + (t : ℂ) * I) + 2 ≠ 0 := fun t =>
      Complex.ne_zero_of_re_pos (by simp; norm_num)
    exact (((hs.add continuous_const).mul (hs.add continuous_const)).inv₀
      fun t => mul_ne_zero (hne1 t) (hne2 t)).mul
      (continuous_const.sub ((((hs.add continuous_const).inv₀ hne1).add
        ((hs.add continuous_const).inv₀ hne2)).div_const _))
  have hK_bd : ∀ t : ℝ, ‖profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ :=
    norm_profileKernel_le hb
  have hbase_int : Integrable (fun t : ℝ => ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹) := by
    have h0 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := by
      simpa [add_comm] using integrable_inv_one_add_sq
    have h1 := (h0.comp_div (show (193 / 100 : ℝ) ≠ 0 by norm_num)).const_mul ((193 / 100 : ℝ) ^ 2)⁻¹
    refine h1.congr (ae_of_all _ fun t => ?_); field_simp
  have htriple_eq : ∀ ξ ∈ fam,
      tripleChar ξ = ((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, integrand ξ t := fun ξ _ =>
    tripleChar_eq_integral hx hb (ChenSections.TailConductor.induce r d ξ) Q_set c1 hQ_pos
  have hint_ξ : ∀ ξ ∈ fam, Integrable (integrand ξ) := fun ξ hξ => by
    have hcont_ξ : Continuous (integrand ξ) := by
      have hcp_cont : ∀ n : ℕ, 0 < n → Continuous (fun t : ℝ => (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) := fun n hn => by
        have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        simp_rw [Complex.cpow_def_of_ne_zero hne]
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)))
      have hc_x : Continuous (fun t : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
        have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
        simp_rw [Complex.cpow_def_of_ne_zero hne]
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      have hc_Q : Continuous (Qfn ξ) :=
        continuous_finset_sum_local Q_set _ fun q hq =>
          (continuous_const.mul (hcp_cont q (hQ_pos q hq)))
      have hc_P : ∀ (lo a b hi : ℝ), Continuous (fun t : ℝ =>
          smoothPurePrimeSum lo a b hi t (ChenSections.TailConductor.induce r d ξ)) := fun lo a b hi =>
        continuous_finset_sum_local _ _ fun n hn => by
          by_cases hp : n.Prime
          · simp only [hp, ↓reduceIte]
            exact continuous_const.mul (hcp_cont n hp.pos)
          · simp only [hp, ↓reduceIte]; exact continuous_const
      exact ((((continuous_const.mul hc_x).mul hc_Q).mul (hc_P _ _ _ _)).mul (hc_P _ _ _ _)).mul hcont_K
    have hdom : ∀ t : ℝ, ‖integrand ξ t‖ ≤
        (Real.sqrt (x : ℝ) * (∑ q ∈ Q_set, 1) * (∑ _p ∈ P2, 1) * (∑ _p ∈ P3, 1)) *
          ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ := fun t => by
      dsimp [integrand]
      have hx_norm : ‖(x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (x : ℝ) := by
        rw [show (x : ℂ) = ((x : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hxR]
        have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
        rw [hre, ← Real.sqrt_eq_rpow]
      have h2_norm : ‖star (ChenSections.TailConductor.induce r d ξ (2 : ZMod d))‖ ≤ 1 := by
        rw [norm_star]; exact (ChenSections.TailConductor.induce r d ξ).norm_le_one _
      have hQ_triv : ‖Qfn ξ t‖ ≤ ∑ _q ∈ Q_set, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hQ_pos q hq
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 q hq),
          show (q : ℂ) = ((q : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hqR]
        have hre : (-(1 / 2 : ℂ) - (t : ℂ) * I).re = -(1 / 2 : ℝ) := by simp
        rw [hre, Real.rpow_neg hqR.le, ← Real.sqrt_eq_rpow]
        have hsq1 : (Real.sqrt (q : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hQ_pos q hq))
        calc c1 q * ‖ChenSections.TailConductor.induce r d ξ (q : ZMod d)‖ * (Real.sqrt (q : ℝ))⁻¹
            ≤ 1 * 1 * 1 := by gcongr; exact hc1 q hq; exact (ChenSections.TailConductor.induce r d ξ).norm_le_one _
          _ = 1 := by ring
      have hP_triv : ∀ (lo a b hi : ℝ) (h1' : lo < a) (h2' : a ≤ b) (h3' : b < hi),
          ‖smoothPurePrimeSum lo a b hi t (ChenSections.TailConductor.induce r d ξ)‖ ≤
            ∑ _p ∈ (Finset.Icc 2 ⌊Real.exp hi⌋₊).filter Nat.Prime, (1 : ℝ) := fun lo a b hi h1' h2' h3' => by
        unfold smoothPurePrimeSum
        rw [← Finset.sum_filter]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hpr := (Finset.mem_filter.mp hp).2
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (trapW_nonneg h1' h2' h3' _),
          show (p : ℂ) = ((p : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
        have hre : (-(1 / 2 : ℂ) - (t : ℂ) * I).re = -(1 / 2 : ℝ) := by simp
        rw [hre, Real.rpow_neg hpR.le, ← Real.sqrt_eq_rpow]
        have hsq1 : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hpr.pos))
        have hχ1 : ‖ChenSections.TailConductor.induce r d ξ (p : ZMod d)‖ ≤ 1 :=
          (ChenSections.TailConductor.induce r d ξ).norm_le_one _
        have htr0 : 0 ≤ trapW lo a b hi (Real.log (p : ℝ)) := trapW_nonneg h1' h2' h3' _
        have htr1 : trapW lo a b hi (Real.log (p : ℝ)) ≤ 1 := trapW_le_one h1' h2' h3' _
        have hsq0 : 0 ≤ (Real.sqrt (p : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
        have h12 : ‖ChenSections.TailConductor.induce r d ξ (p : ZMod d)‖ *
            trapW lo a b hi (Real.log (p : ℝ)) ≤ 1 := by nlinarith [norm_nonneg (ChenSections.TailConductor.induce r d ξ (p : ZMod d))]
        nlinarith [mul_nonneg (norm_nonneg (ChenSections.TailConductor.induce r d ξ (p : ZMod d))) htr0]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hx_norm]
      have hK := hK_bd t
      have hP2t := hP_triv lo2 a2 b2 hi2 h2_1 h2_2 h2_3
      have hP3t := hP_triv lo3 a3 b3 hi3 h3_1 h3_2 h3_3
      calc ‖star (ChenSections.TailConductor.induce r d ξ (2 : ZMod d))‖ * Real.sqrt (x : ℝ) *
            ‖Qfn ξ t‖ * ‖smoothPurePrimeSum lo2 a2 b2 hi2 t (ChenSections.TailConductor.induce r d ξ)‖ *
            ‖smoothPurePrimeSum lo3 a3 b3 hi3 t (ChenSections.TailConductor.induce r d ξ)‖ *
            ‖profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * Real.sqrt (x : ℝ) * (∑ _q ∈ Q_set, (1 : ℝ)) * (∑ _p ∈ P2, (1 : ℝ)) *
            (∑ _p ∈ P3, (1 : ℝ)) * ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ := by gcongr
        _ = _ := by ring
    exact (hbase_int.const_mul _).mono' hcont_ξ.aestronglyMeasurable (ae_of_all _ hdom)
  rw [Finset.sum_congr rfl htriple_eq, ← Finset.mul_sum, ← integral_finset_sum_local fam integrand hint_ξ,
    norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hlogx_nn,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_natCast_nonneg r
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC3_nn : 0 ≤ C3 := by dsimp [C3]; positivity
  have hqFac_nn : 0 ≤ qFac := by
    dsimp [qFac]
    have hd_nn : 0 ≤ ChenSections.SharedWindows.density r := by
      unfold ChenSections.SharedWindows.density
      refine Finset.prod_nonneg fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hodd_p := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have hp3 : (3 : ℝ) ≤ p := by obtain ⟨k, hk⟩ := hodd_p; have := hpr.two_le; exact_mod_cast (by omega : 3 ≤ p)
      exact div_nonneg (by linarith) (by linarith)
    positivity
  have hQ_l1_t : ∀ t : ℝ, ∑ ξ ∈ fam, ‖Qfn ξ t‖ ≤ (r.totient : ℝ) * qFac := fun t => by
    set Q_cop := Q_set.filter (fun q => q.Coprime d)
    have heq_Q : ∀ ξ ∈ fam, ‖Qfn ξ t‖ =
        ‖∑ q ∈ Q_cop, ((c1 q : ℝ) : ℂ) * ξ (q : ZMod r) * (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ := fun ξ hξ => by
      rw [hQfn_ind ξ hξ t]
    rw [Finset.sum_congr rfl heq_Q]
    exact primitive_Q_l1_weighted hr_odd hr_sq Q_cop c1
      (fun q hq => hc0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hc1 q (Finset.mem_filter.mp hq).1)
      hq_width
      (fun q hq => hQ_odd q (Finset.mem_filter.mp hq).1)
      (fun q hq => hQ_pos q (Finset.mem_filter.mp hq).1)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hHq)
      t
  have hpt_t : ∀ t : ℝ, ‖∑ ξ ∈ fam, integrand ξ t‖ ≤
      (Real.sqrt (x : ℝ) * (r.totient : ℝ) * qFac) *
        ((C2 * C3) * ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ +
         (A2 * C3 + C2 * A3) * (Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) +
         (A2 * A3) * ((Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2))) := fun t => by
    refine (norm_sum_le _ _).trans ?_
    have hterm_t : ∀ ξ ∈ fam, ‖integrand ξ t‖ ≤
        Real.sqrt (x : ℝ) * ‖Qfn ξ t‖ *
          ((A2 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B2) *
           (A3 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B3)) *
          ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ := fun ξ hξ => by
      dsimp [integrand]
      have hx_norm : ‖(x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (x : ℝ) := by
        rw [show (x : ℂ) = ((x : ℝ) : ℂ) by rfl, Complex.norm_cpow_eq_rpow_re_of_pos hxR]
        have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
        rw [hre, ← Real.sqrt_eq_rpow]
      have h2_norm : ‖star (ChenSections.TailConductor.induce r d ξ (2 : ZMod d))‖ ≤ 1 := by
        rw [norm_star]; exact (ChenSections.TailConductor.induce r d ξ).norm_le_one _
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hx_norm]
      have h2 := hBd2 ξ hξ t
      have h3 := hBd3 ξ hξ t
      have hK := hK_bd t
      have hlt_nn : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have h2_nn : 0 ≤ A2 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B2 := by positivity
      have h3_nn : 0 ≤ A3 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B3 := by positivity
      calc ‖star (ChenSections.TailConductor.induce r d ξ (2 : ZMod d))‖ * Real.sqrt (x : ℝ) *
            ‖Qfn ξ t‖ * ‖smoothPurePrimeSum lo2 a2 b2 hi2 t (ChenSections.TailConductor.induce r d ξ)‖ *
            ‖smoothPurePrimeSum lo3 a3 b3 hi3 t (ChenSections.TailConductor.induce r d ξ)‖ *
            ‖profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * Real.sqrt (x : ℝ) * ‖Qfn ξ t‖ *
            (A2 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B2) *
            (A3 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B3) *
            ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm_t).trans ?_
    have hfactor : ∑ ξ ∈ fam, Real.sqrt (x : ℝ) * ‖Qfn ξ t‖ *
          ((A2 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B2) *
           (A3 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B3)) *
          ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ =
        (∑ ξ ∈ fam, ‖Qfn ξ t‖) *
          (Real.sqrt (x : ℝ) *
            ((A2 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B2) *
             (A3 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B3)) *
            ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfactor]
    have hpoly_nn : 0 ≤ Real.sqrt (x : ℝ) *
        ((A2 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B2) *
         (A3 * (Real.log (r : ℝ) + Real.log (4 + |t|)) + B3)) *
        ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ := by
      have ht_nn : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      positivity
    refine (mul_le_mul_of_nonneg_right (hQ_l1_t t) hpoly_nn).trans_eq ?_
    dsimp [C2, C3]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hM1_int : Integrable (fun t : ℝ => Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) :=
    integrable_log_div_193_sq
  have hM2_int : Integrable (fun t : ℝ => (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) :=
    integrable_log_sq_div_193_sq
  have h0_int : Integrable (fun t : ℝ => (C2 * C3) * ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹) :=
    hbase_int.const_mul (C2 * C3)
  have h1_int : Integrable (fun t : ℝ => (A2 * C3 + C2 * A3) * (Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2))) :=
    hM1_int.const_mul (A2 * C3 + C2 * A3)
  have h2_int : Integrable (fun t : ℝ => (A2 * A3) * ((Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2))) :=
    hM2_int.const_mul (A2 * A3)
  have h12_int : Integrable (fun t : ℝ =>
      (C2 * C3) * ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ +
      (A2 * C3 + C2 * A3) * (Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2))) :=
    h0_int.add h1_int
  have hrhs_int : Integrable (fun t : ℝ =>
      (Real.sqrt (x : ℝ) * (r.totient : ℝ) * qFac) *
        ((C2 * C3) * ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ +
         (A2 * C3 + C2 * A3) * (Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) +
         (A2 * A3) * ((Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2)))) :=
    (h12_int.add h2_int).const_mul _
  have hint_norm : ‖∫ t : ℝ, ∑ ξ ∈ fam, integrand ξ t‖ ≤
      (Real.sqrt (x : ℝ) * (r.totient : ℝ) * qFac) *
        (M0 * (C2 * C3) + M1 * (A2 * C3 + C2 * A3) + M2 * (A2 * A3)) := by
    have h1 := (norm_integral_le_integral_norm _).trans
      (integral_mono ((integrable_finset_sum_local fam integrand hint_ξ).norm) hrhs_int hpt_t)
    refine h1.trans ?_
    rw [integral_const_mul,
      integral_add h12_int h2_int,
      integral_add h0_int h1_int,
      integral_const_mul, integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h0' := mul_le_mul_of_nonneg_left hM0 (mul_nonneg hC2_nn hC3_nn)
    have h1' := mul_le_mul_of_nonneg_left hM1 (add_nonneg (mul_nonneg hA2 hC3_nn) (mul_nonneg hC2_nn hA3))
    have h2' := mul_le_mul_of_nonneg_left hM2 (mul_nonneg hA2 hA3)
    have hsum := add_le_add (add_le_add h0' h1') h2'
    refine hsum.trans_eq ?_; ring
  have hfinal := mul_le_mul_of_nonneg_left hint_norm (div_nonneg hlogx_nn (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  refine hfinal.trans_eq ?_; ring
end SwitchedSpectralCoreProto
namespace SwitchedSourceAndSieveProto
open Real Complex Finset MeasureTheory Set Filter
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
noncomputable def trapW (lo a b hi v : ℝ) : ℝ :=
  if v ≤ lo then 0
  else if v ≤ a then (v - lo) / (a - lo)
  else if v ≤ b then 1
  else if v ≤ hi then (hi - v) / (hi - b)
  else 0
theorem trapW_nonneg {lo a b hi : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (h3 : b < hi) (v : ℝ) :
    0 ≤ trapW lo a b hi v := by
  unfold trapW
  split_ifs with c1 c2 c3 c4
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · norm_num
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl
theorem trapW_le_one {lo a b hi : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (h3 : b < hi) (v : ℝ) :
    trapW lo a b hi v ≤ 1 := by
  unfold trapW
  split_ifs with c1 c2 c3 c4
  · norm_num
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact le_rfl
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · norm_num
theorem trapW_eq_one_of_mem {lo a b hi v : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (_h3 : b < hi)
    (hv1 : a ≤ v) (hv2 : v ≤ b) : trapW lo a b hi v = 1 := by
  unfold trapW
  have hc1 : ¬ v ≤ lo := by linarith
  rw [ite_eq_right hc1]
  by_cases hc2 : v ≤ a
  · have heq : v = a := le_antisymm hc2 hv1
    subst heq; rw [ite_eq_left le_rfl]; exact div_self (by linarith)
  · rw [ite_eq_right hc2, ite_eq_left hv2]
theorem trapW_eq_zero_of_le {lo a b hi v : ℝ} (hv : v ≤ lo) : trapW lo a b hi v = 0 := by
  unfold trapW; rw [ite_eq_left hv]
theorem complementary_trapW_add {yl Delta M W large U v : ℝ}
    (hD : 0 < Delta) (hW : 0 < W) (_hU : 0 < U)
    (h1 : yl ≤ M) (_h2 : M + W ≤ large) (hv1 : yl ≤ v) (hv2 : v ≤ large) :
    trapW (yl - Delta) yl M (M + W) v + trapW M (M + W) large (large + U) v = 1 := by
  by_cases hvm : v ≤ M
  · rw [trapW_eq_one_of_mem (by linarith) h1 (by linarith) hv1 hvm, trapW_eq_zero_of_le hvm, add_zero]
  · have hvm' : M < v := lt_of_not_ge hvm
    by_cases hvW : v ≤ M + W
    · unfold trapW
      have hc1 : ¬ v ≤ yl - Delta := by linarith
      have hc2 : ¬ v ≤ yl := by linarith
      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hvm, ite_eq_left hvW,
        ite_eq_right hvm, ite_eq_left hvW]
      field_simp [hW.ne']; ring
    · unfold trapW
      have hc1 : ¬ v ≤ yl - Delta := by linarith
      have hc2 : ¬ v ≤ yl := by linarith
      rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hvm, ite_eq_right hvW,
        ite_eq_right hvm, ite_eq_right hvW, ite_eq_left hv2, zero_add]
theorem pair_complementary_trapW {yl Delta M W large U v2 v3 : ℝ}
    (hD : 0 < Delta) (hW : 0 < W) (hU : 0 < U)
    (h1 : yl ≤ M) (h2 : M + W ≤ large)
    (hv23 : v2 < v3) (hy2 : yl ≤ v2) (hsum : v2 + v3 ≤ 2 * M) (hhi3 : v3 ≤ large) :
    let phi := trapW (yl - Delta) yl M (M + W)
    let psi := trapW M (M + W) large (large + U)
    (1 / 2 : ℝ) = (1 / 4 : ℝ) * (phi v2 * phi v3 + phi v3 * phi v2) +
                  (1 / 2 : ℝ) * (phi v2 * psi v3 + phi v3 * psi v2) := by
  intro phi psi
  have hv2M : v2 ≤ M := by linarith
  have hphi2 : phi v2 = 1 := trapW_eq_one_of_mem (by linarith) h1 (by linarith) hy2 hv2M
  have hpsi2 : psi v2 = 0 := trapW_eq_zero_of_le hv2M
  have hcomp3 : phi v3 + psi v3 = 1 := complementary_trapW_add hD hW hU h1 h2 (by linarith) hhi3
  rw [hphi2, hpsi2]; linarith
theorem triple_complementary_trapW {yl Delta M W large U v1 v2 v3 : ℝ}
    (hD : 0 < Delta) (hW : 0 < W) (hU : 0 < U)
    (h1 : yl ≤ M) (h2 : M + W ≤ large)
    (h12 : v1 < v2) (h23 : v2 < v3) (hy1 : yl ≤ v1)
    (hsum : v1 + v2 + v3 ≤ 2 * M + yl) (hhi3 : v3 ≤ large) :
    let phi := trapW (yl - Delta) yl M (M + W)
    let psi := trapW M (M + W) large (large + U)
    (1 : ℝ) = (1 / 6 : ℝ) * (6 * (phi v1 * phi v2 * phi v3)) +
              (1 / 2 : ℝ) * (2 * (phi v1 * phi v2 * psi v3 + phi v1 * phi v3 * psi v2 +
                                  phi v2 * phi v3 * psi v1)) := by
  intro phi psi
  have hv2M : v2 ≤ M := by linarith
  have hv1M : v1 ≤ M := by linarith
  have hphi1 : phi v1 = 1 := trapW_eq_one_of_mem (by linarith) h1 (by linarith) hy1 hv1M
  have hphi2 : phi v2 = 1 := trapW_eq_one_of_mem (by linarith) h1 (by linarith) (by linarith) hv2M
  have hpsi1 : psi v1 = 0 := trapW_eq_zero_of_le hv1M
  have hpsi2 : psi v2 = 0 := trapW_eq_zero_of_le hv2M
  have hcomp3 : phi v3 + psi v3 = 1 := complementary_trapW_add hD hW hU h1 h2 (by linarith) hhi3
  rw [hphi1, hphi2, hpsi1, hpsi2]; linarith
structure SmoothTripleFam where
  fac : ℝ
  Q_set : Finset ℕ
  c1 : ℕ → ℝ
  lo2 : ℝ
  a2 : ℝ
  b2 : ℝ
  hi2 : ℝ
  lo3 : ℝ
  a3 : ℝ
  b3 : ℝ
  hi3 : ℝ
noncomputable def SmoothTripleFam.P2 (F : SmoothTripleFam) : Finset ℕ :=
  (Finset.Icc (2 : ℕ) ⌊Real.exp F.hi2⌋₊).filter Nat.Prime
noncomputable def SmoothTripleFam.P3 (F : SmoothTripleFam) : Finset ℕ :=
  (Finset.Icc (2 : ℕ) ⌊Real.exp F.hi3⌋₊).filter Nat.Prime
def SmoothTripleFam.Valid (F : SmoothTripleFam) : Prop :=
  0 ≤ F.fac ∧
  (∀ q ∈ F.Q_set, 0 ≤ F.c1 q ∧ F.c1 q ≤ 1 ∧ 3 ≤ q ∧ Odd q) ∧
  F.lo2 < F.a2 ∧ F.a2 ≤ F.b2 ∧ F.b2 < F.hi2 ∧ Real.log 2 < F.lo2 ∧
  F.lo3 < F.a3 ∧ F.a3 ≤ F.b3 ∧ F.b3 < F.hi3 ∧ Real.log 2 < F.lo3
noncomputable def famWeight (x : ℕ) (b : ℝ) (F : SmoothTripleFam) (n : ℕ) : ℝ :=
  ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
    if q * p2 * p3 = n then
      F.c1 q * trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
        trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
        ChenMidRange.profile x b (q * p2 * p3)
    else 0
theorem famWeight_nonneg {x : ℕ} {b : ℝ} (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b)
    {F : SmoothTripleFam} (hV : F.Valid) (n : ℕ) : 0 ≤ famWeight x b F n := by
  unfold famWeight
  refine Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun p2 hp2 => Finset.sum_nonneg fun p3 hp3 => ?_
  split_ifs with heq
  · have hq0 : 0 < q := by have := (hV.2.1 q hq).2.2.1; omega
    have hp20 : 0 < p2 := (Finset.mem_filter.mp hp2).2.pos
    have hp30 : 0 < p3 := (Finset.mem_filter.mp hp3).2.pos
    have hpr := ChenMidRange.SwitchedRows.profile_nonneg (n := q * p2 * p3) hx
      (Nat.mul_pos (Nat.mul_pos hq0 hp20) hp30) hb
    have hw2 := trapW_nonneg hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (Real.log (p2 : ℝ))
    have hw3 := trapW_nonneg hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2.1 (Real.log (p3 : ℝ))
    exact mul_nonneg (mul_nonneg (mul_nonneg (hV.2.1 q hq).1 hw2) hw3) hpr
  · exact le_rfl
theorem sum_pair_distinct_ge {S2 S3 : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ a ∈ S2, ∀ b ∈ S3, 0 ≤ f a b)
    {p2 p3 : ℕ} (hne : p2 ≠ p3)
    (h2a : p2 ∈ S2) (h3b : p3 ∈ S3) (h3a : p3 ∈ S2) (h2b : p2 ∈ S3) :
    f p2 p3 + f p3 p2 ≤ ∑ a ∈ S2, ∑ b ∈ S3, f a b := by
  have h1 : f p2 p3 ≤ ∑ b ∈ S3, f p2 b :=
    Finset.single_le_sum (fun b hb => hf p2 h2a b hb) h3b
  have h2 : f p3 p2 ≤ ∑ b ∈ S3, f p3 b :=
    Finset.single_le_sum (fun b hb => hf p3 h3a b hb) h2b
  have hsub : ({p2, p3} : Finset ℕ) ⊆ S2 := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have houter := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun a => ∑ b ∈ S3, f a b)
    (fun a ha _ => Finset.sum_nonneg fun b hb => hf a ha b hb)
  rw [Finset.sum_pair hne] at houter
  linarith
theorem sum_triple_perms_ge {S1 S2 S3 : Finset ℕ} {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ∀ a ∈ S1, ∀ b ∈ S2, ∀ c ∈ S3, 0 ≤ f a b c)
    {p1 p2 p3 : ℕ} (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1S1 : p1 ∈ S1) (h2S1 : p2 ∈ S1) (h3S1 : p3 ∈ S1)
    (h1S2 : p1 ∈ S2) (h2S2 : p2 ∈ S2) (h3S2 : p3 ∈ S2)
    (h1S3 : p1 ∈ S3) (h2S3 : p2 ∈ S3) (h3S3 : p3 ∈ S3) :
    (f p1 p2 p3 + f p1 p3 p2) + (f p2 p1 p3 + f p2 p3 p1) + (f p3 p1 p2 + f p3 p2 p1) ≤
      ∑ a ∈ S1, ∑ b ∈ S2, ∑ c ∈ S3, f a b c := by
  have ha := sum_pair_distinct_ge (fun b hb c hc => hf p1 h1S1 b hb c hc) h23 h2S2 h3S3 h3S2 h2S3
  have hb := sum_pair_distinct_ge (fun b hb c hc => hf p2 h2S1 b hb c hc) h13 h1S2 h3S3 h3S2 h1S3
  have hc := sum_pair_distinct_ge (fun b hb c hc => hf p3 h3S1 b hb c hc) h12 h1S2 h2S3 h2S2 h1S3
  have hsub : ({p1, p2, p3} : Finset ℕ) ⊆ S1 := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have houter := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun a => ∑ b ∈ S2, ∑ c ∈ S3, f a b c)
    (fun a ha' _ => Finset.sum_nonneg fun b hb' => Finset.sum_nonneg fun c hc' => hf a ha' b hb' c hc')
  have h1not : p1 ∉ ({p2, p3} : Finset ℕ) := by simp [h12, h13]
  rw [Finset.sum_insert h1not, Finset.sum_pair h23] at houter
  linarith
noncomputable def primeLogBand (ql qr : ℝ) : Finset ℕ :=
  (Finset.Icc (3 : ℕ) ⌊Real.exp qr⌋₊).filter fun p => p.Prime ∧ ql < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ qr
noncomputable def primeLogOpen (lo hi : ℝ) : Finset ℕ :=
  (Finset.Icc (3 : ℕ) ⌊Real.exp hi⌋₊).filter fun p => p.Prime ∧ lo < Real.log (p : ℝ) ∧ Real.log (p : ℝ) < hi
noncomputable def makeMedPair (yl b Delta W_cap U ql qr : ℝ) : List SmoothTripleFam :=
  let M := (b - ql) / 2
  let large := b - ql - yl
  let W := min W_cap ((M - yl) / 2)
  let Qs := primeLogBand ql qr
  [⟨1 / 4, Qs, fun _ => 1, yl - Delta, yl, M, M + W, yl - Delta, yl, M, M + W⟩,
   ⟨1 / 2, Qs, fun _ => 1, yl - Delta, yl, M, M + W, M, M + W, large, large + U⟩]
noncomputable def makeZeroMedPair (yl b Delta W_cap U : ℝ) : List SmoothTripleFam :=
  let M0 := (b - yl) / 2
  let large0 := b - 2 * yl
  let W0 := min W_cap ((M0 - yl) / 2)
  let Qs0 := primeLogOpen (yl - Delta) (M0 + W0)
  let c1_fn := fun q : ℕ => trapW (yl - Delta) yl M0 (M0 + W0) (Real.log (q : ℝ))
  [⟨1 / 6, Qs0, c1_fn, yl - Delta, yl, M0, M0 + W0, yl - Delta, yl, M0, M0 + W0⟩,
   ⟨1 / 2, Qs0, c1_fn, yl - Delta, yl, M0, M0 + W0, M0, M0 + W0, large0, large0 + U⟩]
noncomputable def buildSwitchedFams (yl b Delta W_cap U : ℝ) (breaks : List (ℝ × ℝ)) : List SmoothTripleFam :=
  (breaks.flatMap fun br => makeMedPair yl b Delta W_cap U br.1 br.2) ++
    (if 3 * yl < b then makeZeroMedPair yl b Delta W_cap U else [])
theorem makeMedPair_valid {yl b Delta W_cap U ql qr : ℝ}
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U) (hyl : Real.log 2 + Delta < yl)
    (hM : yl < (b - ql) / 2) :
    ∀ F ∈ makeMedPair yl b Delta W_cap U ql qr, F.Valid := by
  intro F hF
  dsimp [makeMedPair] at hF
  have hWpos : 0 < min W_cap (((b - ql) / 2 - yl) / 2) := lt_min hW (by linarith)
  have hWle : min W_cap (((b - ql) / 2 - yl) / 2) ≤ ((b - ql) / 2 - yl) / 2 := min_le_right _ _
  have hQ : ∀ q ∈ primeLogBand ql qr, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ 3 ≤ q ∧ Odd q := fun q hq => by
    simp only [primeLogBand, Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨by norm_num, le_rfl, hq.1.1, hq.2.1.odd_of_ne_two (by omega)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine ⟨by norm_num, hQ, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by norm_num, hQ, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
theorem makeZeroMedPair_valid {yl b Delta W_cap U : ℝ}
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U) (hyl : Real.log 2 + Delta < yl)
    (h3y : 3 * yl < b) :
    ∀ F ∈ makeZeroMedPair yl b Delta W_cap U, F.Valid := by
  intro F hF
  dsimp [makeZeroMedPair] at hF
  have hM : yl < (b - yl) / 2 := by linarith
  have hWpos : 0 < min W_cap (((b - yl) / 2 - yl) / 2) := lt_min hW (by linarith)
  have hWle : min W_cap (((b - yl) / 2 - yl) / 2) ≤ ((b - yl) / 2 - yl) / 2 := min_le_right _ _
  have hQ : ∀ q ∈ primeLogOpen (yl - Delta) ((b - yl) / 2 + min W_cap (((b - yl) / 2 - yl) / 2)),
      0 ≤ trapW (yl - Delta) yl ((b - yl) / 2) ((b - yl) / 2 + min W_cap (((b - yl) / 2 - yl) / 2)) (Real.log (q : ℝ)) ∧
      trapW (yl - Delta) yl ((b - yl) / 2) ((b - yl) / 2 + min W_cap (((b - yl) / 2 - yl) / 2)) (Real.log (q : ℝ)) ≤ 1 ∧
      3 ≤ q ∧ Odd q := fun q hq => by
    simp only [primeLogOpen, Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨trapW_nonneg (by linarith) hM.le (by linarith) _,
      trapW_le_one (by linarith) hM.le (by linarith) _,
      hq.1.1, hq.2.1.odd_of_ne_two (by omega)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine ⟨by norm_num, hQ, by linarith, hM.le, by linarith, by linarith,
      by linarith, hM.le, by linarith, by linarith⟩
  · refine ⟨by norm_num, hQ, by linarith, hM.le, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
theorem buildSwitchedFams_valid {yl b Delta W_cap U : ℝ} {breaks : List (ℝ × ℝ)}
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U) (hyl : Real.log 2 + Delta < yl)
    (hbr : ∀ br ∈ breaks, yl < (b - br.1) / 2) :
    ∀ F ∈ buildSwitchedFams yl b Delta W_cap U breaks, F.Valid := by
  intro F hF
  unfold buildSwitchedFams at hF
  rcases List.mem_append.mp hF with h1 | h2
  · obtain ⟨br, hbr_mem, hF_mem⟩ := List.mem_flatMap.mp h1
    exact makeMedPair_valid hD hW hU hyl (hbr br hbr_mem) F hF_mem
  · split_ifs at h2 with h3y
    · exact makeZeroMedPair_valid hD hW hU hyl h3y F h2
    · simp at h2
private theorem list_sum_flatMap_ge {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ)
    (hnn : ∀ a ∈ L, ∀ b ∈ g a, 0 ≤ f b) {a : α} (ha : a ∈ L) :
    ((g a).map f).sum ≤ ((L.flatMap g).map f).sum := by
  induction L with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append]
    have hx_nn : 0 ≤ ((g x).map f).sum := List.sum_nonneg fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy; exact hnn x (by simp) b hb
    have ht_nn : 0 ≤ ((t.flatMap g).map f).sum := List.sum_nonneg fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨u, hu, hbu⟩ := List.mem_flatMap.mp hb
      exact hnn u (List.mem_cons_of_mem _ hu) b hbu
    rcases List.mem_cons.mp ha with rfl | hat
    · linarith
    · linarith [ih (fun u hu => hnn u (List.mem_cons_of_mem _ hu)) hat]
theorem switched_source_le_families {x z y : ℕ} {b zl yl Delta W_cap U : ℝ}
    {breaks : List (ℝ × ℝ)}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b) (hz2 : 2 ≤ z)
    (hzl : zl ≤ Real.log ((z + 1 : ℕ) : ℝ))
    (hyl_lo : Real.log (y : ℝ) ≤ yl) (hyl_hi : yl ≤ Real.log ((y + 1 : ℕ) : ℝ))
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U) (hyl2 : Real.log 2 + Delta < yl)
    (hbr_valid : ∀ br ∈ breaks, yl < (b - br.1) / 2)
    (hbr_cover : ∀ v : ℝ, zl ≤ v → v ≤ yl → v ≤ b - 2 * yl → ∃ br ∈ breaks, br.1 < v ∧ v ≤ br.2)
    {p : ℕ} (hp : p ∈ ChenMidRange.sifted x z) :
    ChenMidRange.switchedWeight y (p + 2) (ChenMidRange.profile x b (p + 2)) ≤
      ((buildSwitchedFams yl b Delta W_cap U breaks).map fun F => F.fac * famWeight x b F (p + 2)).sum := by
  classical
  have hval := buildSwitchedFams_valid hD hW hU hyl2 hbr_valid
  have hterm_nn : ∀ F ∈ buildSwitchedFams yl b Delta W_cap U breaks,
      0 ≤ F.fac * famWeight x b F (p + 2) := fun F hF =>
    mul_nonneg (hval F hF).1 (famWeight_nonneg hx hb (hval F hF) (p + 2))
  have hrhs_nn : 0 ≤ ((buildSwitchedFams yl b Delta W_cap U breaks).map
      fun F => F.fac * famWeight x b F (p + 2)).sum :=
    List.sum_nonneg fun v hv => by
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hv; exact hterm_nn F hF
  by_cases hpx : p + 2 ≤ x
  · by_cases htri : Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length = 3
    · by_cases hm : ChenMidRange.mediumCount y (p + 2) ≤ 1
      · have hp_mem : p ∈ Finset.range (x + 1) ∧ p.Prime ∧ 2 < p ∧ ∀ q ∈ (p + 2).primeFactors, z < q := by
          simpa only [ChenMidRange.sifted, Finset.mem_filter] using hp
        obtain ⟨p1, p2, p3, hp1, hp2, hp3, hzp1, h12, h23, hyp2, hprod, hmed_iff⟩ :=
          ChenMidRange.SwitchedRows.charged_factors (by omega) htri.1 htri.2 hp_mem.2.2.2 hm
        have hprof_nn : 0 ≤ ChenMidRange.profile x b (p + 2) :=
          ChenMidRange.SwitchedRows.profile_nonneg hx (by omega) hb
        have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
        have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
        have hp3_pos : (0 : ℝ) < (p3 : ℝ) := by exact_mod_cast hp3.pos
        have hlog_sum : Real.log (p1 : ℝ) + Real.log (p2 : ℝ) + Real.log (p3 : ℝ) ≤ b := by
          have h1 : Real.log (p1 : ℝ) + Real.log (p2 : ℝ) + Real.log (p3 : ℝ) = Real.log ((p + 2 : ℕ) : ℝ) := by
            rw [hprod, Nat.cast_mul, Nat.cast_mul,
              Real.log_mul (mul_pos hp1_pos hp2_pos).ne' hp3_pos.ne',
              Real.log_mul hp1_pos.ne' hp2_pos.ne']
          rw [h1]
          exact (Real.log_le_log (by positivity) (by exact_mod_cast hpx)).trans hb
        have hlp2_gt : yl ≤ Real.log (p2 : ℝ) :=
          hyl_hi.trans (Real.log_le_log (by positivity) (by exact_mod_cast hyp2))
        have hlp12 : Real.log (p1 : ℝ) < Real.log (p2 : ℝ) :=
          Real.log_lt_log hp1_pos (by exact_mod_cast h12)
        have hlp23 : Real.log (p2 : ℝ) < Real.log (p3 : ℝ) :=
          Real.log_lt_log hp2_pos (by exact_mod_cast h23)
        have hlp3_gt : yl ≤ Real.log (p3 : ℝ) := by linarith
        have hmem_P : ∀ (hi : ℝ) (q : ℕ), q.Prime → Real.log (q : ℝ) ≤ hi →
            q ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp hi⌋₊).filter Nat.Prime := fun hi q hq hqhi => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, Nat.le_floor ?_⟩, hq⟩
          exact (Real.log_le_iff_le_exp (by exact_mod_cast hq.pos)).mp hqhi
        rcases (show ChenMidRange.mediumCount y (p + 2) = 0 ∨ ChenMidRange.mediumCount y (p + 2) = 1 by omega) with hm0 | hm1
        ·
          have hyp1 : y < p1 := hmed_iff.mp hm0
          have hlp1_gt : yl ≤ Real.log (p1 : ℝ) :=
            hyl_hi.trans (Real.log_le_log (by positivity) (by exact_mod_cast hyp1))
          have h3y : 3 * yl < b := by linarith
          set M0 := (b - yl) / 2
          set large0 := b - 2 * yl
          set W0 := min W_cap ((M0 - yl) / 2)
          have hM0 : yl < M0 := by dsimp [M0]; linarith
          have hW0_pos : 0 < W0 := lt_min hW (by linarith)
          have hW0_le : W0 ≤ (M0 - yl) / 2 := min_le_right _ _
          have hM0_W0_le : M0 + W0 ≤ large0 := by dsimp [M0, large0] at hW0_le ⊢; linarith
          have hlp1_le_M0 : Real.log (p1 : ℝ) ≤ M0 := by dsimp [M0]; linarith
          have hlp2_le_M0 : Real.log (p2 : ℝ) ≤ M0 := by dsimp [M0]; linarith
          have hlp3_le_large0 : Real.log (p3 : ℝ) ≤ large0 := by dsimp [large0]; linarith
          have hsub_tail : ((makeZeroMedPair yl b Delta W_cap U).map
              fun F => F.fac * famWeight x b F (p + 2)).sum ≤
              ((buildSwitchedFams yl b Delta W_cap U breaks).map
                fun F => F.fac * famWeight x b F (p + 2)).sum := by
            unfold buildSwitchedFams
            rw [List.map_append, List.sum_append, ite_eq_left h3y]
            have h1nn : 0 ≤ ((breaks.flatMap fun br => makeMedPair yl b Delta W_cap U br.1 br.2).map
                fun F => F.fac * famWeight x b F (p + 2)).sum :=
              List.sum_nonneg fun v hv => by
                obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hv
                exact hterm_nn F (by unfold buildSwitchedFams; exact List.mem_append_left _ hF)
            linarith
          refine le_trans ?_ hsub_tail
          have hsw_eq : ChenMidRange.switchedWeight y (p + 2) (ChenMidRange.profile x b (p + 2)) =
              ChenMidRange.profile x b (p + 2) := by
            simp [ChenMidRange.switchedWeight, htri, hm0]
          rw [hsw_eq]
          dsimp [makeZeroMedPair]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          set Qs0 := primeLogOpen (yl - Delta) (M0 + W0)
          set phi := trapW (yl - Delta) yl M0 (M0 + W0)
          set psi := trapW M0 (M0 + W0) large0 (large0 + U)
          have hmem_Q : ∀ q : ℕ, q.Prime → yl ≤ Real.log (q : ℝ) → Real.log (q : ℝ) ≤ M0 → q ∈ Qs0 :=
            fun q hq hlo hhi => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩, hq, by linarith, by linarith⟩
              · have h2lt : Real.log 2 < Real.log (q : ℝ) := by linarith
                have : (2 : ℝ) < (q : ℝ) := (Real.log_lt_log_iff (by norm_num) (by exact_mod_cast hq.pos)).mp h2lt
                have : 2 < q := by exact_mod_cast this
                omega
              · exact (Real.log_le_iff_le_exp (by exact_mod_cast hq.pos)).mp (by linarith)
          have hp1_Q : p1 ∈ Qs0 := hmem_Q p1 hp1 hlp1_gt hlp1_le_M0
          have hp2_Q : p2 ∈ Qs0 := hmem_Q p2 hp2 hlp2_gt hlp2_le_M0
          have hp1_P2 : p1 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime :=
            hmem_P _ p1 hp1 (by linarith)
          have hp2_P2 : p2 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime :=
            hmem_P _ p2 hp2 (by linarith)
          have hp1_P3 : p1 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime :=
            hmem_P _ p1 hp1 (by linarith)
          have hp2_P3 : p2 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime :=
            hmem_P _ p2 hp2 (by linarith)
          have hp3_P3 : p3 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime :=
            hmem_P _ p3 hp3 (by linarith)
          have hval0 := makeZeroMedPair_valid hD hW hU hyl2 h3y
          have hF1_val := hval0 _ (List.mem_cons_self)
          have hF2_val := hval0 _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hF2_ge : (2 * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) +
              phi (Real.log (p1 : ℝ)) * phi (Real.log (p3 : ℝ)) * psi (Real.log (p2 : ℝ)) +
              phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) * psi (Real.log (p1 : ℝ)))) *
              ChenMidRange.profile x b (p + 2) ≤
              famWeight x b ⟨1 / 2, Qs0, fun q => phi (Real.log (q : ℝ)),
                yl - Delta, yl, M0, M0 + W0, M0, M0 + W0, large0, large0 + U⟩ (p + 2) := by
            have hpsi1 : psi (Real.log (p1 : ℝ)) = 0 := trapW_eq_zero_of_le hlp1_le_M0
            have hpsi2 : psi (Real.log (p2 : ℝ)) = 0 := trapW_eq_zero_of_le hlp2_le_M0
            rw [hpsi1, hpsi2]; simp only [mul_zero, add_zero]
            unfold famWeight SmoothTripleFam.P2 SmoothTripleFam.P3
            have hnn_term : ∀ q ∈ Qs0, ∀ a ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime,
                ∀ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime,
                0 ≤ (if q * a * c = p + 2 then phi (Real.log (q : ℝ)) * phi (Real.log (a : ℝ)) *
                  psi (Real.log (c : ℝ)) * ChenMidRange.profile x b (q * a * c) else 0) := fun q hq a ha c hc => by
              split_ifs
              · have hq0 : 0 < q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
                exact mul_nonneg (mul_nonneg (mul_nonneg
                  (trapW_nonneg (by linarith) hM0.le (by linarith) _)
                  (trapW_nonneg (by linarith) hM0.le (by linarith) _))
                  (trapW_nonneg (by linarith) hM0_W0_le (by linarith) _))
                  (ChenMidRange.SwitchedRows.profile_nonneg hx
                    (Nat.mul_pos (Nat.mul_pos hq0 (Finset.mem_filter.mp ha).2.pos) (Finset.mem_filter.mp hc).2.pos) hb)
              · exact le_rfl
            have hpair := sum_pair_distinct_ge (S2 := Qs0)
              (S3 := (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime)
              (f := fun q a => ∑ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime,
                if q * a * c = p + 2 then phi (Real.log (q : ℝ)) * phi (Real.log (a : ℝ)) *
                  psi (Real.log (c : ℝ)) * ChenMidRange.profile x b (q * a * c) else 0)
              (fun q hq a ha => Finset.sum_nonneg fun c hc => hnn_term q hq a ha c hc)
              h12.ne hp1_Q hp2_P2 hp2_Q hp1_P2
            have ht1 : phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) *
                ChenMidRange.profile x b (p + 2) ≤
                ∑ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime,
                  if p1 * p2 * c = p + 2 then phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) *
                    psi (Real.log (c : ℝ)) * ChenMidRange.profile x b (p1 * p2 * c) else 0 := by
              have hs := Finset.single_le_sum (fun c hc => hnn_term p1 hp1_Q p2 hp2_P2 c hc) hp3_P3
              simpa [hprod.symm] using hs
            have ht2 : phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ)) * psi (Real.log (p3 : ℝ)) *
                ChenMidRange.profile x b (p + 2) ≤
                ∑ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime,
                  if p2 * p1 * c = p + 2 then phi (Real.log (p2 : ℝ)) * phi (Real.log (p1 : ℝ)) *
                    psi (Real.log (c : ℝ)) * ChenMidRange.profile x b (p2 * p1 * c) else 0 := by
              have hprod2 : p2 * p1 * p3 = p + 2 := by rw [mul_comm p2 p1]; exact hprod.symm
              have hs := Finset.single_le_sum (fun c hc => hnn_term p2 hp2_Q p1 hp1_P2 c hc) hp3_P3
              simpa [hprod2] using hs
            linarith
          have hF1_ge : (6 * (phi (Real.log (p1 : ℝ)) * phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)))) *
              ChenMidRange.profile x b (p + 2) ≤
              famWeight x b ⟨1 / 6, Qs0, fun q => phi (Real.log (q : ℝ)),
                yl - Delta, yl, M0, M0 + W0, yl - Delta, yl, M0, M0 + W0⟩ (p + 2) := by
            by_cases hp3_in : Real.log (p3 : ℝ) < M0 + W0
            · have hp3_Q : p3 ∈ Qs0 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩, hp3, by linarith, hp3_in⟩
                · have h2lt : Real.log 2 < Real.log (p3 : ℝ) := by linarith
                  have : (2 : ℝ) < (p3 : ℝ) := (Real.log_lt_log_iff (by norm_num) hp3_pos).mp h2lt
                  have : 2 < p3 := by exact_mod_cast this
                  omega
                · exact (Real.log_le_iff_le_exp hp3_pos).mp hp3_in.le
              have hp3_P2 : p3 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime :=
                hmem_P _ p3 hp3 hp3_in.le
              unfold famWeight SmoothTripleFam.P2 SmoothTripleFam.P3
              have hnn_term : ∀ q ∈ Qs0, ∀ a ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime,
                  ∀ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M0 + W0)⌋₊).filter Nat.Prime,
                  0 ≤ (if q * a * c = p + 2 then phi (Real.log (q : ℝ)) * phi (Real.log (a : ℝ)) *
                    phi (Real.log (c : ℝ)) * ChenMidRange.profile x b (q * a * c) else 0) := fun q hq a ha c hc => by
                split_ifs
                · have hq0 : 0 < q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
                  exact mul_nonneg (mul_nonneg (mul_nonneg
                    (trapW_nonneg (by linarith) hM0.le (by linarith) _)
                    (trapW_nonneg (by linarith) hM0.le (by linarith) _))
                    (trapW_nonneg (by linarith) hM0.le (by linarith) _))
                    (ChenMidRange.SwitchedRows.profile_nonneg hx
                      (Nat.mul_pos (Nat.mul_pos hq0 (Finset.mem_filter.mp ha).2.pos) (Finset.mem_filter.mp hc).2.pos) hb)
                · exact le_rfl
              have h6 := sum_triple_perms_ge hnn_term h12.ne (h12.trans h23).ne h23.ne
                hp1_Q hp2_Q hp3_Q hp1_P2 hp2_P2 hp3_P2 hp1_P2 hp2_P2 hp3_P2
              have heq1 : p1 * p2 * p3 = p + 2 := hprod.symm
              have heq2 : p1 * p3 * p2 = p + 2 := by rw [hprod]; ring
              have heq3 : p2 * p1 * p3 = p + 2 := by rw [hprod]; ring
              have heq4 : p2 * p3 * p1 = p + 2 := by rw [hprod]; ring
              have heq5 : p3 * p1 * p2 = p + 2 := by rw [hprod]; ring
              have heq6 : p3 * p2 * p1 = p + 2 := by rw [hprod]; ring
              simp only [heq1, heq2, heq3, heq4, heq5, heq6, ite_true] at h6
              linarith
            · have hphi3 : phi (Real.log (p3 : ℝ)) = 0 := by
                dsimp [phi]; unfold trapW
                have hge : M0 + W0 ≤ Real.log (p3 : ℝ) := not_lt.mp hp3_in
                have hc1 : ¬ Real.log (p3 : ℝ) ≤ yl - Delta := by linarith
                have hc2 : ¬ Real.log (p3 : ℝ) ≤ yl := by linarith
                have hc3 : ¬ Real.log (p3 : ℝ) ≤ M0 := by linarith
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
                by_cases hc4 : Real.log (p3 : ℝ) ≤ M0 + W0
                · have heq : Real.log (p3 : ℝ) = M0 + W0 := le_antisymm hc4 hge
                  rw [ite_eq_left hc4, heq]; simp
                · rw [ite_eq_right hc4]
              rw [hphi3]; simp only [mul_zero, zero_mul]
              exact famWeight_nonneg hx hb hF1_val (p + 2)
          have htri_eq := triple_complementary_trapW hD hW0_pos hU hM0.le hM0_W0_le
            hlp12 hlp23 hlp1_gt (by dsimp [M0]; linarith) hlp3_le_large0
          have hmul := congrArg (· * ChenMidRange.profile x b (p + 2)) htri_eq
          rw [one_mul] at hmul
          linarith
        ·
          have hp1_le_y : p1 ≤ y := by
            by_contra hgt
            exact absurd (hmed_iff.mpr (not_le.mp hgt)) (by omega)
          have hlp1_ge : zl ≤ Real.log (p1 : ℝ) :=
            hzl.trans (Real.log_le_log (by positivity) (by exact_mod_cast hzp1))
          have hlp1_le_y : Real.log (p1 : ℝ) ≤ yl :=
            (Real.log_le_log hp1_pos (by exact_mod_cast hp1_le_y)).trans hyl_lo
          have hlp1_le_rem : Real.log (p1 : ℝ) ≤ b - 2 * yl := by linarith
          obtain ⟨br, hbr_mem, hql_lt, hqr_ge⟩ := hbr_cover (Real.log (p1 : ℝ)) hlp1_ge hlp1_le_y hlp1_le_rem
          have hsub_br : ((makeMedPair yl b Delta W_cap U br.1 br.2).map
              fun F => F.fac * famWeight x b F (p + 2)).sum ≤
              ((buildSwitchedFams yl b Delta W_cap U breaks).map
                fun F => F.fac * famWeight x b F (p + 2)).sum := by
            unfold buildSwitchedFams
            rw [List.map_append, List.sum_append]
            have h2nn : 0 ≤ ((if 3 * yl < b then makeZeroMedPair yl b Delta W_cap U else []).map
                fun F => F.fac * famWeight x b F (p + 2)).sum :=
              List.sum_nonneg fun v hv => by
                obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hv
                exact hterm_nn F (by unfold buildSwitchedFams; exact List.mem_append_right _ hF)
            have h1 := list_sum_flatMap_ge breaks (fun r => makeMedPair yl b Delta W_cap U r.1 r.2)
              (fun F => F.fac * famWeight x b F (p + 2))
              (fun r hr F hF => hterm_nn F (by
                unfold buildSwitchedFams; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hF⟩)))
              hbr_mem
            linarith
          refine le_trans ?_ hsub_br
          have hsw_eq : ChenMidRange.switchedWeight y (p + 2) (ChenMidRange.profile x b (p + 2)) =
              (1 / 2 : ℝ) * ChenMidRange.profile x b (p + 2) := by
            simp [ChenMidRange.switchedWeight, htri, hm1]; ring
          rw [hsw_eq]
          set M := (b - br.1) / 2
          set large := b - br.1 - yl
          set W := min W_cap ((M - yl) / 2)
          have hM : yl < M := hbr_valid br hbr_mem
          have hW_pos : 0 < W := lt_min hW (by linarith)
          have hW_le : W ≤ (M - yl) / 2 := min_le_right _ _
          have hM_W_le : M + W ≤ large := by dsimp [M, large] at hW_le ⊢; linarith
          have hlp2_le_M : Real.log (p2 : ℝ) ≤ M := by dsimp [M]; linarith
          have hlp3_le_large : Real.log (p3 : ℝ) ≤ large := by dsimp [large]; linarith
          have hp1_Q : p1 ∈ primeLogBand br.1 br.2 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, hp1, hql_lt, hqr_ge⟩
            exact (Real.log_le_iff_le_exp hp1_pos).mp hqr_ge
          dsimp [makeMedPair]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          set phi := trapW (yl - Delta) yl M (M + W)
          set psi := trapW M (M + W) large (large + U)
          have hp2_P2 : p2 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime :=
            hmem_P _ p2 hp2 (by linarith)
          have hp3_P3 : p3 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large + U)⌋₊).filter Nat.Prime :=
            hmem_P _ p3 hp3 (by linarith)
          have hvalM := makeMedPair_valid (qr := br.2) hD hW hU hyl2 hM
          have hF1_val := hvalM _ (List.mem_cons_self)
          have hF1_ge : (phi (Real.log (p2 : ℝ)) * phi (Real.log (p3 : ℝ)) +
              phi (Real.log (p3 : ℝ)) * phi (Real.log (p2 : ℝ))) * ChenMidRange.profile x b (p + 2) ≤
              famWeight x b ⟨1 / 4, primeLogBand br.1 br.2, fun _ => 1,
                yl - Delta, yl, M, M + W, yl - Delta, yl, M, M + W⟩ (p + 2) := by
            by_cases hp3_in : Real.log (p3 : ℝ) < M + W
            · have hp3_P2 : p3 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime :=
                hmem_P _ p3 hp3 hp3_in.le
              unfold famWeight SmoothTripleFam.P2 SmoothTripleFam.P3
              have hnn_term : ∀ q ∈ primeLogBand br.1 br.2,
                  ∀ a ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime,
                  ∀ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime,
                  0 ≤ (if q * a * c = p + 2 then (1 : ℝ) * phi (Real.log (a : ℝ)) *
                    phi (Real.log (c : ℝ)) * ChenMidRange.profile x b (q * a * c) else 0) := fun q hq a ha c hc => by
                split_ifs
                · have hq0 : 0 < q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
                  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                    (trapW_nonneg (by linarith) hM.le (by linarith) _))
                    (trapW_nonneg (by linarith) hM.le (by linarith) _))
                    (ChenMidRange.SwitchedRows.profile_nonneg hx
                      (Nat.mul_pos (Nat.mul_pos hq0 (Finset.mem_filter.mp ha).2.pos) (Finset.mem_filter.mp hc).2.pos) hb)
                · exact le_rfl
              have hq1 := Finset.single_le_sum (f := fun q =>
                  ∑ a ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime,
                  ∑ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime,
                    if q * a * c = p + 2 then (1 : ℝ) * phi (Real.log (a : ℝ)) *
                      phi (Real.log (c : ℝ)) * ChenMidRange.profile x b (q * a * c) else 0)
                (fun q hq => Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun c hc => hnn_term q hq a ha c hc) hp1_Q
              have hpair := sum_pair_distinct_ge (fun a ha c hc => hnn_term p1 hp1_Q a ha c hc)
                h23.ne hp2_P2 hp3_P2 hp3_P2 hp2_P2
              have heq1 : p1 * p2 * p3 = p + 2 := hprod.symm
              have heq2 : p1 * p3 * p2 = p + 2 := by rw [hprod]; ring
              simp only [heq1, heq2, ite_true] at hpair
              linarith
            · have hphi3 : phi (Real.log (p3 : ℝ)) = 0 := by
                dsimp [phi]; unfold trapW
                have hge : M + W ≤ Real.log (p3 : ℝ) := not_lt.mp hp3_in
                have hc1 : ¬ Real.log (p3 : ℝ) ≤ yl - Delta := by linarith
                have hc2 : ¬ Real.log (p3 : ℝ) ≤ yl := by linarith
                have hc3 : ¬ Real.log (p3 : ℝ) ≤ M := by linarith
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
                by_cases hc4 : Real.log (p3 : ℝ) ≤ M + W
                · have heq : Real.log (p3 : ℝ) = M + W := le_antisymm hc4 hge
                  rw [ite_eq_left hc4, heq]; simp
                · rw [ite_eq_right hc4]
              rw [hphi3]; simp only [mul_zero, zero_mul, add_zero]
              exact famWeight_nonneg hx hb hF1_val (p + 2)
          have hF2_ge : (phi (Real.log (p2 : ℝ)) * psi (Real.log (p3 : ℝ)) +
              phi (Real.log (p3 : ℝ)) * psi (Real.log (p2 : ℝ))) * ChenMidRange.profile x b (p + 2) ≤
              famWeight x b ⟨1 / 2, primeLogBand br.1 br.2, fun _ => 1,
                yl - Delta, yl, M, M + W, M, M + W, large, large + U⟩ (p + 2) := by
            have hpsi2 : psi (Real.log (p2 : ℝ)) = 0 := trapW_eq_zero_of_le hlp2_le_M
            rw [hpsi2, mul_zero, add_zero]
            unfold famWeight SmoothTripleFam.P2 SmoothTripleFam.P3
            have hnn_term : ∀ q ∈ primeLogBand br.1 br.2,
                ∀ a ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime,
                ∀ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large + U)⌋₊).filter Nat.Prime,
                0 ≤ (if q * a * c = p + 2 then (1 : ℝ) * phi (Real.log (a : ℝ)) *
                  psi (Real.log (c : ℝ)) * ChenMidRange.profile x b (q * a * c) else 0) := fun q hq a ha c hc => by
              split_ifs
              · have hq0 : 0 < q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
                exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
                  (trapW_nonneg (by linarith) hM.le (by linarith) _))
                  (trapW_nonneg (by linarith) hM_W_le (by linarith) _))
                  (ChenMidRange.SwitchedRows.profile_nonneg hx
                    (Nat.mul_pos (Nat.mul_pos hq0 (Finset.mem_filter.mp ha).2.pos) (Finset.mem_filter.mp hc).2.pos) hb)
              · exact le_rfl
            have hq1 := Finset.single_le_sum (f := fun q =>
                ∑ a ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (M + W)⌋₊).filter Nat.Prime,
                ∑ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large + U)⌋₊).filter Nat.Prime,
                  if q * a * c = p + 2 then (1 : ℝ) * phi (Real.log (a : ℝ)) *
                    psi (Real.log (c : ℝ)) * ChenMidRange.profile x b (q * a * c) else 0)
              (fun q hq => Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun c hc => hnn_term q hq a ha c hc) hp1_Q
            have ha1 := Finset.single_le_sum (f := fun a =>
                ∑ c ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (large + U)⌋₊).filter Nat.Prime,
                  if p1 * a * c = p + 2 then (1 : ℝ) * phi (Real.log (a : ℝ)) *
                    psi (Real.log (c : ℝ)) * ChenMidRange.profile x b (p1 * a * c) else 0)
              (fun a ha => Finset.sum_nonneg fun c hc => hnn_term p1 hp1_Q a ha c hc) hp2_P2
            have hc1 := Finset.single_le_sum (fun c hc => hnn_term p1 hp1_Q p2 hp2_P2 c hc) hp3_P3
            have heq1 : p1 * p2 * p3 = p + 2 := hprod.symm
            simp only [heq1, ite_true] at hc1
            linarith
          have hpair_eq := pair_complementary_trapW hD hW_pos hU hM.le hM_W_le
            hlp23 hlp2_gt (by dsimp [M]; linarith) hlp3_le_large
          have hmul := congrArg (· * ChenMidRange.profile x b (p + 2)) hpair_eq
          linarith
      · simp [ChenMidRange.switchedWeight, htri, show ChenMidRange.mediumCount y (p + 2) ≠ 0 by omega,
          show ChenMidRange.mediumCount y (p + 2) ≠ 1 by omega]; exact hrhs_nn
    · simp [ChenMidRange.switchedWeight, htri]; exact hrhs_nn
  · have hprof0 : ChenMidRange.profile x b (p + 2) = 0 := by
      unfold ChenMidRange.profile; rw [ite_eq_right hpx]
    rw [hprof0]; simp [ChenMidRange.switchedWeight]; exact hrhs_nn
noncomputable def famAP (x : ℕ) (b : ℝ) (F : SmoothTripleFam) (d : ℕ) : ℝ :=
  ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
    if Nat.ModEq d (q * p2 * p3) 2 then
      F.c1 q * trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
        trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
        ChenMidRange.profile x b (q * p2 * p3)
    else 0
noncomputable def famPrincipal (x : ℕ) (b : ℝ) (F : SmoothTripleFam) (d : ℕ) : ℝ :=
  (∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
    if (q * p2 * p3).Coprime d then
      F.c1 q * trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
        trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
        ChenMidRange.profile x b (q * p2 * p3)
    else 0) / (d.totient : ℝ)
noncomputable def famTripleChar (x d : ℕ) (b : ℝ) (χ : DirichletCharacter ℂ d) (F : SmoothTripleFam) : ℂ :=
  ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
    (((F.c1 q * trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
        trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
        ChenMidRange.profile x b (q * p2 * p3)) : ℝ) : ℂ) *
      (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d))
noncomputable def famNonprincipal (x : ℕ) (b : ℝ) (F : SmoothTripleFam) (d : ℕ) : ℝ :=
  ∑ r ∈ d.divisors.erase 1,
    (∑ ξ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r,
      famTripleChar x d b (ChenSections.TailConductor.induce r d ξ) F).re / (d.totient : ℝ)
theorem famWeight_ap_eq_famAP {x : ℕ} {b : ℝ} {F : SmoothTripleFam} (hV : F.Valid) (d : ℕ) :
    (∑ p ∈ (Finset.range (x + 1)).filter (fun p => 2 < p ∧ d ∣ p), famWeight x b F (p + 2)) =
      famAP x b F d := by
  classical
  unfold famWeight famAP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p2 hp2 => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p3 hp3 => ?_
  set n := q * p2 * p3
  have hq3 : 3 ≤ q := (hV.2.1 q hq).2.2.1
  have hp2_2 : 2 ≤ p2 := (Finset.mem_filter.mp hp2).2.two_le
  have hp3_2 : 2 ≤ p3 := (Finset.mem_filter.mp hp3).2.two_le
  have hn5 : 5 ≤ n := by
    dsimp [n]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul hq3 hp2_2) hp3_2
    omega
  by_cases hnx : n ≤ x
  · by_cases hmod : Nat.ModEq d n 2
    · rw [ite_eq_left hmod]
      have hd_sub : d ∣ (n - 2) := by
        have h1 : Nat.ModEq d ((n - 2) + 2) (0 + 2) := by
          rw [Nat.sub_add_cancel (by omega), zero_add]; exact hmod
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 2 h1)
      have hmem : n - 2 ∈ (Finset.range (x + 1)).filter (fun p => 2 < p ∧ d ∣ p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hd_sub⟩
      rw [Finset.sum_eq_single (n - 2)]
      · rw [ite_eq_left (by omega)]
      · intro p _ hpne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hmod]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_f := Finset.mem_filter.mp hp
      rw [ite_eq_right]
      intro hpeq
      apply hmod
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hp_f.2.2).add_right 2
      rw [zero_add, ← hpeq] at h1
      exact h1
  · have hprof0 : ChenMidRange.profile x b n = 0 := by
      unfold ChenMidRange.profile; rw [ite_eq_right hnx]
    rw [hprof0, mul_zero, ite_self]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_self]
theorem famAP_by_conductor (x : ℕ) (b : ℝ) (F : SmoothTripleFam) (d : ℕ) [NeZero d] (ho : Odd d) :
    famAP x b F d = famPrincipal x b F d + famNonprincipal x b F d := by
  classical
  have h2cop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k, hk⟩ := ho; omega)
  have h2u : IsUnit (2 : ZMod d) := by simpa using (ZMod.isUnit_iff_coprime 2 d).mpr h2cop
  have hchi : famAP x b F d =
      ∑ χ : DirichletCharacter ℂ d, (famTripleChar x d b χ F).re / (d.totient : ℝ) := by
    have hre_div : ∀ (χ : DirichletCharacter ℂ d),
        (famTripleChar x d b χ F).re / (d.totient : ℝ) =
        ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
          ((((F.c1 q * trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
              trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
              ChenMidRange.profile x b (q * p2 * p3)) : ℝ) : ℂ) *
            (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d))).re / (d.totient : ℝ) := fun χ => by
      unfold famTripleChar
      simp only [Complex.re_sum, Finset.sum_div]
    rw [Finset.sum_congr rfl fun χ _ => hre_div χ]
    unfold famAP
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p3 _ => ?_
    set W : ℝ := F.c1 q * trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
        trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) * ChenMidRange.profile x b (q * p2 * p3)
    have h1 := ChenSections.SquarefreeCharacters.allCharactersInner (n := d) 2 ((q * p2 * p3 : ℕ) : ℤ)
      (by exact_mod_cast h2cop.isCoprime)
    unfold ChenSections.SquarefreeCharacters.familyInner at h1
    have hre := congrArg Complex.re h1
    simp only [Int.cast_natCast, Int.cast_ofNat, ← Complex.ofReal_natCast,
      Complex.div_ofReal_re, Complex.re_sum] at hre
    have hmod_iff : ((d : ℤ) ∣ (((q * p2 * p3 : ℕ) : ℤ) - 2)) ↔ Nat.ModEq d (q * p2 * p3) 2 := by
      rw [← Int.modEq_iff_dvd, Int.modEq_comm]
      exact Int.natCast_modEq_iff
    have hrhs_eq : (∑ χ : DirichletCharacter ℂ d,
          ((W : ℂ) * (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d))).re / (d.totient : ℝ)) =
        W * ((∑ χ : DirichletCharacter ℂ d, (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d)).re) /
          (d.totient : ℝ)) := by
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (if Nat.ModEq d (q * p2 * p3) 2 then W else 0) =
      ∑ χ : DirichletCharacter ℂ d,
        ((W : ℂ) * (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d))).re / (d.totient : ℝ)
    rw [hrhs_eq, hre]
    by_cases hm : Nat.ModEq d (q * p2 * p3) 2
    · rw [ite_eq_left hm, ite_eq_left (hmod_iff.mpr hm), Complex.one_re, mul_one]
    · rw [ite_eq_right hm, ite_eq_right (mt hmod_iff.mp hm), Complex.zero_re, mul_zero]
  rw [hchi, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d)),
    ChenSections.TailConductor.sum_by_conductor]
  congr 1
  ·
    unfold famPrincipal famTripleChar
    congr 1
    simp_rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p3 _ => ?_
    rw [MulChar.one_apply h2u, star_one, one_mul]
    by_cases hcop : (q * p2 * p3).Coprime d
    · have hu := (ZMod.isUnit_iff_coprime (q * p2 * p3) d).mpr hcop
      rw [ite_eq_left hcop, MulChar.one_apply hu, mul_one, Complex.ofReal_re]
    · have hnu : ¬ IsUnit ((q * p2 * p3 : ℕ) : ZMod d) := fun hu =>
        hcop ((ZMod.isUnit_iff_coprime (q * p2 * p3) d).mp hu)
      rw [ite_eq_right hcop, MulChar.map_nonunit _ hnu, mul_zero, Complex.zero_re]
  ·
    unfold famNonprincipal
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.re_sum, Finset.sum_div]
theorem sieveProduct_drop_eq {g : ℕ → ℝ} (q : ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hg1 : ∀ p ∈ ps, g p < 1) :
    let gq := fun p : ℕ => if p = q then 0 else g p
    sieveProduct gq ps = (if q ∈ ps then (1 - g q)⁻¹ else 1) * sieveProduct g ps := by
  intro gq
  induction ps with
  | nil => simp [sieveProduct]
  | cons p t ih =>
    obtain ⟨hpt, ht_nd⟩ := List.nodup_cons.mp hnd
    have hgt1 : ∀ u ∈ t, g u < 1 := fun u hu => hg1 u (List.mem_cons_of_mem _ hu)
    have hrec := ih ht_nd hgt1
    simp only [sieveProduct]
    by_cases hpq : p = q
    · subst hpq
      have hqt : p ∉ t := hpt
      have hgq_eq : sieveProduct gq t = sieveProduct g t := by
        rw [hrec, ite_eq_right hqt, one_mul]
      have hne : 1 - g p ≠ 0 := sub_ne_zero.mpr (hg1 p (by simp)).ne'
      simp only [gq, ite_true, List.mem_cons, true_or, sub_zero, one_mul, hgq_eq]
      field_simp [hne]
    · have hmem_iff : q ∈ p :: t ↔ q ∈ t := by simp [Ne.symm hpq]
      simp only [gq, ite_eq_right hpq, hmem_iff, hrec]
      ring
private theorem sieveProduct_nonneg_of_mem {g : ℕ → ℝ} (ps : List ℕ) (hg1 : ∀ u ∈ ps, g u ≤ 1) :
    0 ≤ sieveProduct g ps := by
  induction ps with
  | nil => simp [sieveProduct]
  | cons a tl ih =>
    simp only [sieveProduct]
    exact mul_nonneg (sub_nonneg.mpr (hg1 a (by simp))) (ih fun u hu => hg1 u (List.mem_cons_of_mem _ hu))
private theorem rejectedMass_nonneg_of_mem {g : ℕ → ℝ} (passes : List ℕ → ℕ → Bool)
    (ps : List ℕ) (hg0 : ∀ u ∈ ps, 0 ≤ g u) (hg1 : ∀ u ∈ ps, g u ≤ 1) (sel : List ℕ) :
    0 ≤ (rejectedMass g passes ps sel).1 ∧ 0 ≤ (rejectedMass g passes ps sel).2 := by
  induction ps generalizing sel with
  | nil => simp [rejectedMass]
  | cons a tl ih =>
    have ha0 := hg0 a (by simp)
    have ht0 : ∀ u ∈ tl, 0 ≤ g u := fun u hu => hg0 u (List.mem_cons_of_mem _ hu)
    have ht1 : ∀ u ∈ tl, g u ≤ 1 := fun u hu => hg1 u (List.mem_cons_of_mem _ hu)
    obtain ⟨hs1, hs2⟩ := ih ht0 ht1 sel
    obtain ⟨ht1', ht2'⟩ := ih ht0 ht1 (a :: sel)
    simp only [rejectedMass]
    constructor
    · refine add_nonneg hs1 ?_
      split_ifs
      · exact mul_nonneg ha0 ht2'
      · exact mul_nonneg ha0 (sieveProduct_nonneg_of_mem tl ht1)
    · exact add_nonneg hs2 (mul_nonneg ha0 ht1')
theorem rejectedMass_drop_le {g : ℕ → ℝ} (q : ℕ) (passes : List ℕ → ℕ → Bool)
    (ps : List ℕ) (hnd : ps.Nodup)
    (hg0 : ∀ p ∈ ps, 0 ≤ g p) (hg1 : ∀ p ∈ ps, g p < 1) (selected : List ℕ) :
    let gq := fun p : ℕ => if p = q then 0 else g p
    let C := if q ∈ ps then (1 - g q)⁻¹ else 1
    (rejectedMass gq passes ps selected).1 ≤ C * (rejectedMass g passes ps selected).1 ∧
    (rejectedMass gq passes ps selected).2 ≤ C * (rejectedMass g passes ps selected).2 := by
  intro gq
  dsimp only
  induction ps generalizing selected with
  | nil => simp [rejectedMass]
  | cons p t ih =>
    obtain ⟨hpt, ht_nd⟩ := List.nodup_cons.mp hnd
    have hgt0 : ∀ u ∈ t, 0 ≤ g u := fun u hu => hg0 u (List.mem_cons_of_mem _ hu)
    have hgt1 : ∀ u ∈ t, g u < 1 := fun u hu => hg1 u (List.mem_cons_of_mem _ hu)
    have hgt1' : ∀ u ∈ t, g u ≤ 1 := fun u hu => (hgt1 u hu).le
    have hp0 : 0 ≤ g p := hg0 p (by simp)
    have hp1 : g p < 1 := hg1 p (by simp)
    have hskip := ih ht_nd hgt0 hgt1 selected
    have htake := ih ht_nd hgt0 hgt1 (p :: selected)
    have hprod_nn : 0 ≤ sieveProduct g t := sieveProduct_nonneg_of_mem t hgt1'
    by_cases hpq : p = q
    · subst hpq
      have hqt : p ∉ t := hpt
      have hC_ge : 1 ≤ (1 - g p)⁻¹ := (one_le_inv₀ (sub_pos.mpr hp1)).mpr (by linarith)
      simp only [List.mem_cons, true_or, ite_true, rejectedMass, gq, zero_mul, ite_self, add_zero]
      simp only [ite_eq_right hqt, one_mul] at hskip
      have h1nn : 0 ≤ (rejectedMass g passes t selected).1 := (rejectedMass_nonneg_of_mem passes t hgt0 hgt1' selected).1
      have h2nn : 0 ≤ (rejectedMass g passes t selected).2 := (rejectedMass_nonneg_of_mem passes t hgt0 hgt1' selected).2
      have ht1nn : 0 ≤ (rejectedMass g passes t (p :: selected)).1 :=
        (rejectedMass_nonneg_of_mem passes t hgt0 hgt1' (p :: selected)).1
      have ht2nn : 0 ≤ (rejectedMass g passes t (p :: selected)).2 :=
        (rejectedMass_nonneg_of_mem passes t hgt0 hgt1' (p :: selected)).2
      constructor
      · have hterm : 0 ≤ (if passes selected p then g p * (rejectedMass g passes t (p :: selected)).2
            else g p * sieveProduct g t) := by
          split_ifs
          · exact mul_nonneg hp0 ht2nn
          · exact mul_nonneg hp0 hprod_nn
        have hstep : (rejectedMass g passes t selected).1 ≤
            (1 - g p)⁻¹ * ((rejectedMass g passes t selected).1 +
              (if passes selected p then g p * (rejectedMass g passes t (p :: selected)).2
               else g p * sieveProduct g t)) := by
          nlinarith
        exact hskip.1.trans hstep
      · have hstep : (rejectedMass g passes t selected).2 ≤
            (1 - g p)⁻¹ * ((rejectedMass g passes t selected).2 + g p * (rejectedMass g passes t (p :: selected)).1) := by
          nlinarith [mul_nonneg hp0 ht1nn]
        exact hskip.2.trans hstep
    · have hmem_iff : q ∈ p :: t ↔ q ∈ t := by simp [Ne.symm hpq]
      have hsp : sieveProduct gq t = (if q ∈ t then (1 - g q)⁻¹ else 1) * sieveProduct g t :=
        sieveProduct_drop_eq q t ht_nd hgt1
      simp only [hmem_iff, rejectedMass, gq, ite_eq_right hpq]
      change _ ≤ _ ∧ _ ≤ _
      by_cases hqt : q ∈ t
      · simp only [hqt, ite_true] at hskip htake hsp ⊢
        constructor
        · rw [mul_add]
          refine add_le_add hskip.1 ?_
          split_ifs
          · exact (mul_le_mul_of_nonneg_left htake.2 hp0).trans_eq (by ring)
          · change g p * sieveProduct gq t ≤ _; rw [hsp]; exact le_of_eq (by ring)
        · rw [mul_add]
          exact add_le_add hskip.2 ((mul_le_mul_of_nonneg_left htake.1 hp0).trans_eq (by ring))
      · simp only [hqt, ite_false] at hskip htake hsp ⊢
        constructor
        · rw [mul_add]
          refine add_le_add hskip.1 ?_
          split_ifs
          · exact (mul_le_mul_of_nonneg_left htake.2 hp0).trans_eq (by ring)
          · change g p * sieveProduct gq t ≤ _; rw [hsp]; exact le_of_eq (by ring)
        · rw [mul_add]
          exact add_le_add hskip.2 ((mul_le_mul_of_nonneg_left htake.1 hp0).trans_eq (by ring))
theorem rosserMass_drop_prime_le {g : ℕ → ℝ} (q : ℕ) (passes : List ℕ → ℕ → Bool)
    (ps : List ℕ) (hnd : ps.Nodup)
    (hg0 : ∀ p ∈ ps, 0 ≤ g p) (hg1 : ∀ p ∈ ps, g p < 1) :
    let gq := fun p : ℕ => if p = q then 0 else g p
    (rosserMass gq passes ps []).1 ≤
      (if q ∈ ps then (1 - g q)⁻¹ else 1) * (rosserMass g passes ps []).1 := by
  intro gq
  set C := if q ∈ ps then (1 - g q)⁻¹ else 1
  have h1 := (firstRejectionDecomposition gq passes ps []).1
  have h2 := (firstRejectionDecomposition g passes ps []).1
  have hsp : sieveProduct gq ps = C * sieveProduct g ps := sieveProduct_drop_eq q ps hnd hg1
  have hrej : (rejectedMass gq passes ps []).1 ≤ C * (rejectedMass g passes ps []).1 :=
    (rejectedMass_drop_le q passes ps hnd hg0 hg1 []).1
  have hr1 : (rosserMass gq passes ps []).1 = sieveProduct gq ps + (rejectedMass gq passes ps []).1 := by linarith
  have hr2 : (rosserMass g passes ps []).1 = sieveProduct g ps + (rejectedMass g passes ps []).1 := by linarith
  rw [hr1, hr2, hsp, mul_add]
  linarith
private theorem list_prod_neg_eq (f : ℕ → ℝ) (w : List ℕ) :
    (w.map fun p => -(f p)).prod = (-1 : ℝ) ^ w.length * (w.map f).prod := by
  induction w with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]; ring
theorem stoppedRow_noq_mass_le (passes : List ℕ → ℕ → Bool) (z_cut q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    let R := stoppedRow passes true z_cut
    (∑ d ∈ R.divisors, if ¬ q ∣ d then R.coefficient d / (d.totient : ℝ) else 0) ≤
      (if q ≤ z_cut then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) * R.mass := by
  intro R
  let ps := sievePrimes z_cut
  have hnd : ps.Nodup := sievePrimes_nodup z_cut
  have hpr : ∀ p ∈ ps, p.Prime := fun _ hp => (mem_sievePrimes.mp hp).2
  have hodd : ∀ p ∈ ps, 3 ≤ p := fun p hp => by have := (mem_sievePrimes.mp hp).1.1; omega
  let gq : ℕ → ℝ := fun p => if p = q then 0 else primeDensity p
  have hsum_eq : (∑ d ∈ R.divisors, if ¬ q ∣ d then R.coefficient d / (d.totient : ℝ) else 0) =
      ((retainedWords passes true ps []).map (signedMass gq)).sum := by
    dsimp [R, stoppedRow]
    rw [List.sum_toFinset _ (retained_moduli_nodup passes true ps [] hnd hpr), List.map_map]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hsub := retained_sublist passes true ps [] w hw
    have hw_nd : w.Nodup := hnd.sublist hsub
    have hw_pr : ∀ p ∈ w, p.Prime := fun p hp => hpr p (hsub.subset hp)
    dsimp only [Function.comp_def]
    rw [retainedCoefficient_of_word passes true ps w hnd hpr hw]
    unfold signedMass
    by_cases hqd : q ∣ w.prod
    · rw [ite_eq_right (not_not.mpr hqd)]
      have hqin : q ∈ w := prime_dvd_list_product q hq w hw_pr hqd
      have hprod0 : (w.map fun p => -(gq p)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨q, hqin, by simp [gq]⟩)
      rw [hprod0]
    · rw [ite_eq_left hqd, list_prod_neg_eq]
      have hqnot : q ∉ w := fun h => hqd (List.dvd_prod h)
      have hmap : w.map gq = w.map primeDensity :=
        List.map_congr_left fun p hp => by dsimp [gq]; rw [ite_eq_right (fun (he : p = q) => hqnot (he ▸ hp))]
      rw [hmap, div_eq_mul_inv]
      congr 1
      clear hw hsub hqd hqnot hmap
      induction w with
      | nil => simp
      | cons p t ih =>
        obtain ⟨hpt, ht_nd⟩ := List.nodup_cons.mp hw_nd
        have hp_pr := hw_pr p (by simp)
        have ht_pr : ∀ u ∈ t, u.Prime := fun u hu => hw_pr u (List.mem_cons_of_mem _ hu)
        have hcop : p.Coprime t.prod := hp_pr.coprime_iff_not_dvd.mpr fun hd =>
          hpt (prime_dvd_list_product p hp_pr t ht_pr hd)
        simp only [List.map_cons, List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp_pr,
          Nat.cast_mul, mul_inv, primeDensity, one_div]
        rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one, ih ht_nd ht_pr]
  rw [hsum_eq, retainedWords_mass gq passes true ps [], ite_eq_left rfl, stoppedRow_mass, ite_eq_left rfl]
  have hg0 : ∀ p ∈ ps, 0 ≤ primeDensity p := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
    unfold primeDensity; exact div_nonneg zero_le_one (by linarith)
  have hg1 : ∀ p ∈ ps, primeDensity p < 1 := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
    unfold primeDensity; rw [div_lt_one (by linarith)]; linarith
  have hdrop := rosserMass_drop_prime_le q passes ps hnd hg0 hg1
  refine hdrop.trans_eq ?_
  congr 1
  have hmem_iff : q ∈ ps ↔ q ≤ z_cut := by
    simp only [ps, mem_sievePrimes, hq, and_true]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  by_cases hqz : q ≤ z_cut
  · rw [ite_eq_left (hmem_iff.mpr hqz), ite_eq_left hqz]
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    unfold primeDensity
    have hne1 : (q : ℝ) - 1 ≠ 0 := by linarith
    rw [show (1 : ℝ) - 1 / ((q : ℝ) - 1) = ((q : ℝ) - 2) / ((q : ℝ) - 1) by field_simp [hne1]; ring, inv_div]
  · rw [ite_eq_right (mt hmem_iff.mp hqz), ite_eq_right hqz]
private theorem prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hd : p ∣ ∏ q ∈ S, q) :
    ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty => simp [hp.ne_one] at hd
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨q, hq, hqp⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hq, hqp⟩
theorem sum_divisors_prod_primeFactors {d : ℕ} (hd : Squarefree d) (f : ℕ → ℝ) :
    (∑ r ∈ d.divisors, ∏ p ∈ r.primeFactors, f p) = ∏ p ∈ d.primeFactors, (1 + f p) := by
  classical
  have hd0 : d ≠ 0 := hd.ne_zero
  have hpf_eq : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p).primeFactors = S := fun S hpr => by
    ext p; simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
      have := (Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hpq
      exact this ▸ hq
    · intro hp
      exact ⟨hpr p hp, Finset.dvd_prod_of_mem _ hp,
        Finset.prod_ne_zero_iff.mpr fun q hq => (hpr q hq).ne_zero⟩
  have hbij : (∑ r ∈ d.divisors, ∏ p ∈ r.primeFactors, f p) =
      ∑ S ∈ d.primeFactors.powerset, ∏ p ∈ S, f p := by
    symm
    refine Finset.sum_nbij (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hdvd : (∏ p ∈ S, p) ∣ d := by
        rw [← Nat.prod_primeFactors_of_squarefree hd]
        exact Finset.prod_dvd_prod_of_subset _ _ id hsub
      exact Nat.mem_divisors.mpr ⟨hdvd, hd0⟩
    · intro S1 hS1 S2 hS2 heq
      dsimp only at heq
      have hpf1 := hpf_eq S1 fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS1 hp)
      have hpf2 := hpf_eq S2 fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS2 hp)
      rw [← hpf1, ← hpf2, heq]
    · intro r hr
      have hr_dvd : r ∣ d := (Nat.mem_divisors.mp hr).1
      have hr_sq : Squarefree r := hd.squarefree_of_dvd hr_dvd
      refine ⟨r.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hr_dvd hd0),
        Nat.prod_primeFactors_of_squarefree hr_sq⟩
    · intro S hS
      rw [hpf_eq S fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)]
  rw [hbij, Finset.prod_one_add]
theorem totient_eq_prod_sub_one_of_squarefree {r : ℕ} (hr : Squarefree r) :
    (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hr
  have hnat : r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
    conv_lhs => rw [← hprod]
    generalize hS : r.primeFactors = S
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS ▸ hp)
    clear hprod hS hr r
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      have ha : a.Prime := hpr a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
      have hcop : a.Coprime (∏ p ∈ s, p) := ha.coprime_iff_not_dvd.mpr fun hd => by
        obtain ⟨q, hq, haq⟩ := prime_dvd_finset_prod ha hd
        have heq := (Nat.prime_dvd_prime_iff_eq ha (hs q hq)).mp haq
        exact has (heq ▸ hq)
      rw [Finset.prod_insert has, Finset.prod_insert has, Nat.totient_mul hcop, Nat.totient_prime ha, ih hs]
  rw [hnat, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]
end SwitchedSourceAndSieveProto
