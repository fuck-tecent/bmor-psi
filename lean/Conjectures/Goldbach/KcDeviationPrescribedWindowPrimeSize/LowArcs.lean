import Conjectures.Goldbach.KcDeviationPrescribedWindowPrimeSize.FareyModel

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcPWPS

-- =========================================================================
-- Section 4: Short-interval prime sum W2 and low-arc pointwise lower bound
-- =========================================================================

def W2 (L U : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc L U, (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * α)

def V2 (L U : ℕ) (η : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc L U, e ((m : ℝ) * η)

lemma continuous_W2 (L U : ℕ) : Continuous (W2 L U) := by
  unfold W2
  exact continuous_sum_finset _ _ fun m _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma W2_periodic (L U : ℕ) : Function.Periodic (W2 L U) 1 := by
  intro α; unfold W2
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1; rw [mul_add, mul_one, ← Int.cast_natCast m, e_periodic]

lemma continuous_V2 (L U : ℕ) : Continuous (V2 L U) := by
  unfold V2
  exact continuous_sum_finset _ _ fun m _ =>
    continuous_e.comp (continuous_const.mul continuous_id)

lemma norm_V2_le (L U : ℕ) (η : ℝ) : ‖V2 L U η‖ ≤ ((Finset.Icc L U).card : ℝ) := by
  unfold V2
  calc ‖∑ m ∈ Finset.Icc L U, e ((m : ℝ) * η)‖
      ≤ ∑ m ∈ Finset.Icc L U, ‖e ((m : ℝ) * η)‖ := norm_sum_le _ _
    _ = ((Finset.Icc L U).card : ℝ) := by simp [norm_e]

lemma W2_sum_vonMangoldt_le (hGRH : GRHProp) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ L U : ℕ, 3 ≤ L → L ≤ U →
      ∑ m ∈ Finset.Icc L U, ArithmeticFunction.vonMangoldt m ≤
        ((U - L + 1 : ℕ) : ℝ) + 2 * C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 := by
  obtain ⟨C_g, hCg_pos, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C_g, hCg_pos, fun L U hL hLU => ?_⟩
  have h1 := hGrh 1 1 U one_pos (Nat.coprime_one_left 1) (by omega)
  have h2 := hGrh 1 1 (L - 1) one_pos (Nat.coprime_one_left 1) (by omega)
  simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h1 h2
  have hsub : Finset.range ((L - 1) + 1) ⊆ Finset.range (U + 1) := Finset.range_mono (by omega)
  have hsdiff : Finset.range (U + 1) \ Finset.range ((L - 1) + 1) = Finset.Icc L U := by
    ext m; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]; omega
  have hdiff : ∑ m ∈ Finset.Icc L U, ArithmeticFunction.vonMangoldt m =
      (∑ m ∈ Finset.range (U + 1), ArithmeticFunction.vonMangoldt m) -
      (∑ m ∈ Finset.range ((L - 1) + 1), ArithmeticFunction.vonMangoldt m) := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hU_sub : (U : ℝ) - ((L - 1 : ℕ) : ℝ) = ((U - L + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hLU, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]; ring
  have hsqrt_le : Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ Real.sqrt (U : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : L - 1 ≤ U))
  have hlog_le : (Real.log (2 * ((L - 1 : ℕ) : ℝ))) ^ 2 ≤ (Real.log (2 * (U : ℝ))) ^ 2 := by
    have hL1 : (2 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ L - 1)
    have hl1 : 0 ≤ Real.log (2 * ((L - 1 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
    have hlu : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (U : ℝ)) :=
      Real.log_le_log (by linarith) (by
        have : ((L - 1 : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ U)
        linarith)
    exact pow_le_pow_left₀ hl1 hlu 2
  have hb2 : C_g * Real.sqrt ((L - 1 : ℕ) : ℝ) * (Real.log (2 * ((L - 1 : ℕ) : ℝ))) ^ 2 ≤
      C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hCg_pos.le) hlog_le (sq_nonneg _) (by positivity)
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).1
  rw [hdiff]; linarith

lemma norm_W2_le_sum (L U : ℕ) (α : ℝ) :
    ‖W2 L U α‖ ≤ ∑ m ∈ Finset.Icc L U, ArithmeticFunction.vonMangoldt m := by
  unfold W2
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma W2_L2_le {L U : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U) :
    ∫ α in (0 : ℝ)..1, ‖W2 L U α‖ ^ 2 ≤
      (∑ m ∈ Finset.Icc L U, ArithmeticFunction.vonMangoldt m) * Real.log (U : ℝ) := by
  have hparseval : ∫ α in (0 : ℝ)..1, ‖W2 L U α‖ ^ 2 =
      ∑ m ∈ Finset.Icc L U, (ArithmeticFunction.vonMangoldt m) ^ 2 := by
    have hC : (((∫ α in (0 : ℝ)..1, ‖W2 L U α‖ ^ 2 : ℝ) : ℂ)) =
        ∑ m ∈ Finset.Icc L U, ((ArithmeticFunction.vonMangoldt m ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      have hpt : ∀ α : ℝ, ((‖W2 L U α‖ ^ 2 : ℝ) : ℂ) =
          ∑ m₁ ∈ Finset.Icc L U, ∑ m₂ ∈ Finset.Icc L U,
            ((ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ : ℝ) : ℂ) *
              e ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * α) := by
        intro α
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        unfold W2
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← e_neg, Complex.ofReal_mul]
        have hex : e ((m₁ : ℝ) * α) * e (-((m₂ : ℝ) * α)) = e ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * α) := by
          rw [← e_add]; congr 1; push_cast; ring
        calc _ = (ArithmeticFunction.vonMangoldt m₁ : ℂ) * (ArithmeticFunction.vonMangoldt m₂ : ℂ) *
              (e ((m₁ : ℝ) * α) * e (-((m₂ : ℝ) * α))) := by ring
          _ = _ := by rw [hex]
      simp_rw [hpt]
      have hint2 : ∀ m₁ m₂ : ℕ, IntervalIntegrable
          (fun α : ℝ => ((ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ : ℝ) : ℂ) *
            e ((((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * α)) volume 0 1 := fun _ _ =>
        (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral_sum_finset _ _ 0 1 fun m₁ _ =>
        intervalIntegrable_sum_finset _ _ 0 1 fun m₂ _ => hint2 m₁ m₂]
      refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
      rw [intervalIntegral_sum_finset _ _ 0 1 fun m₂ _ => hint2 m₁ m₂]
      simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
      rw [Finset.sum_eq_single m₁]
      · simp [sq]
      · intro m₂ _ hne; rw [if_neg (by omega), mul_zero]
      · intro hnot; exact absurd hm₁ hnot
    have hre := congrArg Complex.re hC
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
  rw [hparseval, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmI := Finset.mem_Icc.mp hm
  have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (U : ℝ) :=
    (ArithmeticFunction.vonMangoldt_le_log (n := m)).trans
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmI.2))
  rw [sq]
  exact mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg

/-- Discrete Abel summation of `GrhProgressionError` on `W2 L U (c / r + η)`. -/
lemma W2_major_approx (hGRH : GRHProp) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ (L U r c : ℕ) (η : ℝ),
      100 ≤ U → 3 ≤ L → L ≤ U → 1 ≤ r → r ≤ U → Nat.Coprime c r →
      ‖W2 L U ((c : ℝ) / (r : ℝ) + η) -
        (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * V2 L U η‖ ≤
        (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2) +
          4 * (Real.log (U : ℝ)) ^ 2 := by
  obtain ⟨C_g, hCg_pos, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C_g, hCg_pos, ?_⟩
  intro L U r c η hU100 hL3 hLU hr1 hrU hcop
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have htot_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
  -- Split W2 into coprime and non-coprime parts
  let W2_cop : ℂ := ∑ m ∈ (Finset.Icc L U).filter (fun m => Nat.Coprime m r),
    (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * ((c : ℝ) / (r : ℝ) + η))
  let W2_bad : ℂ := ∑ m ∈ (Finset.Icc L U).filter (fun m => ¬ Nat.Coprime m r),
    (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * ((c : ℝ) / (r : ℝ) + η))
  have hW2_split : W2 L U ((c : ℝ) / (r : ℝ) + η) = W2_cop + W2_bad := by
    unfold W2 W2_cop W2_bad
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbad_le : ‖W2_bad‖ ≤ 4 * (Real.log (U : ℝ)) ^ 2 := by
    have h1 : ‖W2_bad‖ ≤ ∑ m ∈ (Finset.Icc L U).filter (fun m => ¬ Nat.Coprime m r),
        ArithmeticFunction.vonMangoldt m := by
      unfold W2_bad
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hsub : (Finset.Icc L U).filter (fun m => ¬ Nat.Coprime m r) ⊆
        (Finset.Icc 1 (4 * U)).filter (fun m => ¬ Nat.Coprime m r) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc (by omega) (by omega))
    exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg).trans (euler_loss_sum_le hU100 hr1 hrU))
  -- Express (μ(r)/φ(r)) * V2 as ∑_{a coprime r} e(c * a / r) * (1/φ(r)) * V2
  let Rset : Finset ℕ := (Finset.range r).filter (fun a => Nat.Coprime a r)
  have hRcard : Rset.card = Nat.totient r := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext a; simp [Rset, Nat.coprime_comm]
  have hram_c : ∑ a ∈ Rset, e (((a * c : ℕ) : ℝ) / (r : ℝ)) = (ArithmeticFunction.moebius r : ℂ) := by
    have h1 : ∑ a ∈ Rset, e (((a * c : ℕ) : ℝ) / (r : ℝ)) = ramanujanSum r c := by
      unfold ramanujanSum Rset
      refine Finset.sum_bij (fun a _ => if a = 0 then r else a) (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ heq => ?_)
        (fun b hb => ⟨b % r, ?_, ?_⟩) (fun a ha => ?_)
      · have hf := Finset.mem_filter.mp ha
        have har := Finset.mem_range.mp hf.1
        split_ifs with h0
        · subst h0; have hr_eq : r = 1 := (Nat.coprime_zero_left r).mp hf.2
          rw [hr_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hf.2⟩
      · have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
        split_ifs at heq <;> omega
      · have hf := Finset.mem_filter.mp hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b hr1), ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hf.2.gcd_eq_one
      · have hf := Finset.mem_filter.mp hb
        have hbI := Finset.mem_Icc.mp hf.1
        split_ifs with h0
        · have hdvd : r ∣ b := Nat.dvd_of_mod_eq_zero h0
          have := Nat.le_of_dvd hbI.1 hdvd; omega
        · have hne : b ≠ r := fun he => h0 (by rw [he, Nat.mod_self])
          exact Nat.mod_eq_of_lt (by omega)
      · have hf := Finset.mem_filter.mp ha
        split_ifs with h0
        · subst h0; have hr_eq : r = 1 := (Nat.coprime_zero_left r).mp hf.2
          rw [hr_eq]
          simp only [Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, one_mul, div_one, e_zero]
          rw [← Int.cast_natCast c, e_int]
        · rfl
    rw [h1, ramanujanSum_eq_moebius_sum hr1 c]
    have h1r : 1 ∈ r.divisors := Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d hd hne
      have hdr := (Nat.mem_divisors.mp hd).1
      rw [if_neg fun hdc => hne (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdc hdr))]
    · intro hnot; exact absurd h1r hnot
  have hW2cop_eq : W2_cop =
      ∑ a ∈ Rset, e (((a * c : ℕ) : ℝ) / (r : ℝ)) *
        ∑ m ∈ (Finset.Icc L U).filter (fun m => m % r = a),
          (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * η) := by
    unfold W2_cop
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % r) (t := Rset)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have har : a < r := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      rw [Finset.mul_sum]
      have hflt : ((Finset.Icc L U).filter (fun m => Nat.Coprime m r)).filter (fun m => m % r = a) =
          (Finset.Icc L U).filter (fun m => m % r = a) := by
        ext m; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          have hca : Nat.Coprime a r := (Finset.mem_filter.mp ha).2
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h3]
          exact hca.gcd_eq_one
      rw [hflt]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmod : m % r = a := (Finset.mem_filter.mp hm).2
      have hdiv : (m : ℝ) = (a : ℝ) + (r : ℝ) * ((m / r : ℕ) : ℝ) := by
        have := (Nat.mod_add_div m r).symm; rw [hmod] at this; exact_mod_cast this
      have he1 : e ((m : ℝ) * ((c : ℝ) / (r : ℝ) + η)) =
          e (((a * c : ℕ) : ℝ) / (r : ℝ)) * e ((m : ℝ) * η) := by
        rw [mul_add, e_add]
        congr 1
        set sh : ℤ := (((m / r) * c : ℕ) : ℤ)
        have harg : (m : ℝ) * ((c : ℝ) / (r : ℝ)) = (((a * c : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
          dsimp only [sh]; rw [hdiv, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
          field_simp [hrpos.ne']
        rw [harg, e_periodic]
      rw [he1]; ring
    · intro m hm
      have hcop_m := (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hr1), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop_m.gcd_eq_one
  have hmain_eq : (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * V2 L U η =
      ∑ a ∈ Rset, e (((a * c : ℕ) : ℝ) / (r : ℝ)) * ((1 / (Nat.totient r : ℂ)) * V2 L U η) := by
    rw [← Finset.sum_mul, hram_c, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]; ring
  -- Bound each residue class a ∈ Rset via discrete Abel summation
  set B_grh : ℝ := C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2
  have hclass_bd : ∀ a ∈ Rset,
      ‖(∑ m ∈ (Finset.Icc L U).filter (fun m => m % r = a),
          (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * η)) -
        (1 / (Nat.totient r : ℂ)) * V2 L U η‖ ≤
      (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) * B_grh := by
    intro a ha
    have ha_cop : Nat.Coprime a r := (Finset.mem_filter.mp ha).2
    have ha_lt : a < r := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    let E (k : ℕ) : ℝ :=
      (∑ j ∈ (Finset.range (k + 1)).filter (fun j => j % r = a % r), ArithmeticFunction.vonMangoldt j) -
      (k : ℝ) / (Nat.totient r : ℝ)
    have hE_bd : ∀ k : ℕ, L - 1 ≤ k → k ≤ U → |E k| ≤ B_grh := by
      intro k hkL hkU
      have h1 := hGrh r a k hr1 ha_cop (by omega)
      refine h1.trans ?_
      have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt (U : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hkU)
      have hlog : (Real.log (2 * (r : ℝ) * (k : ℝ))) ^ 2 ≤ (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hnn : 0 ≤ Real.log (2 * (r : ℝ) * (k : ℝ)) := Real.log_nonneg (by nlinarith)
        have hle : Real.log (2 * (r : ℝ) * (k : ℝ)) ≤ Real.log (2 * (r : ℝ) * (U : ℝ)) :=
          Real.log_le_log (by positivity) (by
            have hkU' : (k : ℝ) ≤ (U : ℝ) := by exact_mod_cast hkU
            nlinarith)
        exact pow_le_pow_left₀ hnn hle 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hCg_pos.le) hlog (sq_nonneg _) (by positivity)
    have hstep_E : ∀ m : ℕ, 1 ≤ m →
        ((if m % r = a then ArithmeticFunction.vonMangoldt m else 0) - 1 / (Nat.totient r : ℝ)) =
        E m - E (m - 1) := by
      intro m hm1
      dsimp only [E]
      have ha_mod : a % r = a := Nat.mod_eq_of_lt ha_lt
      have hrange : (Finset.range (m + 1)).filter (fun j => j % r = a % r) =
          if m % r = a then insert m ((Finset.range m).filter (fun j => j % r = a % r))
          else (Finset.range m).filter (fun j => j % r = a % r) := by
        rw [Finset.range_add_one, Finset.filter_insert, ha_mod]
      have hsub_eq : m - 1 + 1 = m := by omega
      rw [hsub_eq, hrange]
      have hcast_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub hm1
      rw [hcast_m]
      split_ifs with hmr
      · rw [Finset.sum_insert (by simp)]; field_simp [htot_pos.ne']; ring
      · field_simp [htot_pos.ne']; ring
    -- Rewrite LHS as ∑_{m=L}^U (E m - E (m - 1)) * e(m η)
    have hLHS_eq :
        (∑ m ∈ (Finset.Icc L U).filter (fun m => m % r = a),
          (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * η)) -
        (1 / (Nat.totient r : ℂ)) * V2 L U η =
        ∑ m ∈ Finset.Icc L U, (((E m - E (m - 1) : ℝ) : ℂ) * e ((m : ℝ) * η)) := by
      unfold V2
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [← hstep_E m hm1, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      split_ifs <;> simp <;> ring
    rw [hLHS_eq]
    -- Discrete summation by parts: ∑_{m=L}^U (E m - E(m-1)) e(m η) =
    --   E U * e(U η) - E(L-1) * e(L η) + ∑_{m=L}^{U-1} E m * (e(m η) - e((m+1) η))
    have habel : ∀ k : ℕ, L ≤ k →
        ∑ m ∈ Finset.Icc L k, (((E m - E (m - 1) : ℝ) : ℂ) * e ((m : ℝ) * η)) =
        (E k : ℂ) * e ((k : ℝ) * η) - (E (L - 1) : ℂ) * e ((L : ℝ) * η) +
        ∑ m ∈ Finset.Ico L k, (E m : ℂ) * (e ((m : ℝ) * η) - e (((m + 1 : ℕ) : ℝ) * η)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp [sub_mul]
      | succ j hj ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hj, Nat.add_sub_cancel]
        push_cast; ring
    rw [habel U hLU]
    have h1 : ‖(E U : ℂ) * e ((U : ℝ) * η)‖ ≤ B_grh := by
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hE_bd U (by omega) le_rfl
    have h2 : ‖(E (L - 1) : ℂ) * e ((L : ℝ) * η)‖ ≤ B_grh := by
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hE_bd (L - 1) le_rfl (by omega)
    have h3 : ‖∑ m ∈ Finset.Ico L U, (E m : ℂ) * (e ((m : ℝ) * η) - e (((m + 1 : ℕ) : ℝ) * η))‖ ≤
        (2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) * B_grh := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m ∈ Finset.Ico L U,
          ‖(E m : ℂ) * (e ((m : ℝ) * η) - e (((m + 1 : ℕ) : ℝ) * η))‖ ≤
          (2 * Real.pi * |η|) * B_grh := by
        intro m hm
        have hmI := Finset.mem_Ico.mp hm
        have hdiff_e : ‖e ((m : ℝ) * η) - e (((m + 1 : ℕ) : ℝ) * η)‖ ≤ 2 * Real.pi * |η| := by
          have hfac : e ((m : ℝ) * η) - e (((m + 1 : ℕ) : ℝ) * η) = e ((m : ℝ) * η) * (1 - e η) := by
            rw [mul_sub, mul_one, ← e_add]; congr 2; push_cast; ring
          rw [hfac, norm_mul, norm_e, one_mul, norm_one_sub_e]
          have hsin := Real.abs_sin_le_abs (x := Real.pi * η)
          rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hEm := hE_bd m (by omega) (by omega)
        calc |E m| * ‖e ((m : ℝ) * η) - e (((m + 1 : ℕ) : ℝ) * η)‖
            ≤ B_grh * (2 * Real.pi * |η|) := mul_le_mul hEm hdiff_e (norm_nonneg _) (by positivity)
          _ = (2 * Real.pi * |η|) * B_grh := by ring
      calc _ ≤ ∑ _m ∈ Finset.Ico L U, (2 * Real.pi * |η|) * B_grh := Finset.sum_le_sum hterm
        _ = ((Finset.Ico L U).card : ℝ) * ((2 * Real.pi * |η|) * B_grh) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) * B_grh := by rw [Nat.card_Ico]; ring
    refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    linarith [h1, h2, h3]
  -- Combine W2_cop - main and W2_bad
  have hdiff_eq : W2 L U ((c : ℝ) / (r : ℝ) + η) -
      (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * V2 L U η =
      (W2_cop - (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * V2 L U η) + W2_bad := by
    rw [hW2_split]; ring
  rw [hdiff_eq]
  have hcop_bd : ‖W2_cop - (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * V2 L U η‖ ≤
      (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) * B_grh := by
    rw [hW2cop_eq, hmain_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ Rset, ‖e (((a * c : ℕ) : ℝ) / (r : ℝ)) *
            (∑ m ∈ (Finset.Icc L U).filter (fun m => m % r = a),
              (ArithmeticFunction.vonMangoldt m : ℂ) * e ((m : ℝ) * η)) -
            e (((a * c : ℕ) : ℝ) / (r : ℝ)) * ((1 / (Nat.totient r : ℂ)) * V2 L U η)‖
        ≤ ∑ _a ∈ Rset, (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) * B_grh := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [← mul_sub, norm_mul, norm_e, one_mul]
          exact hclass_bd a ha
      _ = (Rset.card : ℝ) * ((2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) * B_grh) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) * B_grh := by
          rw [hRcard]; ring
  exact (norm_add_le _ _).trans (add_le_add hcop_bd hbad_le)

lemma norm_vSum_le_inv_sq {X : ℕ} (hX : 100 ≤ X) {η : ℝ} (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖vSum X η‖ ≤ 5 / (2 * (X : ℝ) * η ^ 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsin := sin_pi_ge_two_mul hη
  have hηpos : 0 < |η| := abs_pos.mpr hη0
  have hsin_ne : Real.sin (Real.pi * η) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hsin; linarith
  have h1 := norm_vSum_le_inv_sin_sq hX hsin_ne
  have hsq : 4 * η ^ 2 ≤ |Real.sin (Real.pi * η)| ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsin 2
    rw [mul_pow, sq_abs] at this; linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma int_vSum_tail_le {X : ℕ} (hX : 100 ≤ X) {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ ≤ 1 / 2) :
    ∫ η in τ..(1 / 2 : ℝ), ‖vSum X η‖ ≤ 5 / (2 * (X : ℝ) * τ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hint_rhs : IntervalIntegrable (fun η : ℝ => 5 / (2 * (X : ℝ) * η ^ 2)) volume τ (1 / 2) := by
    refine (ContinuousOn.div continuousOn_const (continuousOn_const.mul (continuousOn_id.pow 2)) fun η hη => ?_).intervalIntegrable_of_Icc hτ2
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hXpos.ne') (pow_ne_zero 2 (lt_of_lt_of_le hτ0 hη.1).ne')
  have hm := intervalIntegral.integral_mono_on hτ2 ((continuous_vSum X).norm.intervalIntegrable τ (1 / 2))
    hint_rhs fun η hη => norm_vSum_le_inv_sq hX (lt_of_lt_of_le hτ0 hη.1).ne' (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩)
  have hftc : ∫ η in τ..(1 / 2 : ℝ), 5 / (2 * (X : ℝ) * η ^ 2) = 5 / (2 * (X : ℝ) * τ) - 5 / (X : ℝ) := by
    have hderiv : ∀ η ∈ Set.uIcc τ (1 / 2 : ℝ),
        HasDerivAt (fun u : ℝ => -(5 / (2 * (X : ℝ) * u))) (5 / (2 * (X : ℝ) * η ^ 2)) η := by
      intro η hη
      rw [Set.uIcc_of_le hτ2] at hη
      have hηne : η ≠ 0 := (lt_of_lt_of_le hτ0 hη.1).ne'
      have h1 := ((hasDerivAt_inv hηne).const_mul (5 / (2 * (X : ℝ)))).neg
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
        dsimp only [Pi.neg_apply]; simp only [div_eq_mul_inv]; ring)).congr_deriv ?_
      field_simp [hXpos.ne', hηne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
    field_simp [hXpos.ne', hτ0.ne']; ring
  have hpos : (0 : ℝ) ≤ 5 / (X : ℝ) := by positivity
  linarith

lemma int_vSum_core_bounds {X : ℕ} (hX : 100 ≤ X) {τ : ℝ} (hτ_lo : 1 / (X : ℝ) ≤ τ) (hτ_hi : τ ≤ 1 / 2) :
    (∫ η in (-τ)..τ, ‖vSum X η‖) ≤ 10 ∧
    (∫ η in (-τ)..τ, ‖vSum X η‖ * ((X : ℝ) * |η|)) ≤ 10 * (1 + Real.log ((X : ℝ) * τ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ_lo
  have h1X_pos : (0 : ℝ) < 1 / (X : ℝ) := by positivity
  have hv_even : ∀ η : ℝ, ‖vSum X (-η)‖ = ‖vSum X η‖ := fun η => by
    unfold vSum
    have hconj : ∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * -η) =
        starRingEnd ℂ (∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * η)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun n _ => by rw [map_mul, Complex.conj_ofReal, mul_neg, e_neg]
    rw [hconj, Complex.norm_conj]
  -- Split [-τ, τ] by evenness into 2 * ∫_0^τ
  have heven_int : ∀ g : ℝ → ℝ, Continuous g → (∀ η, g (-η) = g η) →
      ∫ η in (-τ)..τ, g η = 2 * ∫ η in (0 : ℝ)..τ, g η := by
    intro g hg hge
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-τ) 0) (hg.intervalIntegrable 0 τ)]
    have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := τ) g
    simp only [neg_zero] at hcomp
    have hrew : ∫ η in (0 : ℝ)..τ, g (-η) = ∫ η in (0 : ℝ)..τ, g η :=
      intervalIntegral.integral_congr fun η _ => hge η
    rw [← hcomp, hrew]; ring
  constructor
  · rw [heven_int (fun η => ‖vSum X η‖) (continuous_vSum X).norm hv_even]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_vSum X).norm.intervalIntegrable 0 (1 / (X : ℝ)))
      ((continuous_vSum X).norm.intervalIntegrable (1 / (X : ℝ)) τ)]
    have h1 : ∫ η in (0 : ℝ)..(1 / (X : ℝ)), ‖vSum X η‖ ≤ 1 := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) h1X_pos.le
        ((continuous_vSum X).norm.intervalIntegrable (μ := volume) 0 (1 / (X : ℝ))) intervalIntegrable_const
        fun η _ => norm_vSum_le_X X η
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      exact hm.trans_eq (by field_simp [hXpos.ne'])
    have h2 : ∫ η in (1 / (X : ℝ))..τ, ‖vSum X η‖ ≤ 5 / 2 := by
      have hm := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hτ_lo hτ_hi
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((continuous_vSum X).norm.intervalIntegrable (μ := volume) (1 / (X : ℝ)) (1 / 2))
      have ht := int_vSum_tail_le hX h1X_pos (by linarith)
      have hcancel : 5 / (2 * (X : ℝ) * (1 / (X : ℝ))) = 5 / 2 := by field_simp [hXpos.ne']
      linarith
    linarith
  · have hcont2 : Continuous (fun η : ℝ => ‖vSum X η‖ * ((X : ℝ) * |η|)) :=
      (continuous_vSum X).norm.mul (continuous_const.mul continuous_abs)
    rw [heven_int (fun η => ‖vSum X η‖ * ((X : ℝ) * |η|)) hcont2
      (fun η => by rw [hv_even, abs_neg])]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont2.intervalIntegrable (μ := volume) 0 (1 / (X : ℝ)))
      (hcont2.intervalIntegrable (μ := volume) (1 / (X : ℝ)) τ)]
    have h1 : ∫ η in (0 : ℝ)..(1 / (X : ℝ)), ‖vSum X η‖ * ((X : ℝ) * |η|) ≤ 1 := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) h1X_pos.le
        (hcont2.intervalIntegrable (μ := volume) 0 (1 / (X : ℝ)))
        intervalIntegrable_const fun η hη => by
          rw [abs_of_nonneg hη.1]
          have hXη : (X : ℝ) * η ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hη.2 hXpos.le
            rwa [mul_one_div_cancel hXpos.ne'] at this
          calc ‖vSum X η‖ * ((X : ℝ) * η) ≤ (X : ℝ) * 1 :=
                mul_le_mul (norm_vSum_le_X X η) hXη (mul_nonneg hXpos.le hη.1) hXpos.le
            _ = (X : ℝ) := mul_one _
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      exact hm.trans_eq (by field_simp [hXpos.ne'])
    have h2 : ∫ η in (1 / (X : ℝ))..τ, ‖vSum X η‖ * ((X : ℝ) * |η|) ≤ (5 / 2) * Real.log ((X : ℝ) * τ) := by
      have hint_inv : IntervalIntegrable (fun η : ℝ => (5 / 2 : ℝ) * η⁻¹) volume (1 / (X : ℝ)) τ := by
        refine (ContinuousOn.mul continuousOn_const (continuousOn_inv₀.mono fun η hη => ?_)).intervalIntegrable_of_Icc hτ_lo
        exact (lt_of_lt_of_le h1X_pos hη.1).ne'
      have hm := intervalIntegral.integral_mono_on (μ := volume) hτ_lo
        (hcont2.intervalIntegrable (μ := volume) (1 / (X : ℝ)) τ)
        hint_inv fun η hη => by
          have hηpos : 0 < η := lt_of_lt_of_le h1X_pos hη.1
          rw [abs_of_pos hηpos]
          have hv := norm_vSum_le_inv_sq hX hηpos.ne' (abs_le.mpr ⟨by linarith, hη.2.trans hτ_hi⟩)
          calc ‖vSum X η‖ * ((X : ℝ) * η) ≤ (5 / (2 * (X : ℝ) * η ^ 2)) * ((X : ℝ) * η) :=
                mul_le_mul_of_nonneg_right hv (by positivity)
            _ = (5 / 2 : ℝ) * η⁻¹ := by field_simp [hXpos.ne', hηpos.ne']
      have hftc : ∫ η in (1 / (X : ℝ))..τ, (5 / 2 : ℝ) * η⁻¹ = (5 / 2 : ℝ) * Real.log ((X : ℝ) * τ) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h1X_pos hτ0]
        congr 1; field_simp [hXpos.ne']
      linarith
    have hlog_nn : 0 ≤ Real.log ((X : ℝ) * τ) := by
      apply Real.log_nonneg
      have := mul_le_mul_of_nonneg_left hτ_lo hXpos.le
      rwa [mul_one_div_cancel hXpos.ne'] at this
    linarith

lemma sum_tentW_ge {X : ℕ} (hX : 100 ≤ X) :
    (1 / 8 : ℝ) * (X : ℝ) ≤ ∑ m ∈ Finset.Icc 1 X, tentW ((m : ℝ) / (X : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let lo : ℕ := ⌈(7 / 20 : ℝ) * (X : ℝ)⌉₊
  let hi : ℕ := ⌊(13 / 20 : ℝ) * (X : ℝ)⌋₊
  have hlo1 : 1 ≤ lo := by
    dsimp only [lo]; exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.le_ceil ((7 / 20 : ℝ) * (X : ℝ)); rw [h0] at this; norm_num at this; linarith)
  have hhiX : hi ≤ X := Nat.floor_le_of_le (by linarith)
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 X := Finset.Icc_subset_Icc hlo1 hhiX
  have hterm : ∀ m ∈ Finset.Icc lo hi, (1 / 2 : ℝ) ≤ tentW ((m : ℝ) / (X : ℝ)) := by
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have h1 : (7 / 20 : ℝ) * (X : ℝ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmI.1)
    have h2 : (m : ℝ) ≤ (13 / 20 : ℝ) * (X : ℝ) :=
      (by exact_mod_cast hmI.2 : (m : ℝ) ≤ (hi : ℝ)).trans (Nat.floor_le (by positivity))
    have h1' : 7 / 20 ≤ (m : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr h1
    have h2' : (m : ℝ) / (X : ℝ) ≤ 13 / 20 := (div_le_iff₀ hXpos).mpr h2
    have habs : |(m : ℝ) / (X : ℝ) - 1 / 2| ≤ 3 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold tentW; exact le_trans (by linarith) (le_max_right _ _)
  have hcard : (1 / 4 : ℝ) * (X : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
    have hlo_le : (lo : ℝ) ≤ (7 / 20 : ℝ) * (X : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hhi_ge : (13 / 20 : ℝ) * (X : ℝ) - 1 ≤ (hi : ℝ) := by
      linarith [Nat.lt_floor_add_one ((13 / 20 : ℝ) * (X : ℝ))]
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlo_le_hi : lo ≤ hi := by
      have : (lo : ℝ) ≤ (hi : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.card_Icc]
    have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]; linarith
  calc (1 / 8 : ℝ) * (X : ℝ)
      = ((1 / 4 : ℝ) * (X : ℝ)) * (1 / 2 : ℝ) := by ring
    _ ≤ ((Finset.Icc lo hi).card : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ = ∑ _m ∈ Finset.Icc lo hi, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Icc lo hi, tentW ((m : ℝ) / (X : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 X, tentW ((m : ℝ) / (X : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => tentW_nonneg _

/-- Exact Fourier coefficient of `P X * W2 L U` equals `∑_{p ∈ Icc 1 X} tentW(p/X) Λ(p) Λ(n - p)`
when `L + X ≤ n ≤ U`. -/
lemma coef_P_mul_W2 {X L U n : ℕ} (hnL : L + X ≤ n) (hnU : n ≤ U) :
    ∫ α in (0 : ℝ)..1, P X α * W2 L U α * e (-((n : ℝ) * α)) =
      ((∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (n - p) : ℝ) : ℂ) := by
  have hpt : ∀ α : ℝ, P X α * W2 L U α * e (-((n : ℝ) * α)) =
      ∑ p ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc L U,
        ((tentW ((p : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt p *
          ArithmeticFunction.vonMangoldt q : ℝ) : ℂ) *
          e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * α) := by
    intro α; unfold P W2
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hex : e ((p : ℝ) * α) * e ((q : ℝ) * α) * e (-((n : ℝ) * α)) =
        e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add, ← e_add]; congr 1; push_cast; ring
    simp only [Complex.ofReal_mul]
    rw [← hex]; ring
  simp_rw [hpt]
  have hint2 : ∀ p q : ℕ, IntervalIntegrable
      (fun α : ℝ => ((tentW ((p : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt p *
        ArithmeticFunction.vonMangoldt q : ℝ) : ℂ) *
        e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) volume 0 1 := fun _ _ =>
    (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral_sum_finset _ _ 0 1 fun p _ =>
    intervalIntegrable_sum_finset _ _ 0 1 fun q _ => hint2 p q, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpI := Finset.mem_Icc.mp hp
  rw [intervalIntegral_sum_finset _ _ 0 1 fun q _ => hint2 p q]
  simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
  have hmem : n - p ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (n - p)]
  · rw [if_pos (by omega), mul_one]
  · intro q _ hne; rw [if_neg (by omega), mul_zero]
  · intro hnot; exact absurd hmem hnot

/-- Exact Fourier integral of `vSum X * V2 L U` over `[-1/2, 1/2]`. -/
lemma int_vSum_mul_V2_full {X L U n : ℕ} (hnL : L + X ≤ n) (hnU : n ≤ U) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), vSum X η * V2 L U η * e (-((n : ℝ) * η)) =
      ((∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
  have hper : Function.Periodic (fun η => vSum X η * V2 L U η * e (-((n : ℝ) * η))) 1 := fun η => by
    dsimp only; unfold vSum V2
    have h1 : ∀ m ∈ Finset.Icc 1 X, e ((m : ℝ) * (η + 1)) = e ((m : ℝ) * η) := fun m _ => by
      rw [mul_add, mul_one, ← Int.cast_natCast m, e_periodic]
    have h2 : ∀ m ∈ Finset.Icc L U, e ((m : ℝ) * (η + 1)) = e ((m : ℝ) * η) := fun m _ => by
      rw [mul_add, mul_one, ← Int.cast_natCast m, e_periodic]
    have h3 : e (-((n : ℝ) * (η + 1))) = e (-((n : ℝ) * η)) := by
      rw [show -((n : ℝ) * (η + 1)) = -((n : ℝ) * η) + ((-n : ℤ) : ℝ) by push_cast; ring, e_periodic]
    have hs1 : ∑ m ∈ Finset.Icc 1 X, (tentW ((m : ℝ) / (X : ℝ)) : ℂ) * e ((m : ℝ) * (η + 1)) =
        ∑ m ∈ Finset.Icc 1 X, (tentW ((m : ℝ) / (X : ℝ)) : ℂ) * e ((m : ℝ) * η) :=
      Finset.sum_congr rfl fun m hm => by rw [h1 m hm]
    have hs2 : ∑ m ∈ Finset.Icc L U, e ((m : ℝ) * (η + 1)) = ∑ m ∈ Finset.Icc L U, e ((m : ℝ) * η) :=
      Finset.sum_congr rfl fun m hm => by rw [h2 m hm]
    rw [hs1, hs2, h3]
  have hsh := hper.intervalIntegral_add_eq (-(1 / 2)) 0
  have htop : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [htop, zero_add] at hsh
  rw [hsh]
  have hpt : ∀ η : ℝ, vSum X η * V2 L U η * e (-((n : ℝ) * η)) =
      ∑ p ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc L U,
        (tentW ((p : ℝ) / (X : ℝ)) : ℂ) * e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * η) := by
    intro η; unfold vSum V2
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hex : e ((p : ℝ) * η) * e ((q : ℝ) * η) * e (-((n : ℝ) * η)) =
        e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * η) := by
      rw [← e_add, ← e_add]; congr 1; push_cast; ring
    calc _ = (tentW ((p : ℝ) / (X : ℝ)) : ℂ) *
            (e ((p : ℝ) * η) * e ((q : ℝ) * η) * e (-((n : ℝ) * η))) := by ring
      _ = _ := by rw [hex]
  simp_rw [hpt]
  have hint2 : ∀ p q : ℕ, IntervalIntegrable
      (fun η : ℝ => (tentW ((p : ℝ) / (X : ℝ)) : ℂ) *
        e ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * η)) volume 0 1 := fun _ _ =>
    (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral_sum_finset _ _ 0 1 fun p _ =>
    intervalIntegrable_sum_finset _ _ 0 1 fun q _ => hint2 p q, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpI := Finset.mem_Icc.mp hp
  rw [intervalIntegral_sum_finset _ _ 0 1 fun q _ => hint2 p q]
  simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
  have hmem : n - p ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (n - p)]
  · rw [if_pos (by omega), mul_one]
  · intro q _ hne; rw [if_neg (by omega), mul_zero]
  · intro hnot; exact absurd hmem hnot

set_option maxHeartbeats 800000 in
/-- Low-arc pointwise lower bound: for even `n ∈ [L + X, U]` with `Q0 ≤ Q_F`, `τ = 5000 Q0 / X ≤ 1 / (2 Q0 Q_F)`,
`Re (∫_0^1 M1Low * W2 * e(-n α)) ≥ (1 / 12) * X`. -/
lemma low_arc_pointwise_lower (C_g : ℝ) (hCg_pos : 0 < C_g)
    (hW2_approx : ∀ (L U r c : ℕ) (η : ℝ),
      100 ≤ U → 3 ≤ L → L ≤ U → 1 ≤ r → r ≤ U → Nat.Coprime c r →
      ‖W2 L U ((c : ℝ) / (r : ℝ) + η) -
        (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * V2 L U η‖ ≤
        (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2) +
          4 * (Real.log (U : ℝ)) ^ 2)
    {X L U Q_F Q0 n : ℕ} (hX100 : 100 ≤ X) (hL3 : 3 ≤ L) (hU100 : 100 ≤ U)
    (hnL : L + X ≤ n) (hnU : n ≤ U) (hneven : Even n)
    (hQ0 : 2 ≤ Q0) (hQ0F : Q0 ≤ Q_F) (hQ0U : Q0 ≤ U)
    (hUL_le : ((U - L + 1 : ℕ) : ℝ) ≤ 4 * (X : ℝ))
    (hW2_sup : ∀ α : ℝ, ‖W2 L U α‖ ≤ 6 * (X : ℝ))
    (hsep : 10000 * (Q0 : ℝ) ^ 2 * (Q_F : ℝ) ≤ (X : ℝ))
    (hcore_err :
      (Q0 : ℝ) ^ 2 * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
        (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2) +
        40 * (Real.log (U : ℝ)) ^ 2) ≤ (1 / 100 : ℝ) * (X : ℝ)) :
    (1 / 12 : ℝ) * (X : ℝ) ≤
      (∫ α in (0 : ℝ)..1, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))).re := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hQ0pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (show 0 < Q0 by omega)
  have hQF1 : 1 ≤ Q_F := by omega
  have hQFpos : (0 : ℝ) < (Q_F : ℝ) := by exact_mod_cast hQF1
  have hp := fareyArcs_props hQF1
  set τ : ℝ := 5000 * (Q0 : ℝ) / (X : ℝ)
  have hτ_pos : 0 < τ := by positivity
  have hτ_lo : 1 / (X : ℝ) ≤ τ := by
    dsimp only [τ]; apply div_le_div_of_nonneg_right _ hXpos.le
    have : (2 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0
    linarith
  have hτ_arc : ∀ r : ℕ, 1 ≤ r → r ≤ Q0 → τ ≤ 1 / (2 * (r : ℝ) * (Q_F : ℝ)) := by
    intro r hr1 hrQ0
    dsimp only [τ]
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hrQ0' : (r : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hrQ0
    rw [div_le_div_iff₀ hXpos (by positivity), one_mul]
    nlinarith [hsep, hQ0pos, hQFpos]
  have hτ_half : τ ≤ 1 / 2 := by
    have h1 := hτ_arc 1 le_rfl (by omega)
    have hQF1' : (1 : ℝ) ≤ (Q_F : ℝ) := by exact_mod_cast hQF1
    have : 1 / (2 * (1 : ℝ) * (Q_F : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact h1.trans this
  -- Shift integral from [0, 1] to [-1/(Q_F+1), 1 - 1/(Q_F+1)] and sum over fareyArcs Q_F
  obtain ⟨BM, _, hBM⟩ := norm_M1Per_le_const X Q_F (fun r => decide (r ≤ Q0))
  have hint_prod : ∀ a b : ℝ, IntervalIntegrable
      (fun α => M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))) volume a b := fun a b =>
    (intervalIntegrable_const (c := BM * (6 * (X : ℝ)))).mono_fun'
      (((measurable_M1Per X Q_F _).mul (continuous_W2 L U).measurable).mul
        (continuous_e.comp (continuous_const.mul continuous_id).neg).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by
        dsimp only
        rw [norm_mul, norm_mul, norm_e, mul_one]
        exact mul_le_mul (hBM α) (hW2_sup α) (norm_nonneg _) ((norm_nonneg _).trans (hBM 0)))
  have hper_prod : Function.Periodic (fun α => M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))) 1 := fun α => by
    dsimp only; unfold M1Low
    rw [M1Per_periodic, W2_periodic,
      show -((n : ℝ) * (α + 1)) = -((n : ℝ) * α) + ((-n : ℤ) : ℝ) by push_cast; ring, e_periodic]
  have hsh : ∫ α in (0 : ℝ)..1, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α)) =
      ∫ α in (-(1 / ((Q_F : ℝ) + 1)))..(1 - 1 / ((Q_F : ℝ) + 1)),
        M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α)) := by
    have h1 := hper_prod.intervalIntegral_add_eq 0 (-(1 / ((Q_F : ℝ) + 1)))
    have htop : -(1 / ((Q_F : ℝ) + 1)) + 1 = 1 - 1 / ((Q_F : ℝ) + 1) := by ring
    rw [zero_add, htop] at h1; exact h1
  rw [hsh, integral_eq_list_sum_of_chain (fun α => M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α)))
    (fareyArcs Q_F) (-(1 / ((Q_F : ℝ) + 1))) (1 - 1 / ((Q_F : ℝ) + 1))
    (fun t _ => hint_prod _ _) hp.nonempty hp.head_left hp.last_right hp.chain]
  -- Evaluate each arc t = (c, r, L_t, R_t)
  set I_full : ℂ := ((∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) : ℝ) : ℂ)
  let main_t (t : ℕ × ℕ × ℝ × ℝ) : ℂ :=
    if t.2.1 ≤ Q0 then
      (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2 : ℝ) : ℂ) *
        e (-((n : ℝ) * ((t.1 : ℝ) / (t.2.1 : ℝ)))) * I_full
    else 0
  let err_t (t : ℕ × ℕ × ℝ × ℝ) : ℝ :=
    if t.2.1 ≤ Q0 then
      (1 / (Nat.totient t.2.1 : ℝ)) * (30 * (X : ℝ) / ((X : ℝ) * τ) +
        (Nat.totient t.2.1 : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2)) +
        40 * (Real.log (U : ℝ)) ^ 2 +
        (1 / (Nat.totient t.2.1 : ℝ)) * (20 * (X : ℝ) / ((X : ℝ) * τ)))
    else 0
  have harc_diff : ∀ t ∈ fareyArcs Q_F,
      ‖(∫ α in t.2.2.1..t.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))) - main_t t‖ ≤ err_t t := by
    intro t ht
    have htv := hp.valid t ht
    have hr1 : 1 ≤ t.2.1 := htv.1
    have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hr1
    have hcop : Nat.Coprime t.1 t.2.1 := htv.2.2.2.1
    have hle : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q_F : ℝ)) := by positivity
      linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]
    have hcongr : ∫ α in t.2.2.1..t.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α)) =
        ∫ α in t.2.2.1..t.2.2.2,
          (if t.2.1 ≤ Q0 then (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (α - (t.1 : ℝ) / (t.2.1 : ℝ)) else 0) * W2 L U α * e (-((n : ℝ) * α)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
      filter_upwards [hne] with α hne' hα
      rw [Set.uIoc_of_le hle] at hα
      have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
      have hbig1 : -(1 / ((Q_F : ℝ) + 1)) ≤ α := htv.2.2.2.2.2.2.2.2.1.trans hmem.1
      have hbig2 : α < 1 - 1 / ((Q_F : ℝ) + 1) := lt_of_lt_of_le hmem.2 htv.2.2.2.2.2.2.2.2.2
      unfold M1Low; rw [M1Per_eq_base _ hbig1 hbig2, M1Base_eq_on_arc hQF1 _ ht hmem]; simp
    rw [hcongr]
    by_cases hrQ0 : t.2.1 ≤ Q0
    · dsimp only [main_t, err_t]
      rw [if_pos hrQ0, if_pos hrQ0]
      simp only [if_pos hrQ0]
      -- Shift α = c/r + η
      set cr : ℝ := (t.1 : ℝ) / (t.2.1 : ℝ)
      set a₁ : ℝ := t.2.2.1 - cr
      set b₁ : ℝ := t.2.2.2 - cr
      have ha₁_le : a₁ ≤ -τ := by have := hτ_arc t.2.1 hr1 hrQ0; linarith [htv.2.2.2.2.1]
      have hb₁_ge : τ ≤ b₁ := by have := hτ_arc t.2.1 hr1 hrQ0; linarith [htv.2.2.2.2.2.2.1]
      have ha₁_ge : -(1 / 2 : ℝ) ≤ a₁ := by
        have h1 : 1 / ((t.2.1 : ℝ) * (Q_F : ℝ)) ≤ 1 / 2 := by
          have : (2 : ℝ) ≤ (Q_F : ℝ) := by exact_mod_cast (by omega : 2 ≤ Q_F)
          have : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hr1
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith [htv.2.2.2.2.2.1]
      have hb₁_le : b₁ ≤ 1 / 2 := by
        have h1 : 1 / ((t.2.1 : ℝ) * (Q_F : ℝ)) ≤ 1 / 2 := by
          have : (2 : ℝ) ≤ (Q_F : ℝ) := by exact_mod_cast (by omega : 2 ≤ Q_F)
          have : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hr1
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith [htv.2.2.2.2.2.2.2.1]
      set μφ : ℂ := (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ)
      have hμ_le : ‖μφ‖ ≤ 1 / (Nat.totient t.2.1 : ℝ) := by
        dsimp only [μφ]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (by exact_mod_cast Nat.totient_pos.mpr hr1 : (0 : ℝ) < (Nat.totient t.2.1 : ℝ))]
        have hμ1 : |(ArithmeticFunction.moebius t.2.1 : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree t.2.1
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
            rw [abs_pow, abs_neg, abs_one, one_pow]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
        exact div_le_div_of_nonneg_right hμ1 (Nat.cast_nonneg _)
      have hsh_arc :
          ∫ α in t.2.2.1..t.2.2.2, μφ * vSum X (α - cr) * W2 L U α * e (-((n : ℝ) * α)) =
          μφ * e (-((n : ℝ) * cr)) *
            ∫ η in a₁..b₁, vSum X η * W2 L U (cr + η) * e (-((n : ℝ) * η)) := by
        have hc := intervalIntegral.integral_comp_add_left
          (f := fun y => μφ * vSum X (y - cr) * W2 L U y * e (-((n : ℝ) * y))) (d := cr) (a := a₁) (b := b₁)
        simp only [a₁, b₁, add_sub_cancel, add_sub_cancel_left] at hc
        rw [← hc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun η _ => ?_
        have he : e (-((n : ℝ) * (cr + η))) = e (-((n : ℝ) * cr)) * e (-((n : ℝ) * η)) := by
          rw [← e_add]; congr 1; ring
        rw [he]; ring
      rw [hsh_arc]
      have hmain_fac : (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2 : ℝ) : ℂ) *
          e (-((n : ℝ) * cr)) * I_full =
          μφ * e (-((n : ℝ) * cr)) * (μφ * I_full) := by
        dsimp only [μφ]; push_cast; ring
      rw [hmain_fac, ← mul_sub, norm_mul, norm_mul, norm_e, mul_one]
      refine (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      -- Split ∫_{a₁}^{b₁} vSum * W2 * e(-nη) - μφ * I_full into:
      -- (1) tails a₁..(-τ) and τ..b₁ of vSum * W2,
      -- (2) core (-τ)..τ of vSum * (W2 - μφ * V2),
      -- (3) tails -(1/2)..(-τ) and τ..(1/2) of μφ * vSum * V2!
      let fW (η : ℝ) : ℂ := vSum X η * W2 L U (cr + η) * e (-((n : ℝ) * η))
      let fV (η : ℝ) : ℂ := vSum X η * V2 L U η * e (-((n : ℝ) * η))
      have hfW_cont : Continuous fW :=
        ((continuous_vSum X).mul ((continuous_W2 L U).comp (continuous_const.add continuous_id))).mul
          (continuous_e.comp (continuous_const.mul continuous_id).neg)
      have hfV_cont : Continuous fV :=
        ((continuous_vSum X).mul (continuous_V2 L U)).mul
          (continuous_e.comp (continuous_const.mul continuous_id).neg)
      have hsplitW : (∫ η in a₁..b₁, fW η) =
          (∫ η in a₁..(-τ), fW η) + (∫ η in (-τ)..τ, fW η) + (∫ η in τ..b₁, fW η) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hfW_cont.intervalIntegrable _ _) (hfW_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hfW_cont.intervalIntegrable _ _) (hfW_cont.intervalIntegrable _ _)]
      have hsplitV : I_full =
          (∫ η in (-(1 / 2 : ℝ))..(-τ), fV η) + (∫ η in (-τ)..τ, fV η) + (∫ η in τ..(1 / 2 : ℝ), fV η) := by
        dsimp only [I_full]
        rw [← int_vSum_mul_V2_full hnL hnU,
          intervalIntegral.integral_add_adjacent_intervals (hfV_cont.intervalIntegrable _ _) (hfV_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hfV_cont.intervalIntegrable _ _) (hfV_cont.intervalIntegrable _ _)]
      have hdecomp : (∫ η in a₁..b₁, fW η) - μφ * I_full =
          ((∫ η in a₁..(-τ), fW η) + (∫ η in τ..b₁, fW η)) +
          (∫ η in (-τ)..τ, (fW η - μφ * fV η)) -
          μφ * ((∫ η in (-(1 / 2 : ℝ))..(-τ), fV η) + (∫ η in τ..(1 / 2 : ℝ), fV η)) := by
        rw [hsplitW, hsplitV, intervalIntegral.integral_sub (hfW_cont.intervalIntegrable _ _)
          ((hfV_cont.intervalIntegrable _ _).const_mul μφ), intervalIntegral.integral_const_mul]
        ring
      rw [hdecomp]
      -- Bound (1): tails of fW (≤ 30 X / (X τ))
      have htailW_R : ‖∫ η in τ..b₁, fW η‖ ≤ 15 * (X : ℝ) / ((X : ℝ) * τ) := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hb₁_ge (f := fW)
        have h2 : ∫ η in τ..b₁, ‖fW η‖ ≤ (6 * (X : ℝ)) * ∫ η in τ..(1 / 2 : ℝ), ‖vSum X η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          have hm1 := intervalIntegral.integral_mono_on (μ := volume) hb₁_ge (hfW_cont.norm.intervalIntegrable (μ := volume) τ b₁)
            (((continuous_vSum X).norm.intervalIntegrable (μ := volume) τ b₁).const_mul (6 * (X : ℝ))) fun η _ => by
              dsimp only [fW]; rw [norm_mul, norm_mul, norm_e, mul_one, mul_comm (6 * (X : ℝ))]
              exact mul_le_mul_of_nonneg_left (hW2_sup _) (norm_nonneg _)
          have hm2 := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hb₁_ge hb₁_le
            (Filter.Eventually.of_forall fun _ => mul_nonneg (by positivity) (norm_nonneg _))
            (((continuous_vSum X).norm.intervalIntegrable (μ := volume) τ (1 / 2)).const_mul (6 * (X : ℝ)))
          exact hm1.trans hm2
        have ht := int_vSum_tail_le hX100 hτ_pos hτ_half
        calc ‖∫ η in τ..b₁, fW η‖ ≤ (6 * (X : ℝ)) * (5 / (2 * (X : ℝ) * τ)) :=
              (h1.trans h2).trans (mul_le_mul_of_nonneg_left ht (by positivity))
          _ = 15 * (X : ℝ) / ((X : ℝ) * τ) := by ring
      have htailW_L : ‖∫ η in a₁..(-τ), fW η‖ ≤ 15 * (X : ℝ) / ((X : ℝ) * τ) := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ha₁_le (f := fW)
        have h2 : ∫ η in a₁..(-τ), ‖fW η‖ ≤ (6 * (X : ℝ)) * ∫ η in a₁..(-τ), ‖vSum X η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on ha₁_le (hfW_cont.norm.intervalIntegrable a₁ (-τ))
            (((continuous_vSum X).norm.intervalIntegrable a₁ (-τ)).const_mul (6 * (X : ℝ))) fun η _ => by
              dsimp only [fW]; rw [norm_mul, norm_mul, norm_e, mul_one, mul_comm (6 * (X : ℝ))]
              exact mul_le_mul_of_nonneg_left (hW2_sup _) (norm_nonneg _)
        have hv_even : ∀ η : ℝ, ‖vSum X (-η)‖ = ‖vSum X η‖ := fun η => by
          unfold vSum
          have hconj : ∑ m ∈ Finset.Icc 1 X, (tentW ((m : ℝ) / (X : ℝ)) : ℂ) * e ((m : ℝ) * -η) =
              starRingEnd ℂ (∑ m ∈ Finset.Icc 1 X, (tentW ((m : ℝ) / (X : ℝ)) : ℂ) * e ((m : ℝ) * η)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun m _ => by rw [map_mul, Complex.conj_ofReal, mul_neg, e_neg]
          rw [hconj, Complex.norm_conj]
        have hneg : ∫ η in a₁..(-τ), ‖vSum X η‖ = ∫ η in τ..(-a₁), ‖vSum X η‖ := by
          have hc := intervalIntegral.integral_comp_neg (a := τ) (b := -a₁) (fun η => ‖vSum X η‖)
          rw [neg_neg] at hc; rw [← hc]; exact intervalIntegral.integral_congr fun η _ => hv_even η
        rw [hneg] at h2
        have hmono := intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith : -a₁ ≤ 1 / 2)
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((continuous_vSum X).norm.intervalIntegrable (μ := volume) τ (1 / 2))
        have ht := int_vSum_tail_le hX100 hτ_pos hτ_half
        calc ‖∫ η in a₁..(-τ), fW η‖ ≤ (6 * (X : ℝ)) * (5 / (2 * (X : ℝ) * τ)) :=
              (h1.trans h2).trans (mul_le_mul_of_nonneg_left (hmono.trans ht) (by positivity))
          _ = 15 * (X : ℝ) / ((X : ℝ) * τ) := by ring
      -- Bound (3): tails of fV (≤ 20 X / (X τ))
      have hV2_sup : ∀ η : ℝ, ‖V2 L U η‖ ≤ 4 * (X : ℝ) := fun η => by
        refine (norm_V2_le L U η).trans ?_
        have hcard_eq : U + 1 - L = U - L + 1 := by omega
        rw [Nat.card_Icc, hcard_eq]; exact hUL_le
      have htailV_R : ‖∫ η in τ..(1 / 2 : ℝ), fV η‖ ≤ 10 * (X : ℝ) / ((X : ℝ) * τ) := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hτ_half (f := fV)
        have h2 : ∫ η in τ..(1 / 2 : ℝ), ‖fV η‖ ≤ (4 * (X : ℝ)) * ∫ η in τ..(1 / 2 : ℝ), ‖vSum X η‖ := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hτ_half (hfV_cont.norm.intervalIntegrable τ (1 / 2))
            (((continuous_vSum X).norm.intervalIntegrable τ (1 / 2)).const_mul (4 * (X : ℝ))) fun η _ => by
              dsimp only [fV]; rw [norm_mul, norm_mul, norm_e, mul_one, mul_comm (4 * (X : ℝ))]
              exact mul_le_mul_of_nonneg_left (hV2_sup η) (norm_nonneg _)
        calc ‖∫ η in τ..(1 / 2 : ℝ), fV η‖ ≤ (4 * (X : ℝ)) * (5 / (2 * (X : ℝ) * τ)) :=
              (h1.trans h2).trans (mul_le_mul_of_nonneg_left (int_vSum_tail_le hX100 hτ_pos hτ_half) (by positivity))
          _ = 10 * (X : ℝ) / ((X : ℝ) * τ) := by ring
      have htailV_L : ‖∫ η in (-(1 / 2 : ℝ))..(-τ), fV η‖ ≤ 10 * (X : ℝ) / ((X : ℝ) * τ) := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by linarith : -(1 / 2 : ℝ) ≤ -τ) (f := fV)
        have h2 : ∫ η in (-(1 / 2 : ℝ))..(-τ), ‖fV η‖ ≤ (4 * (X : ℝ)) * ∫ η in τ..(1 / 2 : ℝ), ‖vSum X η‖ := by
          have hv_even : ∀ η : ℝ, ‖vSum X (-η)‖ = ‖vSum X η‖ := fun η => by
            unfold vSum
            have hconj : ∑ m ∈ Finset.Icc 1 X, (tentW ((m : ℝ) / (X : ℝ)) : ℂ) * e ((m : ℝ) * -η) =
                starRingEnd ℂ (∑ m ∈ Finset.Icc 1 X, (tentW ((m : ℝ) / (X : ℝ)) : ℂ) * e ((m : ℝ) * η)) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun m _ => by rw [map_mul, Complex.conj_ofReal, mul_neg, e_neg]
            rw [hconj, Complex.norm_conj]
          have hneg : ∫ η in (-(1 / 2 : ℝ))..(-τ), ‖vSum X η‖ = ∫ η in τ..(1 / 2 : ℝ), ‖vSum X η‖ := by
            have hc := intervalIntegral.integral_comp_neg (a := τ) (b := 1 / 2) (fun η => ‖vSum X η‖)
            rw [← hc]; exact intervalIntegral.integral_congr fun η _ => hv_even η
          rw [← hneg, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on (by linarith) (hfV_cont.norm.intervalIntegrable _ _)
            (((continuous_vSum X).norm.intervalIntegrable _ _).const_mul (4 * (X : ℝ))) fun η _ => by
              dsimp only [fV]; rw [norm_mul, norm_mul, norm_e, mul_one, mul_comm (4 * (X : ℝ))]
              exact mul_le_mul_of_nonneg_left (hV2_sup η) (norm_nonneg _)
        calc ‖∫ η in (-(1 / 2 : ℝ))..(-τ), fV η‖ ≤ (4 * (X : ℝ)) * (5 / (2 * (X : ℝ) * τ)) :=
              (h1.trans h2).trans (mul_le_mul_of_nonneg_left (int_vSum_tail_le hX100 hτ_pos hτ_half) (by positivity))
          _ = 10 * (X : ℝ) / ((X : ℝ) * τ) := by ring
      -- Bound (2): core error ∫_{-τ}^τ ‖vSum X η‖ * ‖W2(c/r + η) - μφ * V2(η)‖
      have hcore : ‖∫ η in (-τ)..τ, (fW η - μφ * fV η)‖ ≤
          (Nat.totient t.2.1 : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
            (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2)) +
          40 * (Real.log (U : ℝ)) ^ 2 := by
        set B_q0 : ℝ := C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by linarith : -τ ≤ τ) (f := fun η => fW η - μφ * fV η)
        have hUL_4X : ((U - L : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
          have : ((U - L : ℕ) : ℝ) ≤ ((U - L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (U - L)
          linarith
        have hpt_core : ∀ η ∈ Set.Icc (-τ) τ,
            ‖fW η - μφ * fV η‖ ≤
            ((Nat.totient t.2.1 : ℝ) * 2 * B_q0 + 4 * (Real.log (U : ℝ)) ^ 2) * ‖vSum X η‖ +
            ((Nat.totient t.2.1 : ℝ) * (8 * Real.pi) * B_q0) * (‖vSum X η‖ * ((X : ℝ) * |η|)) := by
          intro η _
          have hfac : fW η - μφ * fV η = vSum X η * (W2 L U (cr + η) - μφ * V2 L U η) * e (-((n : ℝ) * η)) := by
            dsimp only [fW, fV]; ring
          rw [hfac, norm_mul, norm_mul, norm_e, mul_one]
          have happrox := hW2_approx L U t.2.1 t.1 η hU100 hL3 (by omega) hr1 (hrQ0.trans hQ0U) hcop
          have hlog_r : (Real.log (2 * (t.2.1 : ℝ) * (U : ℝ))) ^ 2 ≤ (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2 := by
            have hnn : 0 ≤ Real.log (2 * (t.2.1 : ℝ) * (U : ℝ)) := Real.log_nonneg (by
              have : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hr1
              have : (100 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU100
              nlinarith)
            have hle : Real.log (2 * (t.2.1 : ℝ) * (U : ℝ)) ≤ Real.log (2 * (Q0 : ℝ) * (U : ℝ)) :=
              Real.log_le_log (by positivity) (by
                have : (t.2.1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hrQ0
                have : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
                nlinarith)
            exact pow_le_pow_left₀ hnn hle 2
          have hB_le : C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (t.2.1 : ℝ) * (U : ℝ))) ^ 2 ≤ B_q0 :=
            mul_le_mul_of_nonneg_left hlog_r (by positivity)
          have happrox2 : ‖W2 L U (cr + η) - μφ * V2 L U η‖ ≤
              (Nat.totient t.2.1 : ℝ) * (2 + 8 * Real.pi * ((X : ℝ) * |η|)) * B_q0 +
              4 * (Real.log (U : ℝ)) ^ 2 := by
            have hlin : 2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η| ≤ 2 + 8 * Real.pi * ((X : ℝ) * |η|) := by
              have hmul : 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η| ≤ 8 * Real.pi * ((X : ℝ) * |η|) := by
                calc 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|
                    ≤ 2 * Real.pi * (4 * (X : ℝ)) * |η| := by gcongr
                  _ = 8 * Real.pi * ((X : ℝ) * |η|) := by ring
              linarith
            have hm1 : (Nat.totient t.2.1 : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) *
                (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (t.2.1 : ℝ) * (U : ℝ))) ^ 2) ≤
                (Nat.totient t.2.1 : ℝ) * (2 + 8 * Real.pi * ((X : ℝ) * |η|)) * B_q0 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg _)) hB_le (by positivity) (by positivity)
            linarith
          have hmul := mul_le_mul_of_nonneg_left happrox2 (norm_nonneg (vSum X η))
          linarith
        have hi1 : IntervalIntegrable (fun η => ‖vSum X η‖) volume (-τ) τ :=
          (continuous_vSum X).norm.intervalIntegrable (-τ) τ
        have hi2 : IntervalIntegrable (fun η => ‖vSum X η‖ * ((X : ℝ) * |η|)) volume (-τ) τ :=
          ((continuous_vSum X).norm.mul (continuous_const.mul continuous_abs)).intervalIntegrable (-τ) τ
        have hm := intervalIntegral.integral_mono_on (by linarith : -τ ≤ τ)
          ((hfW_cont.sub (continuous_const.mul hfV_cont)).norm.intervalIntegrable (-τ) τ)
          ((hi1.const_mul _).add (hi2.const_mul _)) hpt_core
        rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
        obtain ⟨hc1, hc2⟩ := int_vSum_core_bounds hX100 hτ_lo hτ_half
        have hXτ : (X : ℝ) * τ = 5000 * (Q0 : ℝ) := by dsimp only [τ]; field_simp [hXpos.ne']
        rw [hXτ] at hc2
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        have hlog_nn : 0 ≤ Real.log (5000 * (Q0 : ℝ)) := Real.log_nonneg (by
          have : (2 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0
          linarith)
        have hBnn : 0 ≤ B_q0 := by positivity
        have hφnn : (0 : ℝ) ≤ (Nat.totient t.2.1 : ℝ) := Nat.cast_nonneg _
        have h12 : ((Nat.totient t.2.1 : ℝ) * 2 * B_q0 + 4 * (Real.log (U : ℝ)) ^ 2) *
              (∫ η in (-τ)..τ, ‖vSum X η‖) +
            ((Nat.totient t.2.1 : ℝ) * (8 * Real.pi) * B_q0) *
              (∫ η in (-τ)..τ, ‖vSum X η‖ * ((X : ℝ) * |η|)) ≤
            ((Nat.totient t.2.1 : ℝ) * 2 * B_q0 + 4 * (Real.log (U : ℝ)) ^ 2) * 10 +
            ((Nat.totient t.2.1 : ℝ) * (8 * Real.pi) * B_q0) * (10 * (1 + Real.log (5000 * (Q0 : ℝ)))) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hc1 (by positivity))
            (mul_le_mul_of_nonneg_left hc2 (by positivity))
        have hcoeff : (Nat.totient t.2.1 : ℝ) * 20 * B_q0 +
            (Nat.totient t.2.1 : ℝ) * (80 * Real.pi) * B_q0 * (1 + Real.log (5000 * (Q0 : ℝ))) ≤
            (Nat.totient t.2.1 : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) * B_q0) := by
          have h1 : (20 : ℝ) + 80 * Real.pi * (1 + Real.log (5000 * (Q0 : ℝ))) ≤
              350 * (1 + Real.log (5000 * (Q0 : ℝ))) := by nlinarith [hpi4, hlog_nn]
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hBnn) hφnn
          linarith
        have htot := (h1.trans hm).trans h12
        linarith
      -- Combine (1) + (2) + (3)
      have htri : ‖((∫ η in a₁..(-τ), fW η) + (∫ η in τ..b₁, fW η)) +
            (∫ η in (-τ)..τ, (fW η - μφ * fV η)) -
            μφ * ((∫ η in (-(1 / 2 : ℝ))..(-τ), fV η) + (∫ η in τ..(1 / 2 : ℝ), fV η))‖ ≤
          (‖∫ η in a₁..(-τ), fW η‖ + ‖∫ η in τ..b₁, fW η‖) +
          ‖∫ η in (-τ)..τ, (fW η - μφ * fV η)‖ +
          ‖μφ‖ * (‖∫ η in (-(1 / 2 : ℝ))..(-τ), fV η‖ + ‖∫ η in τ..(1 / 2 : ℝ), fV η‖) := by
        have ha := norm_sub_le ((∫ η in a₁..(-τ), fW η) + (∫ η in τ..b₁, fW η) +
          (∫ η in (-τ)..τ, (fW η - μφ * fV η)))
          (μφ * ((∫ η in (-(1 / 2 : ℝ))..(-τ), fV η) + (∫ η in τ..(1 / 2 : ℝ), fV η)))
        have hb := norm_add_le ((∫ η in a₁..(-τ), fW η) + (∫ η in τ..b₁, fW η))
          (∫ η in (-τ)..τ, (fW η - μφ * fV η))
        have hc := norm_add_le (∫ η in a₁..(-τ), fW η) (∫ η in τ..b₁, fW η)
        have hd : ‖μφ * ((∫ η in (-(1 / 2 : ℝ))..(-τ), fV η) + (∫ η in τ..(1 / 2 : ℝ), fV η))‖ ≤
            ‖μφ‖ * (‖∫ η in (-(1 / 2 : ℝ))..(-τ), fV η‖ + ‖∫ η in τ..(1 / 2 : ℝ), fV η‖) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        linarith
      have hV_sum : ‖∫ η in (-(1 / 2 : ℝ))..(-τ), fV η‖ + ‖∫ η in τ..(1 / 2 : ℝ), fV η‖ ≤
          20 * (X : ℝ) / ((X : ℝ) * τ) := by
        have hadd20 : 10 * (X : ℝ) / ((X : ℝ) * τ) + 10 * (X : ℝ) / ((X : ℝ) * τ) =
            20 * (X : ℝ) / ((X : ℝ) * τ) := by ring
        linarith [htailV_L, htailV_R]
      have hW_sum : ‖∫ η in a₁..(-τ), fW η‖ + ‖∫ η in τ..b₁, fW η‖ ≤
          30 * (X : ℝ) / ((X : ℝ) * τ) := by
        have hadd30 : 15 * (X : ℝ) / ((X : ℝ) * τ) + 15 * (X : ℝ) / ((X : ℝ) * τ) =
            30 * (X : ℝ) / ((X : ℝ) * τ) := by ring
        linarith [htailW_L, htailW_R]
      have hV_mul : ‖μφ‖ * (‖∫ η in (-(1 / 2 : ℝ))..(-τ), fV η‖ + ‖∫ η in τ..(1 / 2 : ℝ), fV η‖) ≤
          (1 / (Nat.totient t.2.1 : ℝ)) * (20 * (X : ℝ) / ((X : ℝ) * τ)) :=
        mul_le_mul hμ_le hV_sum (by positivity) (by positivity)
      linarith [htri, hW_sum, hcore, hV_mul]
    · dsimp only [main_t, err_t]
      rw [if_neg hrQ0, if_neg hrQ0]
      simp [if_neg hrQ0]
  -- Sum main_t and err_t over fareyArcs Q_F
  have hdiff_sum :
      ‖((fareyArcs Q_F).map fun t => ∫ α in t.2.2.1..t.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))).sum -
        ((fareyArcs Q_F).map main_t).sum‖ ≤ ((fareyArcs Q_F).map err_t).sum := by
    have haux : ∀ L' : List (ℕ × ℕ × ℝ × ℝ),
        (∀ t ∈ L', ‖(∫ α in t.2.2.1..t.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))) - main_t t‖ ≤ err_t t) →
        ‖(L'.map fun t => ∫ α in t.2.2.1..t.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))).sum -
          (L'.map main_t).sum‖ ≤ (L'.map err_t).sum := by
      intro L'
      induction L' with
      | nil => intro _; simp
      | cons t ts ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        have h1 := h t List.mem_cons_self
        have h2 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
        have hrew : (∫ α in t.2.2.1..t.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))) +
              (ts.map fun s => ∫ α in s.2.2.1..s.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))).sum -
              (main_t t + (ts.map main_t).sum) =
            ((∫ α in t.2.2.1..t.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))) - main_t t) +
            ((ts.map fun s => ∫ α in s.2.2.1..s.2.2.2, M1Low X Q_F Q0 α * W2 L U α * e (-((n : ℝ) * α))).sum -
              (ts.map main_t).sum) := by ring
        rw [hrew]
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    exact haux (fareyArcs Q_F) harc_diff
  -- Helper: convert a list sum over fareyArcs Q_F depending only on (t.1, t.2.1) into double Finset sum
  have hcr_set : ((fareyArcs Q_F).map fun t => (t.1, t.2.1)).toFinset =
      ((Finset.Icc 1 Q_F).sigma (fun r => (Finset.range r).filter (fun c => Nat.Coprime c r))).image
        (fun s => (s.2, s.1)) := by
    ext ⟨c, r⟩
    simp only [List.mem_toFinset, hp.mem_cr, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc,
      Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨r, c⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl⟩
    · rintro ⟨⟨r', c'⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  have hmain_sum_eq :
      ((fareyArcs Q_F).map main_t).sum =
      (∑ r ∈ Finset.Icc 1 Q0,
        (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) * I_full := by
    let g_cr : ℕ × ℕ → ℂ := fun p =>
      if p.2 ≤ Q0 then
        (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2 : ℝ) : ℂ) *
          e (-((n : ℝ) * ((p.1 : ℝ) / (p.2 : ℝ)))) * I_full
      else 0
    have h1 : ((fareyArcs Q_F).map main_t).sum = (((fareyArcs Q_F).map fun t => (t.1, t.2.1)).map g_cr).sum := by
      rw [List.map_map]; rfl
    rw [h1, ← List.sum_toFinset _ hp.nodup_cr, hcr_set, Finset.sum_image (fun a _ b _ hab => by
      have hp' := Prod.mk.inj hab; exact Sigma.ext hp'.2 (heq_of_eq hp'.1)), Finset.sum_sigma]
    have hsub_Q0 : Finset.Icc 1 Q0 ⊆ Finset.Icc 1 Q_F := Finset.Icc_subset_Icc_right hQ0F
    rw [← Finset.sum_subset hsub_Q0 (fun r hr hnr => by
      have hgt : ¬ (r ≤ Q0) := fun h => hnr (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)
      exact Finset.sum_eq_zero fun c _ => by dsimp only [g_cr]; rw [if_neg hgt])]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrQ0 : r ≤ Q0 := (Finset.mem_Icc.mp hr).2
    have hcongr : ∀ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r),
        g_cr (c, r) = (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * I_full *
          e (-((n : ℝ) * ((c : ℝ) / (r : ℝ)))) := fun c _ => by
      dsimp only [g_cr]; rw [if_pos hrQ0]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ramanujanSum_neg_eq hr1 n]; ring
  -- Lower bound on Re (main sum): ≥ (1 / 8) * X
  have hmain_re_ge : (1 / 8 : ℝ) * (X : ℝ) ≤ (((fareyArcs Q_F).map main_t).sum).re := by
    rw [hmain_sum_eq]
    have hIm_zero : I_full.im = 0 := by dsimp only [I_full]; exact Complex.ofReal_im _
    have hI_re : I_full.re = ∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) := by
      dsimp only [I_full]; exact Complex.ofReal_re _
    rw [Complex.mul_re, hIm_zero, mul_zero, sub_zero, hI_re]
    have hs1 := truncated_singular_ge_one hneven hQ0
    have ht1 := sum_tentW_ge hX100
    nlinarith
  -- Upper bound on err_t sum: ≤ (1 / 50) * X + (1 / 100) * X = (3 / 100) * X
  have herr_sum_le : ((fareyArcs Q_F).map err_t).sum ≤ (3 / 100 : ℝ) * (X : ℝ) := by
    let e_cr : ℕ × ℕ → ℝ := fun p =>
      if p.2 ≤ Q0 then
        (1 / (Nat.totient p.2 : ℝ)) * (30 * (X : ℝ) / ((X : ℝ) * τ) +
          (Nat.totient p.2 : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
            (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2)) +
          40 * (Real.log (U : ℝ)) ^ 2 +
          (1 / (Nat.totient p.2 : ℝ)) * (20 * (X : ℝ) / ((X : ℝ) * τ)))
      else 0
    have h1 : ((fareyArcs Q_F).map err_t).sum = (((fareyArcs Q_F).map fun t => (t.1, t.2.1)).map e_cr).sum := by
      rw [List.map_map]; rfl
    rw [h1, ← List.sum_toFinset _ hp.nodup_cr, hcr_set, Finset.sum_image (fun a _ b _ hab => by
      have hp' := Prod.mk.inj hab; exact Sigma.ext hp'.2 (heq_of_eq hp'.1)), Finset.sum_sigma]
    have hsub_Q0 : Finset.Icc 1 Q0 ⊆ Finset.Icc 1 Q_F := Finset.Icc_subset_Icc_right hQ0F
    rw [← Finset.sum_subset hsub_Q0 (fun r hr hnr => by
      have hgt : ¬ (r ≤ Q0) := fun h => hnr (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)
      exact Finset.sum_eq_zero fun c _ => by dsimp only [e_cr]; rw [if_neg hgt])]
    have hinner_eq : ∀ r ∈ Finset.Icc 1 Q0,
        ∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r), e_cr (c, r) =
        30 * (X : ℝ) / ((X : ℝ) * τ) +
        (Nat.totient r : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2)) +
        40 * (Real.log (U : ℝ)) ^ 2 +
        (1 / (Nat.totient r : ℝ)) * (20 * (X : ℝ) / ((X : ℝ) * τ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ0 : r ≤ Q0 := (Finset.mem_Icc.mp hr).2
      have htot_card : ((Finset.range r).filter (fun c => Nat.Coprime c r)).card = Nat.totient r := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext c; simp [Nat.coprime_comm]
      have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
      simp only [e_cr, if_pos hrQ0, Finset.sum_const, htot_card, nsmul_eq_mul]
      field_simp [htot_ne]
    rw [Finset.sum_congr rfl hinner_eq]
    have hterm_le : ∀ r ∈ Finset.Icc 1 Q0,
        30 * (X : ℝ) / ((X : ℝ) * τ) +
        (Nat.totient r : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2)) +
        40 * (Real.log (U : ℝ)) ^ 2 +
        (1 / (Nat.totient r : ℝ)) * (20 * (X : ℝ) / ((X : ℝ) * τ)) ≤
        50 * (X : ℝ) / ((X : ℝ) * τ) +
        (Q0 : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2) +
          40 * (Real.log (U : ℝ)) ^ 2) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ0 : r ≤ Q0 := (Finset.mem_Icc.mp hr).2
      have htot_le : (Nat.totient r : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (Nat.totient_le r).trans hrQ0
      have htot_ge1 : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have hinv_le1 : 1 / (Nat.totient r : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr htot_ge1
      have h1Q0 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (show 1 ≤ Q0 by omega)
      have hlog_nn : 0 ≤ Real.log (5000 * (Q0 : ℝ)) := Real.log_nonneg (by
        have : (2 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0
        linarith)
      have hB_nn : 0 ≤ 350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2) := by positivity
      have h20_nn : 0 ≤ 20 * (X : ℝ) / ((X : ℝ) * τ) := by positivity
      have h40_nn : 0 ≤ 40 * (Real.log (U : ℝ)) ^ 2 := by positivity
      have h30_50 : 30 * (X : ℝ) / ((X : ℝ) * τ) + 20 * (X : ℝ) / ((X : ℝ) * τ) = 50 * (X : ℝ) / ((X : ℝ) * τ) := by ring
      nlinarith only [htot_le, hinv_le1, h1Q0, hB_nn, h20_nn, h40_nn, h30_50]
    calc _ ≤ ∑ _r ∈ Finset.Icc 1 Q0, (50 * (X : ℝ) / ((X : ℝ) * τ) +
            (Q0 : ℝ) * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
              (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2) +
              40 * (Real.log (U : ℝ)) ^ 2)) := Finset.sum_le_sum hterm_le
      _ = (Q0 : ℝ) * (50 * (X : ℝ) / ((X : ℝ) * τ)) +
            (Q0 : ℝ) ^ 2 * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
              (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (Q0 : ℝ) * (U : ℝ))) ^ 2) +
              40 * (Real.log (U : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc]; simp; ring
      _ ≤ (1 / 100 : ℝ) * (X : ℝ) + (1 / 100 : ℝ) * (X : ℝ) := by
          have hXτ : (X : ℝ) * τ = 5000 * (Q0 : ℝ) := by dsimp only [τ]; field_simp [hXpos.ne']
          have htail_eq : (Q0 : ℝ) * (50 * (X : ℝ) / ((X : ℝ) * τ)) = (1 / 100 : ℝ) * (X : ℝ) := by
            rw [hXτ]; field_simp [hQ0pos.ne']; ring
          linarith [hcore_err, htail_eq]
      _ ≤ (3 / 100 : ℝ) * (X : ℝ) := by linarith
  have hre_diff := (Complex.abs_re_le_norm _).trans (hdiff_sum.trans herr_sum_le)
  rw [Complex.sub_re] at hre_diff
  have hlo := (abs_le.mp hre_diff).1
  linarith


end KcPWPS

end
