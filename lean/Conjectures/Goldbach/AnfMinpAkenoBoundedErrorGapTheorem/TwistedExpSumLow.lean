import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.WeightL2DivisorBound
import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.PrimeExpSumMajorMinor

open Finset BigOperators TZPS MaynardExpCluster

namespace AkenoGap

/-!
Exponential sum `F_wSigned` of the signed Maynard weight `wSigned`, its continuity
and polylogarithmic sup-norm bound, arithmetic-progression initial-sum approximations
on `Icc M t`, and the low major-arc (`r ∣ W`) asymptotic via Abel summation.
-/

/-- Exponential sum of `wSignedOf K h D R M` over `m ∈ Icc M (2 * M)`. -/
noncomputable def F_wSignedOf (K : ℕ) (h : Fin K → ℕ) (D R M : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc M (2 * M), (wSignedOf K h D R M m : ℂ) * ee ((m : ℝ) * α)

/-- Exponential sum of `wSigned D R M` over `m ∈ Icc M (2 * M)`. -/
noncomputable def F_wSigned (D R M : ℕ) (α : ℝ) : ℂ :=
  F_wSignedOf akenoK akenoH D R M α

lemma F_wSignedOf_continuous (K : ℕ) (h : Fin K → ℕ) (D R M : ℕ) :
    Continuous (F_wSignedOf K h D R M) := by
  unfold F_wSignedOf
  refine continuous_finsetSum _ fun m _ => ?_
  exact continuous_const.mul (ee_continuous.comp (continuous_const.mul continuous_id))

lemma F_wSigned_continuous (D R M : ℕ) : Continuous (F_wSigned D R M) :=
  F_wSignedOf_continuous akenoK akenoH D R M

/-- Polylogarithmic uniform upper bound on `‖F_wSigned D R M α‖` from Cauchy-Schwarz and `exists_wSigned_L2_bound`. -/
lemma exists_norm_F_wSigned_le :
    ∃ E : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {D R M : ℕ} {C0 : ℝ},
        2 ≤ R → R ≤ M → akenoHConst ≤ M → 1 ≤ C0 →
        (∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0) →
        (∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0) →
        ∀ α : ℝ, ‖F_wSigned D R M α‖ ≤ C * (M : ℝ) * (Real.log (3 * (M : ℝ)) + C0 + 2) ^ E := by
  obtain ⟨E, C, hC, hL2⟩ := exists_wSigned_L2_bound
  refine ⟨E / 2 + 1, Real.sqrt (2 * C), Real.sqrt_pos.mpr (by linarith), ?_⟩
  intro D R M C0 hR2 hRM hMH hC0 hsqf1 hdiv_tot α
  have hMpos : 1 ≤ M := by unfold akenoHConst at hMH; omega
  have h1 : ‖F_wSigned D R M α‖ ≤ ∑ m ∈ Finset.Icc M (2 * M), |wSigned D R M m| := by
    unfold F_wSigned F_wSignedOf
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, Complex.norm_real, norm_ee, mul_one, Real.norm_eq_abs]
    rfl
  have hcs : (∑ m ∈ Finset.Icc M (2 * M), |wSigned D R M m|) ^ 2 ≤
      ((Finset.Icc M (2 * M)).card : ℝ) * ∑ m ∈ Finset.Icc M (2 * M), (wSigned D R M m) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc M (2 * M)) (fun _ => (1 : ℝ)) (fun m => |wSigned D R M m|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
    exact h
  have hcard_le : ((Finset.Icc M (2 * M)).card : ℝ) ≤ 2 * (M : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show 2 * M + 1 - M ≤ 2 * M by omega)
  have hL2_bd := hL2 (D := D) hR2 hRM hMH hC0 hsqf1 hdiv_tot
  have hsum_sq_nn : 0 ≤ ∑ m ∈ Finset.Icc M (2 * M), (wSigned D R M m) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  set L : ℝ := Real.log (3 * (M : ℝ)) + C0 + 2
  have hL_ge1 : 1 ≤ L := by
    have : 0 ≤ Real.log (3 * (M : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * M by omega))
    dsimp only [L]; linarith
  have hE_le : L ^ E ≤ L ^ (2 * (E / 2 + 1)) := pow_le_pow_right₀ hL_ge1 (by omega)
  have hsq_bd : (∑ m ∈ Finset.Icc M (2 * M), |wSigned D R M m|) ^ 2 ≤
      (Real.sqrt (2 * C) * (M : ℝ) * L ^ (E / 2 + 1)) ^ 2 := by
    have h2 := hcs.trans (mul_le_mul hcard_le hL2_bd hsum_sq_nn (by positivity))
    have h3 : (2 * (M : ℝ)) * (C * (M : ℝ) * L ^ E) ≤ (2 * (M : ℝ)) * (C * (M : ℝ) * L ^ (2 * (E / 2 + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le (by positivity)) (by positivity)
    refine (h2.trans h3).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm (E / 2 + 1) 2]; ring
  have hrhs_nn : 0 ≤ Real.sqrt (2 * C) * (M : ℝ) * L ^ (E / 2 + 1) := by positivity
  have habs := sq_le_sq.mp hsq_bd
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), abs_of_nonneg hrhs_nn] at habs
  exact h1.trans habs

/-! ### Arithmetic-progression initial-sum approximations on `Icc M t` -/

/-- Count of `n ∈ Icc M t` with `n % Q = a` (`a < Q`, `1 ≤ M ≤ t`) is `(t - M + 1) / Q + O(2)`. -/
lemma card_Icc_mod_approx_t {Q a M t : ℕ} (hQ : 1 ≤ Q) (ha : a < Q) (hM : 1 ≤ M) (hMt : M ≤ t) :
    |(((Finset.Icc M t).filter (fun n => n % Q = a)).card : ℝ) - ((t - M + 1 : ℕ) : ℝ) / (Q : ℝ)| ≤ 2 := by
  have hdisj : Disjoint ((Finset.range M).filter (fun n => n % Q = a))
      ((Finset.Icc M t).filter (fun n => n % Q = a)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [mem_filter, mem_range, mem_Icc] at h1 h2; omega
  have hunion : (Finset.range (t + 1)).filter (fun n => n % Q = a) =
      (Finset.range M).filter (fun n => n % Q = a) ∪ (Finset.Icc M t).filter (fun n => n % Q = a) := by
    ext n; simp only [mem_filter, mem_range, mem_Icc, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hn : n < M
      · exact Or.inl ⟨hn, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
  have hcard : ((Finset.range (t + 1)).filter (fun n => n % Q = a)).card =
      ((Finset.range M).filter (fun n => n % Q = a)).card +
      ((Finset.Icc M t).filter (fun n => n % Q = a)).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hM1 : M = (M - 1) + 1 := by omega
  have h1 := card_range_mod_approx (M := t) hQ ha
  have h2 := card_range_mod_approx (M := M - 1) hQ ha
  rw [← hM1] at h2
  have hdiff_R : ((t : ℝ) - ((M - 1 : ℕ) : ℝ)) / (Q : ℝ) = ((t - M + 1 : ℕ) : ℝ) / (Q : ℝ) := by
    congr 1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hMt, Nat.cast_sub hM, Nat.cast_one]; ring
  have hcardR : (((Finset.Icc M t).filter (fun n => n % Q = a)).card : ℝ) =
      (((Finset.range (t + 1)).filter (fun n => n % Q = a)).card : ℝ) -
      (((Finset.range M).filter (fun n => n % Q = a)).card : ℝ) := by
    have : (((Finset.range (t + 1)).filter (fun n => n % Q = a)).card : ℝ) =
        (((Finset.range M).filter (fun n => n % Q = a)).card : ℝ) +
        (((Finset.Icc M t).filter (fun n => n % Q = a)).card : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hcardR, ← hdiff_R, sub_div]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- Shifted von Mangoldt sum over `n ∈ Icc M t` (`3 ≤ M ≤ t ≤ 2 * M`) in an AP under GRH. -/
lemma sum_vonMangoldt_Icc_mod_approx_t {Q a M t h0 : ℕ} {C_grh : ℝ}
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime a Q) (hM3 : 3 ≤ M) (hMt : M ≤ t) (ht2M : t ≤ 2 * M) (hh0 : h0 ≤ M)
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    |(∑ n ∈ (Finset.Icc M t).filter (fun n => (n + h0) % Q = a % Q), ArithmeticFunction.vonMangoldt (n + h0)) -
      ((t - M + 1 : ℕ) : ℝ) / (Q.totient : ℝ)| ≤
      2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (Q : ℝ) * (M : ℝ))) ^ 2 := by
  -- Shift `k = n + h0` from `Icc M t` to `Icc (M + h0) (t + h0)`
  have hshift : (∑ n ∈ (Finset.Icc M t).filter (fun n => (n + h0) % Q = a % Q), ArithmeticFunction.vonMangoldt (n + h0)) =
      ∑ k ∈ (Finset.Icc (M + h0) (t + h0)).filter (fun k => k % Q = a % Q), ArithmeticFunction.vonMangoldt k := by
    have hinj : Set.InjOn (fun n => n + h0) (((Finset.Icc M t).filter (fun n => (n + h0) % Q = a % Q)) : Set ℕ) :=
      fun _ _ _ _ h => Nat.add_right_cancel h
    have himg : ((Finset.Icc M t).filter (fun n => (n + h0) % Q = a % Q)).image (fun n => n + h0) =
        (Finset.Icc (M + h0) (t + h0)).filter (fun k => k % Q = a % Q) := by
      ext k; simp only [mem_image, mem_filter, mem_Icc]
      constructor
      · rintro ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨k - h0, ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩, Nat.sub_add_cancel (by omega)⟩
    rw [← himg, Finset.sum_image hinj]
  rw [hshift]
  have hdisj : Disjoint ((Finset.range (M + h0)).filter (fun k => k % Q = a % Q))
      ((Finset.Icc (M + h0) (t + h0)).filter (fun k => k % Q = a % Q)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_filter, mem_range, mem_Icc] at h1 h2; omega
  have hunion : (Finset.range (t + h0 + 1)).filter (fun k => k % Q = a % Q) =
      (Finset.range (M + h0)).filter (fun k => k % Q = a % Q) ∪
      (Finset.Icc (M + h0) (t + h0)).filter (fun k => k % Q = a % Q) := by
    ext k; simp only [mem_filter, mem_range, mem_Icc, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : k < M + h0
      · exact Or.inl ⟨hk, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
  have hsum_eq : (∑ k ∈ (Finset.Icc (M + h0) (t + h0)).filter (fun k => k % Q = a % Q), ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ (Finset.range (t + h0 + 1)).filter (fun k => k % Q = a % Q), ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ (Finset.range (M + h0)).filter (fun k => k % Q = a % Q), ArithmeticFunction.vonMangoldt k) := by
    have h := Finset.sum_union hdisj (f := fun k => ArithmeticFunction.vonMangoldt k)
    rw [← hunion] at h; linarith
  have hMh : M + h0 = (M + h0 - 1) + 1 := by omega
  have h1 := hgrh Q a (t + h0) (by omega) hcop (by omega)
  have h2 := hgrh Q a (M + h0 - 1) (by omega) hcop (by omega)
  rw [← hMh] at h2
  have hbd_err : ∀ X : ℕ, 2 ≤ X → X ≤ 3 * M →
      C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (Q : ℝ) * (X : ℝ))) ^ 2 ≤
        C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (Q : ℝ) * (M : ℝ))) ^ 2 := fun X hX2 hX3M => by
    have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt (3 * (M : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hX3M)
    have hlog : Real.log (2 * (Q : ℝ) * (X : ℝ)) ≤ Real.log (6 * (Q : ℝ) * (M : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      have hX3MR : (X : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hX3M
      have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      nlinarith
    have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) := by
      refine Real.log_nonneg ?_
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hC_grh.le) (pow_le_pow_left₀ hlog_nn hlog 2)
      (sq_nonneg _) (mul_nonneg hC_grh.le (Real.sqrt_nonneg _))
  have h1' := h1.trans (hbd_err (t + h0) (by omega) (by omega))
  have h2' := h2.trans (hbd_err (M + h0 - 1) (by omega) (by omega))
  have hdiff_R : (((t + h0 : ℕ) : ℝ) - ((M + h0 - 1 : ℕ) : ℝ)) / (Q.totient : ℝ) =
      ((t - M + 1 : ℕ) : ℝ) / (Q.totient : ℝ) := by
    congr 1
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ M + h0), Nat.cast_add, Nat.cast_one,
        Nat.cast_add, Nat.cast_sub hMt, Nat.cast_one]; ring
  rw [hsum_eq, ← hdiff_R, sub_div]
  rw [abs_le] at h1' h2' ⊢
  constructor <;> linarith

/-- Shifted prime-only Chebyshev sum `thetaPrime` over `n ∈ Icc M t` in an AP under GRH. -/
lemma sum_thetaPrime_Icc_mod_approx_t {Q a M t h0 : ℕ} {C_grh : ℝ}
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime a Q) (hM3 : 3 ≤ M) (hMt : M ≤ t) (ht2M : t ≤ 2 * M) (hh0 : h0 ≤ M)
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    |(∑ n ∈ (Finset.Icc M t).filter (fun n => (n + h0) % Q = a % Q), thetaPrime (n + h0)) -
      ((t - M + 1 : ℕ) : ℝ) / (Q.totient : ℝ)| ≤
      2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (Q : ℝ) * (M : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2 := by
  set S := (Finset.Icc M t).filter (fun n => (n + h0) % Q = a % Q)
  have hdiff : |(∑ n ∈ S, thetaPrime (n + h0)) - (∑ n ∈ S, ArithmeticFunction.vonMangoldt (n + h0))| ≤
      4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2 := by
    have hsplit1 := Finset.sum_filter_add_sum_filter_not S (fun n => (n + h0).Prime) (fun n => thetaPrime (n + h0))
    have hsplit2 := Finset.sum_filter_add_sum_filter_not S (fun n => (n + h0).Prime) (fun n => ArithmeticFunction.vonMangoldt (n + h0))
    have hprime_eq : (∑ n ∈ S.filter (fun n => (n + h0).Prime), thetaPrime (n + h0)) =
        ∑ n ∈ S.filter (fun n => (n + h0).Prime), ArithmeticFunction.vonMangoldt (n + h0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hp : (n + h0).Prime := (mem_filter.mp hn).2
      rw [thetaPrime, if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hnp_theta : (∑ n ∈ S.filter (fun n => ¬ (n + h0).Prime), thetaPrime (n + h0)) = 0 :=
      Finset.sum_eq_zero fun n hn => by simp [thetaPrime, (mem_filter.mp hn).2]
    have hsub_eq : (∑ n ∈ S, thetaPrime (n + h0)) - (∑ n ∈ S, ArithmeticFunction.vonMangoldt (n + h0)) =
        -(∑ n ∈ S.filter (fun n => ¬ (n + h0).Prime), ArithmeticFunction.vonMangoldt (n + h0)) := by
      linarith
    rw [hsub_eq, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
    have hsub : S.filter (fun n => ¬ (n + h0).Prime) ⊆ (Finset.Icc M (2 * M)).filter (fun n => ¬ (n + h0).Prime) := fun n hn => by
      have h1 := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.1, h1.2.trans ht2M⟩, (mem_filter.mp hn).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans
      (sum_vonMangoldt_nonprime_le hM3 hh0)
  have hgrh_bd := sum_vonMangoldt_Icc_mod_approx_t hQ hcop hM3 hMt ht2M hh0 hC_grh hgrh
  have htri := abs_add_le ((∑ n ∈ S, thetaPrime (n + h0)) - (∑ n ∈ S, ArithmeticFunction.vonMangoldt (n + h0)))
    ((∑ n ∈ S, ArithmeticFunction.vonMangoldt (n + h0)) - ((t - M + 1 : ℕ) : ℝ) / (Q.totient : ℝ))
  have hadd_eq : ((∑ n ∈ S, thetaPrime (n + h0)) - (∑ n ∈ S, ArithmeticFunction.vonMangoldt (n + h0))) +
      ((∑ n ∈ S, ArithmeticFunction.vonMangoldt (n + h0)) - ((t - M + 1 : ℕ) : ℝ) / (Q.totient : ℝ)) =
      (∑ n ∈ S, thetaPrime (n + h0)) - ((t - M + 1 : ℕ) : ℝ) / (Q.totient : ℝ) := by ring
  rw [hadd_eq] at htri
  linarith

/-! ### Partial-sum approximations for `wRawOf` and `wRawOf * thetaPrime` on `Icc M t` -/

/-- Coprimality of the shifted CRT residue `a0 + h j` with `W * ∏ L i` when `L j = 1`. -/
lemma coprime_crt_shift_of_lcm {K D v a0 : ℕ} {h L : Fin K → ℕ} {j : Fin K}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hv_cop : Nat.Coprime (v + h j) (TZPS.primorial D))
    (hLj : L j = 1) (hL_copW : ∀ i : Fin K, Nat.Coprime (L i) (TZPS.primorial D))
    (ha0_W : a0 % TZPS.primorial D = v % TZPS.primorial D)
    (ha0_L : ∀ i : Fin K, L i ∣ a0 + h i) :
    Nat.Coprime (a0 + h j) (TZPS.primorial D * ∏ i : Fin K, L i) := by
  have hW : Nat.Coprime (a0 + h j) (TZPS.primorial D) := by
    have hmod : (a0 + h j) ≡ (v + h j) [MOD TZPS.primorial D] :=
      Nat.ModEq.add_right (h j) ha0_W
    rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
    exact hv_cop.gcd_eq_one
  refine hW.mul_right (Nat.Coprime.prod_right fun i _ => ?_)
  by_cases hij : i = j
  · subst hij; rw [hLj]; exact Nat.coprime_one_right _
  · exact (TZPS.coprime_of_dvd_shifted hinj hbd hij (ha0_L i) dvd_rfl (hL_copW i)).symm

private lemma S1_Icc_t_approx {K R D M t v : ℕ} {h : Fin K → ℕ} {B_lam : ℝ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hM1 : 1 ≤ M) (hMt : M ≤ t) (hv : v < TZPS.primorial D)
    (y : (Fin K → ℕ) → ℝ) (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hB_nn : 0 ≤ B_lam) (hB : ∀ d ∈ TupleBox K R (TZPS.primorial D), |lambdaOfY K R (TZPS.primorial D) y d| ≤ B_lam) :
    let W := TZPS.primorial D
    let lam := lambdaOfY K R W y
    |(∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2) -
      (((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) * Q1 K R W lam| ≤
      2 * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 := by
  intro W lam
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hv_mod : v % W = v := Nat.mod_eq_of_lt hv
  have hsq_exp : (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2) =
      ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
        lam d * lam e *
          (((Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i)).card : ℝ) := by
    have hred_m : ∀ m : ℕ, (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) =
        ∑ d ∈ TupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0 := fun m => by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hnd => ?_
      have h0 : lam d = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnd
      simp [h0]
    have hpt : ∀ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 =
        ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
          if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i then lam d * lam e else 0 := fun m _ => by
      rw [hred_m m, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : ((∀ i, d i ∣ m + h i) ∧ (∀ i, e i ∣ m + h i)) ↔ ∀ i, Nat.lcm (d i) (e i) ∣ m + h i :=
        ⟨fun ⟨h1, h2⟩ i => Nat.lcm_dvd (h1 i) (h2 i),
         fun hl => ⟨fun i => (Nat.dvd_lcm_left _ _).trans (hl i), fun i => (Nat.dvd_lcm_right _ _).trans (hl i)⟩⟩
      by_cases hd : ∀ i, d i ∣ m + h i
      · by_cases he : ∀ i, e i ∣ m + h i
        · simp [hd, he, hiff.mp ⟨hd, he⟩]
        · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ m + h i := fun hl => he (hiff.mpr hl).2
          simp [hd, he, hnl]
      · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ m + h i := fun hl => hd (hiff.mpr hl).1
        simp [hd, hnl]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; exact_mod_cast congrArg Finset.card (by ext m; simp only [mem_filter]; tauto)
  have hQ1_eq : Q1 K R W lam =
      ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
        if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
          lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ))
        else 0 := by
    unfold Q1; symm
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun d _ hnd => ?_).trans
      (Finset.sum_congr rfl fun d _ => Finset.sum_subset (Finset.filter_subset _ _) fun e _ hne => ?_)
    · refine Finset.sum_eq_zero fun e _ => ?_
      have h0 : lam d = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnd; simp [h0]
    · have h0 : lam e = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hne; simp [h0]
  rw [hsq_exp, hQ1_eq, Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ d ∈ TupleBox K R W, ∀ e ∈ TupleBox K R W,
      |lam d * lam e * (((Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i)).card : ℝ) -
        (((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) *
          (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0)| ≤ 2 * B_lam ^ 2 := by
    intro d hd e he
    have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp hd).1
    have he' := mem_SqfTupleBox_iff.mp (mem_filter.mp he).1
    have hlam_bd : |lam d * lam e| ≤ B_lam ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hB d hd) (hB e he) (abs_nonneg _) hB_nn
    split_ifs with hcop
    · have hL_pos : ∀ i : Fin K, 1 ≤ Nat.lcm (d i) (e i) := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (hd' i).1; omega) (by have := (he' i).1; omega))
      have hL_copW : ∀ i : Fin K, Nat.Coprime (Nat.lcm (d i) (e i)) W := fun i =>
        ((hd' i).2.2.2.mul_left (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (Nat.lcm (d u) (e u)) (Nat.lcm (d v) (e v)) := fun u v hne =>
        ((hcop u v hne).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).coprime_dvd_right
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      obtain ⟨a0, ha0_lt, ha0⟩ := crt_shifted_system hW_pos v h (fun i => Nat.lcm (d i) (e i)) hL_pos hL_copW hL_pair
      set Q := W * ∏ i : Fin K, Nat.lcm (d i) (e i)
      have hQ_pos : 1 ≤ Q := Nat.mul_pos hW_pos (Finset.prod_pos fun i _ => hL_pos i)
      have hfeq : (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i) =
          (Finset.Icc M t).filter (fun m => m % Q = a0) := by
        ext m; simp only [mem_filter]
        exact and_congr_right fun _ => by rw [← hv_mod]; exact ha0 m
      rw [hfeq]
      have hcnt := card_Icc_mod_approx_t hQ_pos ha0_lt hM1 hMt
      have hQ_cast : (Q : ℝ) = (W : ℝ) * ∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ) := by dsimp only [Q]; push_cast; rfl
      have hre : lam d * lam e * (((Finset.Icc M t).filter (fun m => m % Q = a0)).card : ℝ) -
          (((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) * (lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ))) =
          (lam d * lam e) * ((((Finset.Icc M t).filter (fun m => m % Q = a0)).card : ℝ) - ((t - M + 1 : ℕ) : ℝ) / (Q : ℝ)) := by
        rw [hQ_cast]; ring
      rw [hre, abs_mul]
      exact (mul_le_mul hlam_bd hcnt (abs_nonneg _) (sq_nonneg B_lam)).trans_eq (by ring)
    · rw [mul_zero, sub_zero]
      have hemp : (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m _ ⟨_, hmd⟩
        apply hcop; intro u v' hne
        exact ((coprime_of_dvd_shifted hinj hbd hne ((Nat.dvd_lcm_left _ _).trans (hmd u)) ((Nat.dvd_lcm_left _ _).trans (hmd v')) (hd' u).2.2.2).mul_right
            (coprime_of_dvd_shifted hinj hbd hne ((Nat.dvd_lcm_left _ _).trans (hmd u)) ((Nat.dvd_lcm_right _ _).trans (hmd v')) (hd' u).2.2.2)).mul_left
          ((coprime_of_dvd_shifted hinj hbd hne ((Nat.dvd_lcm_right _ _).trans (hmd u)) ((Nat.dvd_lcm_left _ _).trans (hmd v')) (he' u).2.2.2).mul_right
            (coprime_of_dvd_shifted hinj hbd hne ((Nat.dvd_lcm_right _ _).trans (hmd u)) ((Nat.dvd_lcm_right _ _).trans (hmd v')) (he' u).2.2.2))
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero]; positivity
  calc _ ≤ ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
        |lam d * lam e * (((Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i)).card : ℝ) -
          (((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) *
            (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
              lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ TupleBox K R W, ∑ _e ∈ TupleBox K R W, (2 * B_lam ^ 2) :=
      Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm d hd e he
    _ = 2 * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 800000 in
private lemma S2_Icc_t_approx {K R D M t v : ℕ} {h : Fin K → ℕ} {C_grh B_lam : ℝ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hRM : R < M) (hM3 : 3 ≤ M) (hMt : M ≤ t) (ht2M : t ≤ 2 * M) (hhM : ∀ i : Fin K, h i ≤ M)
    (hv : v < TZPS.primorial D) (j : Fin K) (hv_cop : Nat.Coprime (v + h j) (TZPS.primorial D))
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (y : (Fin K → ℕ) → ℝ) (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hB_nn : 0 ≤ B_lam) (hB : ∀ d ∈ TupleBox K R (TZPS.primorial D), |lambdaOfY K R (TZPS.primorial D) y d| ≤ B_lam) :
    let W := TZPS.primorial D
    let lam := lambdaOfY K R W y
    |(∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j)) -
      (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * Q2 R W j lam| ≤
      ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
        (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) := by
  intro W lam
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hv_mod : v % W = v := Nat.mod_eq_of_lt hv
  have hsq_exp : (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j)) =
      ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
        ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
          lam d * lam e *
            ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i),
              thetaPrime (m + h j) := by
    have hpt : ∀ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
        (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j) =
        ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
          ∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
            if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i then lam d * lam e * thetaPrime (m + h j) else 0 := fun m hm => by
      have hmI := mem_Icc.mp (mem_filter.mp hm).1
      by_cases hp : (m + h j).Prime
      · have hred_m : (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) =
            ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1), if ∀ i : Fin K, d i ∣ m + h i then lam d else 0 := by
          symm
          refine Finset.sum_subset (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).1) fun d hd hnd => ?_
          by_cases htb : d ∈ TupleBox K R W
          · have hdj_ne : d j ≠ 1 := fun h1 => hnd (mem_filter.mpr ⟨htb, h1⟩)
            have hdj_le : d j ≤ R := (mem_SqfTupleBox_iff.mp hd j).2.1
            have hnot_dvd : ¬ d j ∣ m + h j := fun hdvd => by
              rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
              · exact hdj_ne h1
              · omega
            have hnot_all : ¬ ∀ i : Fin K, d i ∣ m + h i := fun hall => hnot_dvd (hall j)
            simp [hnot_all]
          · have h0 : lam d = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp htb; simp [h0]
        rw [hred_m, sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : ((∀ i, d i ∣ m + h i) ∧ (∀ i, e i ∣ m + h i)) ↔ ∀ i, Nat.lcm (d i) (e i) ∣ m + h i :=
          ⟨fun ⟨h1, h2⟩ i => Nat.lcm_dvd (h1 i) (h2 i),
           fun hl => ⟨fun i => (Nat.dvd_lcm_left _ _).trans (hl i), fun i => (Nat.dvd_lcm_right _ _).trans (hl i)⟩⟩
        by_cases hd : ∀ i, d i ∣ m + h i
        · by_cases he : ∀ i, e i ∣ m + h i
          · simp [hd, he, hiff.mp ⟨hd, he⟩]
          · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ m + h i := fun hl => he (hiff.mpr hl).2
            simp [hd, he, hnl]
        · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ m + h i := fun hl => hd (hiff.mpr hl).1
          simp [hd, hnl]
      · have h0 : thetaPrime (m + h j) = 0 := by simp [thetaPrime, hp]
        simp [h0]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr (by ext m; simp only [mem_filter]; tauto) (fun _ _ => rfl)
  rw [hsq_exp]; unfold Q2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set E_per : ℝ := 2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
    4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2
  have hE_per_nn : 0 ≤ E_per := by dsimp only [E_per]; positivity
  have hterm : ∀ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
      ∀ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
      |lam d * lam e * (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i), thetaPrime (m + h j)) -
        (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)| ≤ B_lam ^ 2 * E_per := by
    intro d hd e he
    have hd_tb := (mem_filter.mp hd).1; have hdj := (mem_filter.mp hd).2
    have he_tb := (mem_filter.mp he).1; have hej := (mem_filter.mp he).2
    have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp hd_tb).1
    have he' := mem_SqfTupleBox_iff.mp (mem_filter.mp he_tb).1
    have hlam_bd : |lam d * lam e| ≤ B_lam ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hB d hd_tb) (hB e he_tb) (abs_nonneg _) hB_nn
    split_ifs with hcop
    · have hd_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp hd_tb).2.1
      have he_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp he_tb).2.1
      have hL_pos : ∀ i : Fin K, 1 ≤ Nat.lcm (d i) (e i) := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (hd' i).1; omega) (by have := (he' i).1; omega))
      have hL_copW : ∀ i : Fin K, Nat.Coprime (Nat.lcm (d i) (e i)) W := fun i =>
        ((hd' i).2.2.2.mul_left (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (Nat.lcm (d u) (e u)) (Nat.lcm (d v) (e v)) := fun u v hne =>
        (((hd_pair u v hne).mul_right (hcop u v hne)).mul_left ((hcop v u hne.symm).symm.mul_right (he_pair u v hne))).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) |>.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      obtain ⟨a0, ha0_lt, ha0⟩ := crt_shifted_system hW_pos v h (fun i => Nat.lcm (d i) (e i)) hL_pos hL_copW hL_pair
      set Q := W * ∏ i : Fin K, Nat.lcm (d i) (e i)
      have hQ_pos : 1 ≤ Q := Nat.mul_pos hW_pos (Finset.prod_pos fun i _ => hL_pos i)
      have ha0_mod : a0 % Q = a0 := Nat.mod_eq_of_lt ha0_lt
      have ha0_props := (ha0 a0).mpr ha0_mod
      have hcop_aQ : Nat.Coprime (a0 + h j) Q :=
        coprime_crt_shift_of_lcm hinj hbd hv_cop (by simp [hdj, hej]) hL_copW ha0_props.1 ha0_props.2
      have hfeq : (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i) =
          (Finset.Icc M t).filter (fun m => (m + h j) % Q = (a0 + h j) % Q) := by
        ext m; simp only [mem_filter]
        refine and_congr_right fun _ => ?_
        rw [← hv_mod, ha0 m]
        constructor
        · intro h1
          calc (m + h j) % Q = (m % Q + h j % Q) % Q := Nat.add_mod _ _ _
            _ = (a0 % Q + h j % Q) % Q := by rw [h1, ha0_mod]
            _ = (a0 + h j) % Q := (Nat.add_mod _ _ _).symm
        · intro h1
          have hme : m + h j ≡ a0 + h j [MOD Q] := h1
          have hmc : m ≡ a0 [MOD Q] := Nat.ModEq.add_right_cancel' (h j) hme
          change m % Q = a0 % Q at hmc
          rwa [ha0_mod] at hmc
      rw [hfeq]
      have hgrh_t := sum_thetaPrime_Icc_mod_approx_t hQ_pos hcop_aQ hM3 hMt ht2M (hhM j) hC_grh hgrh
      have htot_Q : Q.totient = W.totient * ∏ i : Fin K, (Nat.lcm (d i) (e i)).totient := by
        dsimp only [Q]
        rw [Nat.totient_mul (Nat.Coprime.prod_right fun i _ => (hL_copW i).symm)]
        congr 1
        have hgen : ∀ U : Finset (Fin K), (∏ i ∈ U, Nat.lcm (d i) (e i)).totient = ∏ i ∈ U, (Nat.lcm (d i) (e i)).totient := by
          intro U; induction U using Finset.induction_on with
          | empty => simp
          | insert x U hx ih =>
            rw [Finset.prod_insert hx, Finset.prod_insert hx,
                Nat.totient_mul (Nat.Coprime.prod_right fun y hy => hL_pair x y (fun heq => hx (heq ▸ hy))), ih]
        exact hgen Finset.univ
      have hQ_le : Q ≤ W * R ^ 2 := by
        have hprod_le : (∏ i : Fin K, Nat.lcm (d i) (e i)) ≤ R ^ 2 := by
          have h1 : (∏ i : Fin K, Nat.lcm (d i) (e i)) ≤ ∏ i : Fin K, (d i * e i) :=
            Finset.prod_le_prod' fun i _ => Nat.le_of_dvd (Nat.mul_pos (hd' i).1 (he' i).1)
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          rw [Finset.prod_mul_distrib] at h1
          rw [sq]
          exact h1.trans (Nat.mul_le_mul (mem_filter.mp hd_tb).2.2 (mem_filter.mp he_tb).2.2)
        exact Nat.mul_le_mul_left W hprod_le
      have hlog_le : Real.log (6 * (Q : ℝ) * (M : ℝ)) ≤ Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hQR : (Q : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hQ_le
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith
      have hlog_nn : 0 ≤ Real.log (6 * (Q : ℝ) * (M : ℝ)) := by
        refine Real.log_nonneg ?_
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        have hM3R : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
        nlinarith
      have herr_le : 2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (Q : ℝ) * (M : ℝ))) ^ 2 +
            4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2 ≤ E_per := by
        dsimp only [E_per]
        have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (M : ℝ)))
        linarith
      have htot_cast : (Q.totient : ℝ) = (W.totient : ℝ) * ∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ) := by
        rw [htot_Q]; push_cast; rfl
      have hre : lam d * lam e * (∑ m ∈ (Finset.Icc M t).filter (fun m => (m + h j) % Q = (a0 + h j) % Q), thetaPrime (m + h j)) -
          (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * (lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))) =
          (lam d * lam e) * ((∑ m ∈ (Finset.Icc M t).filter (fun m => (m + h j) % Q = (a0 + h j) % Q), thetaPrime (m + h j)) -
            ((t - M + 1 : ℕ) : ℝ) / (Q.totient : ℝ)) := by
        rw [htot_cast]; ring
      rw [hre, abs_mul]
      exact mul_le_mul hlam_bd (hgrh_t.trans herr_le) (abs_nonneg _) (sq_nonneg B_lam)
    · rw [mul_zero, sub_zero]
      have hemp : (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m _ ⟨_, hmd⟩
        apply hcop; intro u v' hne
        exact coprime_of_dvd_shifted hinj hbd hne ((Nat.dvd_lcm_left _ _).trans (hmd u))
          ((Nat.dvd_lcm_right _ _).trans (hmd v')) (hd' u).2.2.2
      rw [hemp, Finset.sum_empty, mul_zero, abs_zero]
      exact mul_nonneg (sq_nonneg B_lam) hE_per_nn
  have hsum1 : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
        |(∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
          lam d * lam e * (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i), thetaPrime (m + h j))) -
         (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
          (∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
            if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)|) ≤
      (((TupleBox K R W).filter (fun d => d j = 1)).card : ℝ) ^ 2 * (B_lam ^ 2 * E_per) := by
    calc (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
            |(∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
              lam d * lam e * (∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ m + h i), thetaPrime (m + h j))) -
             (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) *
              (∑ e ∈ (TupleBox K R W).filter (fun e => e j = 1),
                if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
                  lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)|)
        ≤ ∑ _d ∈ (TupleBox K R W).filter (fun d => d j = 1),
            ∑ _e ∈ (TupleBox K R W).filter (fun e => e j = 1), (B_lam ^ 2 * E_per) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hterm d hd e he)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  refine hsum1.trans ?_
  have hcle : (((TupleBox K R W).filter (fun d => d j = 1)).card : ℝ) ≤ ((TupleBox K R W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hcsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcle 2
  have hm := mul_le_mul_of_nonneg_right hcsq (mul_nonneg (sq_nonneg B_lam) hE_per_nn)
  linarith only [hm, show ((TupleBox K R W).card : ℝ) ^ 2 * (B_lam ^ 2 * E_per) =
    ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 * E_per by ring]

/-! ### Low Major Arc (`r ∣ W`) Approximation for `F_wSigned` -/

private lemma F_major_low_approx_aux (K : ℕ) (h : Fin K → ℕ)
    (hinj : Function.Injective h) (h_le : ∀ i : Fin K, h i ≤ akenoHConst)
    {D R M : ℕ} {C_grh C0 : ℝ}
    (hD_H : akenoHConst ≤ D) (hR2 : 2 ≤ R) (hRM : R < M) (hM_H : akenoHConst ≤ M)
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    (V : Finset ℕ) (hV_lt : ∀ v ∈ V, v < TZPS.primorial D)
    (hV_cop : ∀ v ∈ V, ∀ j : Fin K, Nat.Coprime (v + h j) (TZPS.primorial D))
    (hV_eq : V = VSet D)
    {r a : ℕ} (hr_dvd : r ∣ TZPS.primorial D) (hr_pos : 1 ≤ r) (β : ℝ) :
    let W := TZPS.primorial D
    let lam := lambdaOfY K R W (yMaynard W akenoB akenoTau R)
    let kap := (1 / (W.totient : ℝ)) * (∑ j : Fin K, Q2 R W j lam) -
      (Real.log (3 * (M : ℝ)) / (W : ℝ)) * Q1 K R W lam
    let E_low := (W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * K) *
      ((K : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))
    ‖F_wSignedOf K h D R M ((a : ℝ) / (r : ℝ) + β) -
      (∑ v ∈ V, ee ((a : ℝ) * (v : ℝ) / (r : ℝ))) * (kap : ℂ) * V_F M β‖ ≤
      (1 + 2 * Real.pi * (M : ℝ) * |β|) * E_low := by
  intro W lam kap E_low
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hM3 : 3 ≤ M := by unfold akenoHConst at hM_H; omega
  have hbdD : ∀ i : Fin K, h i ≤ D := fun i => (h_le i).trans hD_H
  have hhM : ∀ i : Fin K, h i ≤ M := fun i => (h_le i).trans hM_H
  set y := yMaynard W akenoB akenoTau R (K := K)
  have hy_supp : ∀ r', r' ∉ TupleBox K R W → y r' = 0 := fun _ hr' => yMaynard_supp hr'
  set B_lam : ℝ := (Real.log (R : ℝ) + C0) ^ (2 * K)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hBlam_nn : 0 ≤ B_lam := pow_nonneg (by linarith) _
  have hlam_bd : ∀ d ∈ TupleBox K R W, |lam d| ≤ B_lam := fun d _ =>
    abs_lambdaOfY_le (by omega) y hC0 hsqf1 hdiv_tot (fun r' => yMaynard_abs_le_one akenoB_pos.le hR2 r') d
  -- Split `F_wSignedOf` by residue class `v = m % W ∈ V`
  have hsplit_V : F_wSignedOf K h D R M ((a : ℝ) / (r : ℝ) + β) =
      ∑ v ∈ V, ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) *
        ∑ m ∈ Finset.Icc M (2 * M),
          ((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) * ee ((m : ℝ) * β) := by
    unfold F_wSignedOf
    have hpt : ∀ m ∈ Finset.Icc M (2 * M),
        (wSignedOf K h D R M m : ℂ) * ee ((m : ℝ) * ((a : ℝ) / (r : ℝ) + β)) =
        ∑ v ∈ V, ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) *
          (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) * ee ((m : ℝ) * β)) := by
      intro m _
      by_cases hmV : m % W ∈ V
      · rw [Finset.sum_eq_single (m % W)]
        · rw [if_pos rfl, mul_add, ee_add, ← mul_assoc, mul_comm (wSignedOf K h D R M m : ℂ)]
          have hmod_r : ee ((m : ℝ) * ((a : ℝ) / (r : ℝ))) = ee ((a : ℝ) * ((m % W : ℕ) : ℝ) / (r : ℝ)) := by
            obtain ⟨q, hq⟩ := hr_dvd
            have hdiv_mod : (m : ℝ) = ((m / W : ℕ) : ℝ) * (W : ℝ) + ((m % W : ℕ) : ℝ) := by
              have hnat := (Nat.div_add_mod m W).symm
              rw [mul_comm W (m / W)] at hnat
              exact_mod_cast hnat
            have hW_cast : (W : ℝ) = (r : ℝ) * (q : ℝ) := by exact_mod_cast hq
            have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            have harg : (m : ℝ) * ((a : ℝ) / (r : ℝ)) =
                (a : ℝ) * ((m % W : ℕ) : ℝ) / (r : ℝ) + ((((m / W) * q * a : ℕ) : ℤ) : ℝ) := by
              conv_lhs => rw [hdiv_mod, hW_cast]
              rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
              field_simp [hr_ne]; ring
            rw [harg, ee_add_int]
          rw [hmod_r]; ring
        · intro v _ hne; simp [hne.symm]
        · intro hnm; exact absurd hmV hnm
      · have hw0 : wSignedOf K h D R M m = 0 := by
          unfold wSignedOf wRawOf
          have hnot : m % TZPS.primorial D ∉ VSet D := hV_eq ▸ hmV
          rw [if_neg hnot, zero_mul]
        rw [hw0, Complex.ofReal_zero, zero_mul]
        symm; refine Finset.sum_eq_zero fun v hv => ?_
        have hne : m % W ≠ v := fun heq => hmV (heq ▸ hv)
        simp [hne]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
  rw [hsplit_V, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  set E_per_v : ℝ := ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
    ((K : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
      4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))
  have hlog3M_nn : 0 ≤ Real.log (3 * (M : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * M by omega))
  have hEv_nn : 0 ≤ E_per_v := by dsimp only [E_per_v]; positivity
  -- Bound each `v ∈ V` by Abel summation (`norm_sum_mul_ee_le`)
  have hv_bd : ∀ v ∈ V,
      ‖ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) *
          (∑ m ∈ Finset.Icc M (2 * M), ((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) * ee ((m : ℝ) * β)) -
        ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) * (kap : ℂ) * V_F M β‖ ≤
      (1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v := by
    intro v hv
    have hrew : ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) *
          (∑ m ∈ Finset.Icc M (2 * M), ((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) * ee ((m : ℝ) * β)) -
        ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) * (kap : ℂ) * V_F M β =
        ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) *
          ∑ m ∈ Finset.Icc M (2 * M),
            (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) - kap : ℝ) : ℂ) * ee ((m : ℝ) * β) := by
      unfold V_F; rw [mul_assoc, ← mul_sub]; congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [hrew, norm_mul, norm_ee, one_mul]
    have habel := norm_sum_mul_ee_le (a := M) (b := 2 * M) (by omega)
      (c := fun m => (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) - kap : ℝ) : ℂ))
      (β := β) (E := E_per_v) hEv_nn (fun t ht => ?_)
    · refine habel.trans_eq ?_
      have hsub : ((2 * M - M : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (show 2 * M - M = M by omega)
      rw [hsub]
    · have htI := mem_Icc.mp ht
      have hcast_sum : (∑ m ∈ Finset.Icc M t,
            (((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) - kap : ℝ) : ℂ)) =
          (((∑ m ∈ Finset.Icc M t, (if m % W = v then wSignedOf K h D R M m else 0)) -
            ((t - M + 1 : ℕ) : ℝ) * kap : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show t + 1 - M = t - M + 1 by omega]
      rw [hcast_sum, Complex.norm_real, Real.norm_eq_abs]
      -- Expand `∑_{m ∈ Icc M t, m % W = v} wSignedOf` into `∑_j S2^(j) - log(3M) * S1`
      have hv_in_VSet : v ∈ VSet D := hV_eq ▸ hv
      have hsum_wS : (∑ m ∈ Finset.Icc M t, if m % W = v then wSignedOf K h D R M m else 0) =
          (∑ j : Fin K, ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
            (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j)) -
          Real.log (3 * (M : ℝ)) * ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
            (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmv : m % W = v := (mem_filter.mp hm).2
        unfold wSignedOf wRawOf
        rw [if_pos (hmv.symm ▸ hv_in_VSet), ← Finset.mul_sum]; ring
      rw [hsum_wS]
      have hkap_mul : ((t - M + 1 : ℕ) : ℝ) * kap =
          (∑ j : Fin K, (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * Q2 R W j lam) -
          Real.log (3 * (M : ℝ)) * ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) * Q1 K R W lam) := by
        dsimp only [kap]; rw [← Finset.mul_sum]; ring
      rw [hkap_mul]
      have hsplit_sub : ((∑ j : Fin K, ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j)) -
            Real.log (3 * (M : ℝ)) * ∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2) -
          ((∑ j : Fin K, (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * Q2 R W j lam) -
            Real.log (3 * (M : ℝ)) * ((((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) * Q1 K R W lam)) =
          (∑ j : Fin K, ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j)) -
            (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * Q2 R W j lam)) -
          Real.log (3 * (M : ℝ)) * ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
              (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2) -
            (((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) * Q1 K R W lam) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsplit_sub]
      have htri := abs_sub
        (∑ j : Fin K, ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
            (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j)) -
          (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * Q2 R W j lam))
        (Real.log (3 * (M : ℝ)) * ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
            (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2) -
          (((t - M + 1 : ℕ) : ℝ) / (W : ℝ)) * Q1 K R W lam))
      have hS1_err := S1_Icc_t_approx hinj hbdD (by omega) htI.1 (hV_lt v hv) y hy_supp hBlam_nn hlam_bd
      have hS2_err : |∑ j : Fin K, ((∑ m ∈ (Finset.Icc M t).filter (fun m => m % W = v),
            (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ m + h i then lam d else 0) ^ 2 * thetaPrime (m + h j)) -
          (((t - M + 1 : ℕ) : ℝ) / (W.totient : ℝ)) * Q2 R W j lam)| ≤
          (K : ℝ) * (((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
            (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
              4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _j : Fin K, (((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
              (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
                4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2)) :=
            Finset.sum_le_sum fun j _ => S2_Icc_t_approx hinj hbdD hRM hM3 htI.1 htI.2 hhM (hV_lt v hv) j
              (hV_cop v hv j) hC_grh hgrh y hy_supp hBlam_nn hlam_bd
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [abs_mul, abs_of_nonneg hlog3M_nn] at htri
      have hS1_mul := mul_le_mul_of_nonneg_left hS1_err hlog3M_nn
      dsimp only [E_per_v]; linarith
  have hsum_V : (∑ v ∈ V,
        ‖ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) *
            (∑ m ∈ Finset.Icc M (2 * M), ((if m % W = v then wSignedOf K h D R M m else 0 : ℝ) : ℂ) * ee ((m : ℝ) * β)) -
          ee ((a : ℝ) * (v : ℝ) / (r : ℝ)) * (kap : ℂ) * V_F M β‖) ≤
      (V.card : ℝ) * ((1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v) := by
    calc _ ≤ ∑ _v ∈ V, ((1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v) := Finset.sum_le_sum hv_bd
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hsum_V.trans ?_
  have hV_le_W : (V.card : ℝ) ≤ (W : ℝ) := by
    rw [hV_eq]; exact_mod_cast VSet_card_le D
  have hTB_B : ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 ≤
      (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * K) := by
    have hTB := card_TupleBox_le (K := K) (W := W) (by omega : 1 ≤ R)
    have h1 : Real.log (R : ℝ) + 1 ≤ Real.log (R : ℝ) + C0 + 1 := by linarith
    have h2 : ((TupleBox K R W).card : ℝ) ≤ (R : ℝ) * (Real.log (R : ℝ) + C0 + 1) ^ K :=
      hTB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1 K) (Nat.cast_nonneg R))
    have h3 : ((TupleBox K R W).card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (2 * K) := by
      have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      rw [mul_pow, ← pow_mul, mul_comm K 2] at hs; exact hs
    have h4 : B_lam ^ 2 ≤ (Real.log (R : ℝ) + C0 + 1) ^ (4 * K) := by
      dsimp only [B_lam]; rw [← pow_mul, show 2 * K * 2 = 4 * K by ring]
      exact pow_le_pow_left₀ (by linarith) (by linarith) (4 * K)
    have h5 := mul_le_mul h3 h4 (sq_nonneg B_lam) (by positivity)
    refine h5.trans_eq ?_
    rw [mul_assoc, ← pow_add]; congr 2; ring
  have hfac_nn : 0 ≤ (K : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
      4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)) := by positivity
  have hE_le : (V.card : ℝ) * E_per_v ≤ E_low := by
    dsimp only [E_per_v, E_low]
    have h1 := mul_le_mul hV_le_W (mul_le_mul_of_nonneg_right hTB_B hfac_nn) hEv_nn (Nat.cast_nonneg W)
    exact h1.trans_eq (by ring)
  have hpi_nn : 0 ≤ 1 + 2 * Real.pi * (M : ℝ) * |β| := by positivity
  have hm := mul_le_mul_of_nonneg_left hE_le hpi_nn
  linarith only [hm, show (V.card : ℝ) * ((1 + 2 * Real.pi * (M : ℝ) * |β|) * E_per_v) =
    (1 + 2 * Real.pi * (M : ℝ) * |β|) * ((V.card : ℝ) * E_per_v) by ring]

/-- Low major-arc (`r ∣ W`) approximation for `F_wSigned D R M (a/r + β)`. -/
lemma F_major_low_approx {D R M : ℕ} {C_grh C0 : ℝ}
    (hD_H : akenoHConst ≤ D) (hR2 : 2 ≤ R) (hRM : R < M) (hM_H : akenoHConst ≤ M)
    (hC_grh : 0 < C_grh)
    (hgrh : ∀ q r X : ℕ, 0 < q → Nat.Coprime r q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    {r a : ℕ} (hr_dvd : r ∣ TZPS.primorial D) (hr_pos : 1 ≤ r) (β : ℝ) :
    let W := TZPS.primorial D
    let E_low := (W : ℝ) * (R : ℝ) ^ 2 * (Real.log (R : ℝ) + C0 + 1) ^ (6 * akenoK) *
      ((akenoK : ℝ) * (2 * C_grh * Real.sqrt (3 * (M : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (M : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ))) ^ 2) + 2 * Real.log (3 * (M : ℝ)))
    ‖F_wSigned D R M ((a : ℝ) / (r : ℝ) + β) -
      (∑ v ∈ VSet D, ee ((a : ℝ) * (v : ℝ) / (r : ℝ))) * (akenoKappa W R M : ℂ) * V_F M β‖ ≤
      (1 + 2 * Real.pi * (M : ℝ) * |β|) * E_low :=
  F_major_low_approx_aux akenoK akenoH akenoH_injective akenoH_le hD_H hR2 hRM hM_H
    hC_grh hgrh hC0 hsqf1 hdiv_tot (VSet D)
    (fun _ hv => mem_range.mp (mem_filter.mp hv).1)
    (fun _ hv j => (mem_filter.mp hv).2 j) rfl hr_dvd hr_pos β

end AkenoGap
