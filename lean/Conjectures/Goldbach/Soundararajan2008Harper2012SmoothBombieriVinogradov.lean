import Mathlib
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothLower
import Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov.SmoothCharSum

open SoundararajanHarperBV

private lemma smooth_ap_discrepancy_le {q N Y a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hchar : ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ≤ Y),
          χ (n : ZMod q)‖ ≤ B) :
    (letI := Classical.propDecidable;
      |((((Finset.Icc 1 N).filter (fun n : ℕ =>
          (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ n % q = a % q)).card : ℝ) -
        ((((Finset.Icc 1 N).filter (fun n : ℕ =>
          (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ Nat.Coprime n q)).card : ℝ) /
          (Nat.totient q : ℝ)))| ≤ B) := by
  have : NeZero q := ⟨by omega⟩
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ Nat.primeFactors n, p ≤ Y)
  have hS_ap : @Finset.filter ℕ (fun n : ℕ => (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ n % q = a % q)
      (fun _ => Classical.propDecidable _) (Finset.Icc 1 N) =
      S.filter (fun n => n % q = a % q) := by
    ext n; simp [S, and_assoc]
  have hS_cop : @Finset.filter ℕ (fun n : ℕ => (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ Nat.Coprime n q)
      (fun _ => Classical.propDecidable _) (Finset.Icc 1 N) =
      S.filter (fun n => Nat.Coprime n q) := by
    ext n; simp [S, and_assoc]
  rw [hS_ap, hS_cop]
  have haUnit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have haInv : IsUnit ((a : ZMod q)⁻¹) :=
    isUnit_of_dvd_one ⟨(a : ZMod q), (ZMod.inv_mul_of_unit _ haUnit).symm⟩
  have hTotPos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hTotNeC : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hCount : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hOrtho : ∑ n ∈ S, ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) =
      ((S.filter (fun n => n % q = a % q)).card : ℂ) * (q.totient : ℂ) := by
    have h1 : ∀ n ∈ S, (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q)) =
        if n % q = a % q then (q.totient : ℂ) else 0 := by
      intro n _
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ haUnit (n : ZMod q)]
      refine if_congr ?_ rfl rfl
      rw [eq_comm, ZMod.natCast_eq_natCast_iff']
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hSwap : ∑ n ∈ S, ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q) =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
  have hPrincipal : (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) *
      ∑ n ∈ S, (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      ((S.filter (fun n => Nat.Coprime n q)).card : ℂ) := by
    rw [MulChar.one_apply haInv, one_mul]
    have h1 : ∀ n ∈ S, (1 : DirichletCharacter ℂ q) (n : ZMod q) =
        if Nat.Coprime n q then (1 : ℂ) else 0 := by
      intro n _
      by_cases hcop : Nat.Coprime n q
      · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
      · simp [hcop, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hcop)]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  classical
  have hSplit : ((S.filter (fun n => n % q = a % q)).card : ℂ) * (q.totient : ℂ) =
      ((S.filter (fun n => Nat.Coprime n q)).card : ℂ) +
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q) := by
    rw [← hOrtho, hSwap,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      hPrincipal]
  have hDiff : ((((S.filter (fun n => n % q = a % q)).card : ℝ) -
      ((S.filter (fun n => Nat.Coprime n q)).card : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div]
    simp only [Complex.ofReal_natCast]
    have hdiv : ((S.filter (fun n => n % q = a % q)).card : ℂ) =
        ((S.filter (fun n => Nat.Coprime n q)).card : ℂ) / (q.totient : ℂ) +
        (q.totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q) := by
      have hmul := congrArg (fun z : ℂ => (q.totient : ℂ)⁻¹ * z) hSplit
      rw [mul_comm _ (q.totient : ℂ), ← mul_assoc, inv_mul_cancel₀ hTotNeC, one_mul,
        mul_add, ← div_eq_inv_mul] at hmul
      exact hmul
    rw [hdiv]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hDiff, norm_mul, norm_inv, Complex.norm_natCast,
    ← div_eq_inv_mul, div_le_iff₀ hTotPos]
  have hcard_le : ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ (q.totient : ℝ) := by
    have h1 : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card ≤
        Fintype.card (DirichletCharacter ℂ q) := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.erase_subset _ _)
    rw [hCount] at h1
    exact_mod_cast h1
  calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q)‖
      ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ‖χ ((a : ZMod q)⁻¹) * ∑ n ∈ S, χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), B := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hχne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
        rw [norm_mul]
        calc ‖χ ((a : ZMod q)⁻¹)‖ * ‖∑ n ∈ S, χ (n : ZMod q)‖
            ≤ 1 * ‖∑ n ∈ S, χ (n : ZMod q)‖ :=
              mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
          _ = ‖∑ n ∈ S, χ (n : ZMod q)‖ := one_mul _
          _ ≤ B := by
              have hS_eq : S = (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ≤ Y) := by
                ext n; simp [S]
              rw [hS_eq]
              exact hchar χ hχne
    _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * B := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.totient : ℝ) * B := mul_le_mul_of_nonneg_right hcard_le hB0
    _ = B * (q.totient : ℝ) := mul_comm _ _

theorem Conjectures.Goldbach.Soundararajan2008Harper2012SmoothBombieriVinogradov : (letI := Classical.propDecidable;
    ∀ δ ε A : ℝ, 0 < δ → δ ≤ 1 → 0 < ε → ε < 1 / 2 → 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧
        ∀ N Y : ℕ, X0 ≤ N → (N : ℝ) ^ δ ≤ (Y : ℝ) → Y ≤ N →
          ∀ a_choice : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → Nat.Coprime (a_choice q) q) →
            Finset.sum (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 2 - ε))))
              (fun q : ℕ =>
                |((((Finset.Icc 1 N).filter (fun n : ℕ =>
                    (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ n % q = a_choice q % q)).card : ℝ) -
                  ((((Finset.Icc 1 N).filter (fun n : ℕ =>
                    (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ Nat.Coprime n q)).card : ℝ) /
                    (Nat.totient q : ℝ)))|) ≤
              C * ((((Finset.Icc 1 N).filter (fun n : ℕ =>
                ∀ p ∈ Nat.primeFactors n, p ≤ Y)).card : ℝ) / (Real.log (N : ℝ)) ^ A)) := by
  intro δ ε A hδ hδ1 hε hε2 hA
  obtain ⟨C_char, hC_char, X₁, hX₁16, hChar⟩ := smooth_char_sum_bound δ ε hδ hε hε2
  obtain ⟨c_low, hc_low, X₂, hX₂16, hLow⟩ := psiSmooth_lower δ hδ hδ1
  have hlog_ev : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (N : ℝ)) ^ A ≤ (N : ℝ) ^ (ε / 2) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop A (show 0 < ε / 2 by linarith)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ A ≤ x ^ (ε / 2) := by
      filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hpow_nn : 0 ≤ x ^ (ε / 2) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn A), Real.norm_of_nonneg hpow_nn,
        one_mul] at hx
      exact hx
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h2
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp hlog_ev
  refine ⟨C_char / c_low, by positivity, max (max X₁ X₂) X₃,
    le_trans hX₁16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N Y hN hYN hYleN a_choice ha_choice
  have hNX₁ : X₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNX₂ : X₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNX₃ : X₃ ≤ N := le_trans (le_max_right _ _) hN
  have hN16 : 16 ≤ N := le_trans hX₁16 hNX₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set Q : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 2 - ε)) with hQ_def
  have hQR : (Q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - ε) := Nat.floor_le (by positivity)
  have hQleN : Q ≤ N := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_one] at h1
    exact_mod_cast le_trans hQR h1
  set B : ℝ := C_char * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) with hB_def
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      |((((@Finset.filter ℕ (fun n : ℕ =>
            (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ n % q = a_choice q % q)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) -
        (((@Finset.filter ℕ (fun n : ℕ =>
            (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ Nat.Coprime n q)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) /
          (Nat.totient q : ℝ))))| ≤ B := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    exact smooth_ap_discrepancy_le hq1 (ha_choice q hq1) hB0
      (fun χ hχ => hChar N Y q χ hNX₁ hYN hYleN (le_trans hqQ hQleN) hχ)
  have hsum : Finset.sum (Finset.Icc 1 Q)
      (fun q : ℕ =>
        |((((@Finset.filter ℕ (fun n : ℕ =>
            (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ n % q = a_choice q % q)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) -
          (((@Finset.filter ℕ (fun n : ℕ =>
            (∀ p ∈ Nat.primeFactors n, p ≤ Y) ∧ Nat.Coprime n q)
            (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) /
            (Nat.totient q : ℝ))))|) ≤
      C_char * (N : ℝ) ^ (1 - ε / 2) := by
    calc Finset.sum (Finset.Icc 1 Q) _
        ≤ ∑ _q ∈ Finset.Icc 1 Q, B := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 Q).card : ℝ) * B := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ = (Q : ℝ) * B := by rw [Nat.card_Icc]; simp
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - ε) * (C_char * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) :=
          mul_le_mul_of_nonneg_right hQR hB0
      _ = C_char * ((N : ℝ) ^ ((1 : ℝ) / 2 - ε) * (N : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) := by ring
      _ = C_char * (N : ℝ) ^ (1 - ε / 2) := by
          rw [← Real.rpow_add hN_pos]
          congr 2; ring
  have hpsi : c_low * (N : ℝ) ≤
      (((@Finset.filter ℕ (fun n : ℕ => ∀ p ∈ Nat.primeFactors n, p ≤ Y)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ)) := by
    have hlow := hLow N Y hNX₂ hYN hYleN
    unfold psiSmooth isSmooth at hlow
    have hfeq : @Finset.filter ℕ (fun n : ℕ => ∀ p ∈ Nat.primeFactors n, p ≤ Y)
        (fun _ => Classical.propDecidable _) (Finset.Icc 1 N) =
        (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ Nat.primeFactors n, p ≤ Y) := by
      ext n; simp
    simpa [hfeq] using hlow
  have hlogA : (Real.log (N : ℝ)) ^ A ≤ (N : ℝ) ^ (ε / 2) := hX₃ N hNX₃
  have hlogA_pos : 0 < (Real.log (N : ℝ)) ^ A := Real.rpow_pos_of_pos hlog_pos A
  have hN_eps_pos : 0 < (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hN_pos (ε / 2)
  have hN_div : (N : ℝ) ^ (1 - ε / 2) = (N : ℝ) / (N : ℝ) ^ (ε / 2) := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one]
  calc Finset.sum (Finset.Icc 1 Q) _
      ≤ C_char * (N : ℝ) ^ (1 - ε / 2) := hsum
    _ = (C_char / c_low) * ((c_low * (N : ℝ)) / (N : ℝ) ^ (ε / 2)) := by
        rw [hN_div]
        field_simp [hc_low.ne', hN_eps_pos.ne']
    _ ≤ (C_char / c_low) *
        (((@Finset.filter ℕ (fun n : ℕ => ∀ p ∈ Nat.primeFactors n, p ≤ Y)
          (fun _ => Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) /
          (Real.log (N : ℝ)) ^ A) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div₀ (by positivity) hpsi hlogA_pos hlogA
