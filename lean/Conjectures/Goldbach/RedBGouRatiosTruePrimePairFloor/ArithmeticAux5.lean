import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ArithmeticAux4

/-!
Helpers for the family ARITHMETIC, part 5: the detection identity (`detection`).

`Σ_{q ∣ N} Tq q N = Σ_{m,n} Λ(m) Λ(n) wt((m+n)/N) detectSum N m n`. The pairs with `(mn, N) = 1`
give `φ(N) Σ_{m+n=N, (mn,N)=1} Λ(m) Λ(n)`; the other pairs are bounded by `discTerm`; the pairs
`m + n = N` with `(mn, N) > 1` have `(m, N) > 1` and are bounded through `gbad`.
-/

namespace GouB2

open ArithmeticFunction

theorem coprimePart_eq_self {N k : ℕ} (hN : N ≠ 0) (h : Nat.Coprime k N) :
    coprimePart N k = N :=
  Nat.dvd_antisymm (coprimePart_dvd N k hN) (dvd_coprimePart hN dvd_rfl h.symm)

theorem coprime_of_add_eq {m n N : ℕ} (h : m + n = N) (hm : Nat.Coprime m N) :
    Nat.Coprime n N := by
  have h1 : Nat.gcd n N ∣ m := by
    have h2 : Nat.gcd n N ∣ m + n := by
      rw [h]
      exact Nat.gcd_dvd_right n N
    exact (Nat.dvd_add_left (Nat.gcd_dvd_left n N)).mp h2
  have h3 : Nat.gcd n N ∣ Nat.gcd m N := Nat.dvd_gcd h1 (Nat.gcd_dvd_right n N)
  rw [Nat.Coprime.gcd_eq_one hm] at h3
  exact Nat.dvd_one.mp h3

theorem wt_detector (N m n : ℕ) (hN : 1 ≤ N) :
    wt (((m + n : ℕ) : ℝ) / (N : ℝ)) *
        (if N ∣ m + n then ((Nat.totient N : ℕ) : ℂ) else 0) =
      if m + n = N then ((Nat.totient N : ℕ) : ℂ) else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  by_cases hdvd : N ∣ m + n
  · have hdvd' := hdvd
    obtain ⟨k, hk⟩ := hdvd'
    have hx : ((m + n : ℕ) : ℝ) / (N : ℝ) = (k : ℝ) := by
      rw [hk, Nat.cast_mul, mul_div_cancel_left₀ _ hN0]
    rw [if_pos hdvd, hx, wt_props_aux.1 k]
    by_cases hk1 : k = 1
    · have he : m + n = N := by rw [hk, hk1, mul_one]
      rw [if_pos hk1, one_mul, if_pos he]
    · have hne : m + n ≠ N := by
        intro h
        apply hk1
        have h2 : N * k = N * 1 := by rw [← hk, h, mul_one]
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      rw [if_neg hk1, zero_mul, if_neg hne]
  · have hne : m + n ≠ N := fun h => hdvd (by rw [h])
    rw [if_neg hdvd, mul_zero, if_neg hne]

theorem hasSum_Tq (q N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun p : ℕ × ℕ => ((vonMangoldt p.1 : ℝ) : ℂ) * ((vonMangoldt p.2 : ℝ) : ℂ) *
        wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)) * charSum q p.1 p.2) (Tq q N) := by
  by_cases hq : q = 0
  · have hT : Tq q N = 0 := by
      unfold Tq
      rw [dif_pos hq]
    have hc : ∀ m n, charSum q m n = 0 := fun m n => by
      unfold charSum
      rw [dif_pos hq]
    simp only [hT, hc, mul_zero]
    exact hasSum_zero
  · have : NeZero q := ⟨hq⟩
    have hT : Tq q N = ∑ χ ∈ prim q, χ (-1 : ZMod q) * Schi χ N := by
      unfold Tq
      rw [dif_neg hq]
    have hc : ∀ m n, charSum q m n =
        ∑ χ ∈ prim q, χ (-1 : ZMod q) * χ (m : ZMod q) * (star χ) (n : ZMod q) := fun m n => by
      unfold charSum
      rw [dif_neg hq]
    have h := hasSum_sum (s := prim q)
      (f := fun (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) => χ (-1 : ZMod q) *
        (((vonMangoldt p.1 : ℝ) : ℂ) * χ (p.1 : ZMod q) *
          (((vonMangoldt p.2 : ℝ) : ℂ) * (star χ) (p.2 : ZMod q)) *
          wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ))))
      (a := fun χ => χ (-1 : ZMod q) * Schi χ N)
      (fun χ _ => (Schi_eq_tsum_aux χ N hN).mul_left (χ (-1 : ZMod q)))
    have hfun : (fun p : ℕ × ℕ => ((vonMangoldt p.1 : ℝ) : ℂ) * ((vonMangoldt p.2 : ℝ) : ℂ) *
        wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)) * charSum q p.1 p.2) =
        fun p : ℕ × ℕ => ∑ χ ∈ prim q, χ (-1 : ZMod q) *
          (((vonMangoldt p.1 : ℝ) : ℂ) * χ (p.1 : ZMod q) *
            (((vonMangoldt p.2 : ℝ) : ℂ) * (star χ) (p.2 : ZMod q)) *
            wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ))) := by
      funext p
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    rw [hfun, hT]
    exact h

/-- The summand of `Σ_{q ∣ N} Tq q N` after orthogonality. -/
noncomputable def detA (N : ℕ) (p : ℕ × ℕ) : ℂ :=
  ((vonMangoldt p.1 : ℝ) : ℂ) * ((vonMangoldt p.2 : ℝ) : ℂ) *
    wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)) *
    (if coprimePart N (p.1 * p.2) ∣ p.1 + p.2 then
      ((Nat.totient (coprimePart N (p.1 * p.2)) : ℕ) : ℂ) else 0)

theorem hasSum_detA (N : ℕ) (hN : 1 ≤ N) : HasSum (detA N) (∑ q ∈ N.divisors, Tq q N) := by
  have h := hasSum_sum (s := N.divisors)
    (f := fun (q : ℕ) (p : ℕ × ℕ) => ((vonMangoldt p.1 : ℝ) : ℂ) * ((vonMangoldt p.2 : ℝ) : ℂ) *
        wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)) * charSum q p.1 p.2)
    (a := fun q => Tq q N) (fun q _ => hasSum_Tq q N hN)
  have hfun : detA N = fun p : ℕ × ℕ => ∑ q ∈ N.divisors,
      ((vonMangoldt p.1 : ℝ) : ℂ) * ((vonMangoldt p.2 : ℝ) : ℂ) *
        wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)) * charSum q p.1 p.2 := by
    funext p
    unfold detA
    rw [← detectSum_eq_aux N p.1 p.2 (by omega)]
    unfold detectSum
    rw [Finset.mul_sum]
  rw [hfun]
  exact h

/-- Coprime pairs, real part of the summand. -/
noncomputable def betaR (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  if Nat.Coprime (p.1 * p.2) N then vonMangoldt p.1 * vonMangoldt p.2 else 0

/-- Non-coprime pairs. -/
noncomputable def gammaR (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  if Nat.Coprime (p.1 * p.2) N then 0 else vonMangoldt p.1 * vonMangoldt p.2

/-- The coprime part of the summand: supported on `m + n = N`. -/
noncomputable def detB (N : ℕ) (p : ℕ × ℕ) : ℂ :=
  if p.1 + p.2 = N then ((Nat.totient N : ℕ) : ℂ) * ((betaR N p : ℝ) : ℂ) else 0

theorem detA_sub_detB (N : ℕ) (hN : 1 ≤ N) (p : ℕ × ℕ) :
    detA N p - detB N p = if Nat.Coprime (p.1 * p.2) N then 0 else detA N p := by
  have hN0 : N ≠ 0 := by omega
  by_cases hc : Nat.Coprime (p.1 * p.2) N
  · rw [if_pos hc, sub_eq_zero]
    unfold detA detB betaR
    rw [coprimePart_eq_self hN0 hc, if_pos hc, mul_assoc, wt_detector N p.1 p.2 hN]
    split_ifs with h
    · push_cast
      ring
    · rw [mul_zero]
  · have h0 : detB N p = 0 := by
      unfold detB betaR
      rw [if_neg hc]
      simp
    rw [if_neg hc, h0, sub_zero]

theorem hasSum_detB (N : ℕ) :
    HasSum (detB N)
      (((Nat.totient N : ℕ) : ℂ) * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p : ℝ) : ℂ)) := by
  have h : HasSum (detB N) (∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, detB N p) :=
    hasSum_sum_of_ne_finset_zero (fun p hp => by
      unfold detB
      rw [if_neg (fun h => hp (Finset.HasAntidiagonal.mem_antidiagonal.mpr h))])
  have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, detB N p =
      ((Nat.totient N : ℕ) : ℂ) * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold detB
    rw [if_pos (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)]
  rw [← hs]
  exact h

theorem gsum_eq (N : ℕ) :
    gsum N = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p := by
  have h := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n => (vonMangoldt m : ℝ) * (vonMangoldt n : ℝ)) N
  calc gsum N = ∑ k ∈ Finset.range N.succ,
        (fun m n => (vonMangoldt m : ℝ) * (vonMangoldt n : ℝ)) k (N - k) := rfl
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, (vonMangoldt p.1 : ℝ) * (vonMangoldt p.2 : ℝ) := h.symm
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p +
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold betaR gammaR
        split_ifs
        · rw [add_zero]
        · rw [zero_add]

theorem gammaR_nonneg (N : ℕ) (p : ℕ × ℕ) : 0 ≤ gammaR N p := by
  unfold gammaR
  split_ifs
  · exact le_rfl
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

theorem gammaR_le (N : ℕ) (hN : 1 ≤ N) (p : ℕ × ℕ) (hp : p.1 + p.2 = N) :
    gammaR N p ≤ Real.log N * (Real.exp 20 * gbad N p.1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have he : 0 < Real.exp 20 := Real.exp_pos _
  unfold gammaR
  split_ifs with hc
  · exact mul_nonneg hlogN (mul_nonneg he.le (gbad_nonneg N p.1))
  · have hm : ¬ Nat.Coprime p.1 N := by
      intro hm
      exact hc (Nat.Coprime.mul_right hm.symm (coprime_of_add_eq hp hm).symm).symm
    have hg : gbad N p.1 = uterm N p.1 := if_neg hm
    have h1le : (p.1 : ℝ) ≤ N := by
      have : p.1 ≤ N := by omega
      exact_mod_cast this
    have h2le : p.2 ≤ N := by omega
    have hΛ2 : vonMangoldt p.2 ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
      · rw [h0, ArithmeticFunction.map_zero]
        exact hlogN
      · exact vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h2le))
    have hΛ1 : vonMangoldt p.1 ≤ Real.exp 20 * uterm N p.1 := by
      unfold uterm
      have hx : (p.1 : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr h1le
      have h3 : Real.exp (-20) ≤ Real.exp (20 * (-((p.1 : ℝ) / (N : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp 20 * Real.exp (-20) = 1 := by
        rw [← Real.exp_add]
        simp
      calc vonMangoldt p.1 = vonMangoldt p.1 * (Real.exp 20 * Real.exp (-20)) := by
            rw [h4, mul_one]
        _ ≤ vonMangoldt p.1 * (Real.exp 20 * Real.exp (20 * (-((p.1 : ℝ) / (N : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 he.le) vonMangoldt_nonneg
        _ = Real.exp 20 * (vonMangoldt p.1 * Real.exp (20 * (-((p.1 : ℝ) / (N : ℝ))))) := by
            ring
    rw [hg]
    calc vonMangoldt p.1 * vonMangoldt p.2
        ≤ Real.exp 20 * uterm N p.1 * Real.log N :=
          mul_le_mul hΛ1 hΛ2 vonMangoldt_nonneg (mul_nonneg he.le (uterm_nonneg N p.1))
      _ = Real.log N * (Real.exp 20 * uterm N p.1) := by ring

theorem sum_gammaR_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p ≤
      Real.log N * (Real.exp 20 * ∑' m, gbad N m) := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gbad N p.1 =
      ∑ k ∈ Finset.range N.succ, gbad N k :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m _ => gbad N m) N
  calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p
      ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, Real.log N * (Real.exp 20 * gbad N p.1) :=
        Finset.sum_le_sum fun p hp => gammaR_le N hN p (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = Real.log N * (Real.exp 20 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gbad N p.1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = Real.log N * (Real.exp 20 * ∑ k ∈ Finset.range N.succ, gbad N k) := by
        rw [h]
    _ ≤ Real.log N * (Real.exp 20 * ∑' m, gbad N m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((summable_gbad N hN).sum_le_tsum _ (fun m _ => gbad_nonneg N m))
          (Real.exp_pos _).le) hlogN

theorem norm_detC_le (N : ℕ) (p : ℕ × ℕ) :
    ‖(if Nat.Coprime (p.1 * p.2) N then (0 : ℂ) else detA N p)‖ ≤ discTerm N p.1 p.2 := by
  split_ifs with hc
  · rw [norm_zero]
    exact discTerm_nonneg N p.1 p.2
  · unfold detA discTerm
    rw [if_neg hc, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg, Real.norm_of_nonneg vonMangoldt_nonneg]
    have hD : ‖(if coprimePart N (p.1 * p.2) ∣ p.1 + p.2 then
        ((Nat.totient (coprimePart N (p.1 * p.2)) : ℕ) : ℂ) else 0)‖ =
        (if coprimePart N (p.1 * p.2) ∣ p.1 + p.2 then
          ((Nat.totient (coprimePart N (p.1 * p.2)) : ℕ) : ℝ) else 0) := by
      split_ifs <;> simp
    have hD0 : (0 : ℝ) ≤ (if coprimePart N (p.1 * p.2) ∣ p.1 + p.2 then
          ((Nat.totient (coprimePart N (p.1 * p.2)) : ℕ) : ℝ) else 0) := by
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    rw [hD]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (wt_props_aux.2 _)
        (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)) hD0

theorem detection_aux :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ‖((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) - ∑ q ∈ N.divisors, Tq q N‖ ≤
        C * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨C1, hC1, hdisc⟩ := discrepancy_bound_aux ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 3) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_right _ _
  have hδε : 3 * δ ≤ ε := by
    have : δ ≤ ε / 3 := by
      rw [hδdef]
      exact min_le_left _ _
    linarith
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 1 / δ + 1 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ / δ := ⟨_, rfl⟩
  have hc1pos : 0 < c1 := by
    rw [hc1]
    positivity
  have hc3pos : 0 < c3 := by
    have h2δ : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ0
    have : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2δ
    rw [hc3]
    exact div_pos (inv_pos.mpr (by linarith)) hδ0
  refine ⟨Real.exp 20 * (c1 * c3) + C1, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hsummable, htsum⟩ := hdisc N hN
  obtain ⟨hLle, hBle⟩ := gbad_size δ hδ0 hδ1 N hN
  rw [← hc1] at hLle
  rw [← hc3] at hBle
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (N : ℝ) ^ δ := ⟨_, rfl⟩
  rw [← hX] at hLle hBle
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact Real.one_le_rpow hN1 hδ0.le
  have hX0 : 0 ≤ X := by linarith
  have hX3 : X ^ 3 ≤ (N : ℝ) ^ ε := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑' m, gbad N m := ⟨_, rfl⟩
  rw [← hB] at hBle
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact tsum_nonneg (gbad_nonneg N)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hφ0 : (0 : ℝ) ≤ Nat.totient N := Nat.cast_nonneg _
  have he : 0 < Real.exp 20 := Real.exp_pos _
  -- the non-coprime pairs on the antidiagonal
  have hγ0 : 0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p :=
    Finset.sum_nonneg fun p _ => gammaR_nonneg N p
  have hγ : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p ≤ Real.exp 20 * (c1 * c3) * (N : ℝ) ^ ε := by
    have h1 := sum_gammaR_le N hN
    rw [← hB] at h1
    have h2 : Real.log N ≤ c1 * X := by linarith
    have h3 : Real.log N * B ≤ c1 * X * (c3 * (X * X)) :=
      mul_le_mul h2 hBle hB0 (mul_nonneg hc1pos.le hX0)
    have h4 : 0 ≤ c1 * c3 := mul_nonneg hc1pos.le hc3pos.le
    calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p
        ≤ Real.log N * (Real.exp 20 * B) := h1
      _ = Real.exp 20 * (Real.log N * B) := by ring
      _ ≤ Real.exp 20 * (c1 * X * (c3 * (X * X))) := mul_le_mul_of_nonneg_left h3 he.le
      _ = Real.exp 20 * (c1 * c3) * X ^ 3 := by ring
      _ ≤ Real.exp 20 * (c1 * c3) * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hX3 (mul_nonneg he.le h4)
  -- the other pairs
  have hC : HasSum (fun p : ℕ × ℕ => if Nat.Coprime (p.1 * p.2) N then (0 : ℂ) else detA N p)
      (∑ q ∈ N.divisors, Tq q N -
        ((Nat.totient N : ℕ) : ℂ) * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p : ℝ) : ℂ)) := by
    have h := (hasSum_detA N hN).sub (hasSum_detB N)
    have hfun : (fun p : ℕ × ℕ => detA N p - detB N p) =
        fun p : ℕ × ℕ => if Nat.Coprime (p.1 * p.2) N then (0 : ℂ) else detA N p :=
      funext (detA_sub_detB N hN)
    rw [hfun] at h
    exact h
  have hnorm : ‖∑ q ∈ N.divisors, Tq q N -
      ((Nat.totient N : ℕ) : ℂ) * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p : ℝ) : ℂ)‖ ≤
        C1 * (Nat.totient N : ℝ) * (N : ℝ) ^ ε :=
    (hC.norm_le_of_bounded hsummable.hasSum (norm_detC_le N)).trans htsum
  have hsplit : ((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) - ∑ q ∈ N.divisors, Tq q N =
      ((Nat.totient N : ℕ) : ℂ) * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p : ℝ) : ℂ) -
        (∑ q ∈ N.divisors, Tq q N -
          ((Nat.totient N : ℕ) : ℂ) *
            ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p : ℝ) : ℂ)) := by
    rw [gsum_eq N, Complex.ofReal_add]
    ring
  have hnγ : ‖((Nat.totient N : ℕ) : ℂ) *
      ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p : ℝ) : ℂ)‖ =
        (Nat.totient N : ℝ) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hγ0]
  rw [hsplit]
  calc ‖((Nat.totient N : ℕ) : ℂ) * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p : ℝ) : ℂ) -
        (∑ q ∈ N.divisors, Tq q N -
          ((Nat.totient N : ℕ) : ℂ) *
            ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p : ℝ) : ℂ))‖
      ≤ ‖((Nat.totient N : ℕ) : ℂ) * ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, gammaR N p : ℝ) : ℂ)‖ +
        ‖∑ q ∈ N.divisors, Tq q N -
          ((Nat.totient N : ℕ) : ℂ) *
            ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, betaR N p : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ (Nat.totient N : ℝ) * (Real.exp 20 * (c1 * c3) * (N : ℝ) ^ ε) +
          C1 * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by
        rw [hnγ]
        exact add_le_add (mul_le_mul_of_nonneg_left hγ hφ0) hnorm
    _ = (Real.exp 20 * (c1 * c3) + C1) * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by ring

end GouB2
