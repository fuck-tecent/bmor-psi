import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart026
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart027
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart028
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart029
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart030

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKCleanPayment

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem kClean_eventually_signedError_bound (i k j : ℕ)
    {Cscale δ : ℝ} (hC : 1 ≤ Cscale) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → x = 4 * M * T → L ≤ x →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale * x →
      |signedError S N Q α (betaDivisorPart β a) c a| ≤
        4 * (M + L) * x ^ (3 * δ) := by
  have hlog (B : ℕ) : ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ B ≤ x ^ δ := by
    simpa using betaPayment_eventually_log_mul_rpow_le 1 (by norm_num) B
      (b := 0) hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    betaPayment_eventually_tau_le i hδ,
    kClean_eventually_tau_le (k + 1) (show 1 ≤ Cscale + 1 by linarith) hδ,
    kClean_eventually_tau_le (j + 1) (show 1 ≤ Cscale + 1 by linarith) hδ,
    hlog j, hlog (2 * j)] with x hx hτi hτk hτj hlogj hlog2j
  intro M T L hM hT hL he hLx S N Q hS hN hQ α β c hα hβ hc a ha hax
  have hx0 : 0 < x := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hMx : 2 * M ≤ x := by nlinarith
  have hmpos : ∀ m ∈ S, 0 < m := by
    intro m hm
    have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
    exact_mod_cast this
  have hnpos : ∀ n ∈ N, 0 < n := by
    intro n hn
    have : (0 : ℝ) < n := by have := (hN n hn).1; linarith
    exact_mod_cast this
  have hα' : ∀ m ∈ S, |α m| ≤ x ^ δ := by
    intro m hm
    exact (hα m hm).trans (hτi m (hmpos m hm) (by
      have := (hS m hm).2; linarith))
  have hmass : (∑ n ∈ N, |betaDivisorPart β a n|) ≤ x ^ δ := by
    apply (sum_abs_betaDivisorPart_le k N β ha hβ).trans
    apply hτk a.natAbs (Int.natAbs_pos.mpr ha)
    have ha' : (a.natAbs : ℝ) = |(a : ℝ)| := by simp
    rw [ha']
    linarith
  have hprog : ∀ n ∈ N, ∀ m ∈ S, (m : ℤ) * n ≠ a →
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ x ^ δ := by
    intro n hn m hm hne
    have hne' : (m : ℤ) * n - a ≠ 0 := sub_ne_zero.mpr hne
    apply (sum_modEq_abs_le_fouvryTau j Q c hc m n a hne').trans
    apply hτj _ (Int.natAbs_pos.mpr hne')
    have hmn : (m : ℝ) * n ≤ x := by
      have := mul_le_mul (hS m hm).2 (hN n hn).2 (Nat.cast_nonneg n) (by positivity)
      nlinarith
    calc
      _ = |(m : ℝ) * n - (a : ℝ)| := by simp
      _ ≤ |(m : ℝ) * n| + |(a : ℝ)| := abs_sub _ _
      _ ≤ (Cscale + 1) * x := by rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * n)]; linarith
  have hHL : 0 ≤ 1 + Real.log L := by have := Real.log_nonneg hL; linarith
  have hHLx : 1 + Real.log L ≤ 1 + Real.log x := by
    have := Real.log_le_log (by linarith : 0 < L) hLx
    linarith
  have hcsum : (∑ q ∈ Q, |c q|) ≤ L * x ^ δ := by
    calc
      _ ≤ ∑ q ∈ Q, (fouvryTau (j + 1) q : ℝ) := by
        apply sum_le_sum
        intro q hq
        exact (hc q hq).trans (by exact_mod_cast fouvryTau_le_succ j q)
      _ ≤ ∑ q ∈ Ioc 0 ⌊L⌋₊, (fouvryTau (j + 1) q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ L * (1 + Real.log L) ^ j := by
        simpa using sum_fouvryTau_le_real (k := j + 1) (by omega) hL
      _ ≤ L * (1 + Real.log x) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHL hHLx j) hL0
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogj hL0
  have hcphi : (∑ q ∈ Q, |c q| / (q.totient : ℝ)) ≤ x ^ δ := by
    calc
      _ ≤ ∑ q ∈ Q, (fouvryTau j q : ℝ) / q.totient := by
        apply sum_le_sum
        intro q hq
        exact div_le_div_of_nonneg_right (hc q hq) (Nat.cast_nonneg _)
      _ ≤ ∑ q ∈ Ioc 0 ⌊L⌋₊, (fouvryTau j q : ℝ) / q.totient :=
        sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
      _ ≤ (1 + Real.log L) ^ (2 * j) := sum_fouvryTau_div_totient_le_real j hL
      _ ≤ (1 + Real.log x) ^ (2 * j) := pow_le_pow_left₀ hHL hHLx _
      _ ≤ _ := hlog2j
  have hcard := betaPayment_card_dyadic_le hM S hS
  have hp : 0 ≤ x ^ δ := Real.rpow_nonneg hx0.le _
  calc
    _ ≤ x ^ δ * (∑ n ∈ N, |betaDivisorPart β a n|) *
        ((S.card : ℝ) * x ^ δ + ∑ q ∈ Q, |c q| +
          (S.card : ℝ) * ∑ q ∈ Q, |c q| / (q.totient : ℝ)) :=
      signedError_abs_le_split S N Q α (betaDivisorPart β a) c a hp hp hα' hnpos hprog
    _ ≤ x ^ δ * x ^ δ * (2 * M * x ^ δ + L * x ^ δ + 2 * M * x ^ δ) := by
      gcongr
    _ = (4 * M + L) * x ^ (3 * δ) := by
      have hp3 : x ^ δ * x ^ δ * x ^ δ = x ^ (3 * δ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      calc
        _ = (4 * M + L) * (x ^ δ * x ^ δ * x ^ δ) := by ring
        _ = _ := by rw [hp3]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)

theorem kClean_divisorPart_power_saving (i k j : ℕ)
   {Cscale ε : ℝ} (hC : 1 ≤ Cscale) (hε : 0 < ε) :
   ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
     1 ≤ M → 1 ≤ T → 1 ≤ L → x = 4 * M * T →
     x ^ ε ≤ T → L ≤ x ^ (5 / 9 : ℝ) →
     ∀ S N Q : Finset ℕ,
     (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
     (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
     Q ⊆ Ioc 0 ⌊L⌋₊ →
     ∀ α β c : ℕ → ℝ,
     (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
     (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
     (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
     ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale * x →
     |signedError S N Q α (betaDivisorPart β a) c a| ≤
       x ^ (1 - min ε (4 / 9) / 2) := by
 let ρ : ℝ := min ε (4 / 9)
 have hρ : 0 < ρ := lt_min hε (by norm_num)
 have hρε : ρ ≤ ε := min_le_left _ _
 have hρ4 : ρ ≤ 4 / 9 := min_le_right _ _
 filter_upwards [eventually_ge_atTop (1 : ℝ),
   kClean_eventually_signedError_bound i k j hC (show 0 < ρ / 12 by linarith),
   betaPayment_eventually_log_mul_rpow_le 8 (by norm_num) 0
     (b := 1 - 3 * ρ / 4) (d := 1 - ρ / 2) (by linarith)]
   with x hx hb hpay
 intro M T L hM hT hL he hεT hLpower S N Q hS hN hQ α β c hα hβ hc a ha hax
 have hx0 : 0 < x := by linarith
 have hM0 : 0 ≤ M := by linarith
 have hLx : L ≤ x := by
   calc
     L ≤ x ^ (5 / 9 : ℝ) := hLpower
     _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
     _ = x := Real.rpow_one x
 have hρT : x ^ ρ ≤ T :=
   (Real.rpow_le_rpow_of_exponent_le hx hρε).trans hεT
 have hMpower : M ≤ x ^ (1 - ρ) := by
   rw [Real.rpow_sub hx0, Real.rpow_one]
   apply (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr
   have := mul_le_mul_of_nonneg_left hρT hM0
   nlinarith
 have hLpower' : L ≤ x ^ (1 - ρ) :=
   hLpower.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
 calc
   _ ≤ 4 * (M + L) * x ^ (3 * (ρ / 12)) :=
     hb M T L hM hT hL he hLx S N Q hS hN hQ α β c hα hβ hc a ha hax
   _ ≤ 4 * (x ^ (1 - ρ) + x ^ (1 - ρ)) * x ^ (3 * (ρ / 12)) := by
     gcongr
   _ = 8 * x ^ (1 - 3 * ρ / 4) := by
     calc
       _ = 8 * (x ^ (1 - ρ) * x ^ (3 * (ρ / 12))) := by ring
       _ = _ := by rw [← Real.rpow_add hx0]; congr 2; ring
   _ ≤ x ^ (1 - ρ / 2) := by simpa using hpay

theorem kClean_signedError_log_payment (i k j A : ℕ)
   {Cscale ε : ℝ} (hC : 1 ≤ Cscale) (hε : 0 < ε) :
   ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
     1 ≤ M → 1 ≤ T → 1 ≤ L → x = 4 * M * T →
     x ^ ε ≤ T → L ≤ x ^ (5 / 9 : ℝ) →
     ∀ S N Q : Finset ℕ,
     (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
     (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
     Q ⊆ Ioc 0 ⌊L⌋₊ →
     ∀ α β c : ℕ → ℝ,
     (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
     (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
     (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
     ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale * x →
     |signedError S N Q α (betaDivisorPart β a) c a| ≤ x / Real.log x ^ A ∧
     |signedError S N Q α β c a - signedError S N Q α (betaClean β a) c a| ≤
       x / Real.log x ^ A ∧
     |signedError S N Q α β c a| ≤
       |signedError S N Q α (betaClean β a) c a| + x / Real.log x ^ A := by
 have hρ : 0 < min ε (4 / 9 : ℝ) := lt_min hε (by norm_num)
 filter_upwards [eventually_ge_atTop (2 : ℝ),
   kClean_divisorPart_power_saving i k j hC hε,
   betaPayment_eventually_log_mul_rpow_le 1 (by norm_num) A
     (b := 1 - min ε (4 / 9) / 2) (d := 1) (by linarith)]
   with x hx hb hpay
 intro M T L hM hT hL he hεT hLpower S N Q hS hN hQ α β c hα hβ hc a ha hax
 have hx0 : 0 < x := by linarith
 have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
 have hbound := hb M T L hM hT hL he hεT hLpower
   S N Q hS hN hQ α β c hα hβ hc a ha hax
 have hpaid : |signedError S N Q α (betaDivisorPart β a) c a| ≤
     x / Real.log x ^ A := by
   apply (le_div_iff₀ (pow_pos hlog0 A)).mpr
   calc
     _ ≤ x ^ (1 - min ε (4 / 9) / 2) * (1 + Real.log x) ^ A :=
       mul_le_mul hbound
         (pow_le_pow_left₀ hlog0.le (by linarith) A)
         (pow_nonneg hlog0.le A) (Real.rpow_nonneg hx0.le _)
     _ ≤ x := by simpa only [one_mul, Real.rpow_one, mul_comm] using hpay
 have hsplit := signedError_eq_clean_add_divisorPart S N Q α β c a
 refine ⟨hpaid, ?_, ?_⟩
 · have hdiff : signedError S N Q α β c a -
       signedError S N Q α (betaClean β a) c a =
         signedError S N Q α (betaDivisorPart β a) c a := by linarith
   rw [hdiff]
   exact hpaid
 · calc
     _ = |signedError S N Q α (betaClean β a) c a +
         signedError S N Q α (betaDivisorPart β a) c a| := congrArg abs hsplit
     _ ≤ |signedError S N Q α (betaClean β a) c a| +
         |signedError S N Q α (betaDivisorPart β a) c a| := abs_add_le _ _
     _ ≤ _ := add_le_add le_rfl hpaid

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKCleanReduction

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem kClean_signedError_sq_le_nonzeroMode_c2
    {ι : Type*} {κ k ℓ j : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hj : 1 ≤ j) (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ i, 1 ≤ T i)
    (hN : ∀ i, ∀ n ∈ N i, T i ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T i)
    (hβ : ∀ i, ∀ n ∈ N i, |β i n| ≤ (fouvryTau k n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T i = x →
      x ^ ε ≤ T i → T i ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau ℓ m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) → ∀ a : ℤ,
      signedError S (N i) Q α (β i) c a ^ 2 ≤
        (∑ m ∈ S, α m ^ 2) * smoothWNonzeroMode M (N i) Q (β i) c a +
          x ^ 2 / Real.log x ^ A := by
  have hN' : ∀ i, N i ⊆ Ioc 0 ⌊2 * T i⌋₊ := by
    intro i n hn
    have hn' := hN i n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor hn'.2⟩
    have : (0 : ℝ) < n := by linarith [hT i]
    exact_mod_cast this
  have hT' : ∀ i, 1 ≤ 2 * T i := fun i => by linarith [hT i]
  filter_upwards [
    alpha_sq_mul_smoothWU_SWFamily_log_payment hk hℓ j (A + 1)
      (hSW.double_scale hT) hT' hN' hβ hε,
    kClean_dispersionUV_smooth_c2_dyadic_log_payment hℓ hk hj (A + 1),
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)] with x hzero huv hx hxlog
  intro i M L hM hL hMT hεT hTx hLx S Q hS hQ α c hα hc a
  have hMpos : 0 < M := by linarith
  have hLx' : L ≤ x := hLx.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hzero' := hzero i M L hM hL
    (show M * (2 * T i) ≤ x by
      nlinarith [mul_nonneg hMpos.le (show 0 ≤ T i by linarith [hT i])])
    hLx' (show x ^ ε ≤ 2 * T i by linarith [hT i])
    S Q hS hQ α c hα hc a
  have huv' := huv M (T i) L hM (hT i) hL hMT hTx hLx
    S (dyadicCutoffNatSupport M) (N i) Q hS
    (scaledDyadicCutoff_mem_natSupport hMpos) (hN i) hQ α (β i) c hα (hβ i) hc a
  have hQ0 : ∀ q ∈ Q, q ≠ 0 := fun q hq => (mem_Ioc.mp (hQ hq)).1.ne'
  have hdisp := signedError_sq_le_dyadicCutoff_dispersion hMpos
    S (N i) Q α (β i) c a hS
  rw [dispersionW_eq_smoothWMain_add_nonzeroMode hMpos (N i) Q (β i) c a hQ0]
    at hdisp
  have hsum : 0 ≤ ∑ m ∈ S, α m ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have he : 2 * (x ^ 2 / Real.log x ^ (A + 1)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_succ (Real.log x) A, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < Real.log x)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (sub_nonneg.mpr hxlog)]
  have hmain := mul_le_mul_of_nonneg_left
    (le_abs_self (smoothWMain M (N i) Q (β i) c a -
      smoothUMain M (N i) Q (β i) c a)) hsum
  have hu := mul_le_mul_of_nonneg_left
    (le_abs_self (dispersionU (dyadicCutoffNatSupport M) (N i) Q
      (fun m => scaledDyadicCutoff M m) (β i) c a -
      smoothUMain M (N i) Q (β i) c a)) hsum
  have hv := mul_le_mul_of_nonneg_left
    (neg_le_abs (dispersionV (dyadicCutoffNatSupport M) (N i) Q
      (fun m => scaledDyadicCutoff M m) (β i) c a -
      smoothUMain M (N i) Q (β i) c a)) hsum
  nlinarith

theorem kClean_signedError_sq_le_clean_nonzeroMode_c2
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε : ℝ} (hC : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T z = x →
      x ^ ε ≤ T z → T z ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale * x →
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        2 * (∑ m ∈ S, α m ^ 2) *
          smoothWNonzeroMode M (N z) Q (betaClean (β z) a) c a +
          x ^ 2 / Real.log x ^ A := by
  have hcleanβ : ∀ z : BetaCleanIndex T (ε / 2), ∀ n ∈ N z.index,
      |betaClean (β z.index) z.residue n| ≤ (fouvryTau (k + 1) n : ℝ) := by
    intro z n hn
    exact ((abs_betaClean_le _ _ _).trans (hβ z.index n hn)).trans
      (by exact_mod_cast fouvryTau_le_succ k n)
  have hreduce := kClean_signedError_sq_le_nonzeroMode_c2
    (k := k + 1) (ℓ := i + 1) (j := j + 1) (by omega) (by omega) (by omega)
    (A + 2) (hSW.betaClean hβ (show 0 < ε / 2 by positivity))
    (fun z : BetaCleanIndex T (ε / 2) => z.one_le_T)
    (fun z => hN z.index) hcleanβ (show 0 < ε / 2 by positivity)
  filter_upwards [hreduce, kClean_signedError_log_payment i k j (A + 2) hC hε,
    eventually_ge_atTop Cscale,
    Real.tendsto_log_atTop.eventually_ge_atTop (4 : ℝ)]
    with x hreduce hdelete hxC hlog
  intro z M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  have hx : 1 ≤ x := hC.trans hxC
  have hlowHalf : x ^ (ε / 2) ≤ T z :=
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith : ε / 2 ≤ ε)).trans hlow
  let z' : BetaCleanIndex T (ε / 2) :=
    ⟨z, a, Cscale * x, hT z, by nlinarith, ha, by simpa using hax,
      (kClean_aux_scale_rpow_le hC hxC hε).trans hlow⟩
  have hα' : ∀ m ∈ S, |α m| ≤ (fouvryTau (i + 1) m : ℝ) := by
    intro m hm
    exact (hα m hm).trans (by exact_mod_cast fouvryTau_le_succ i m)
  have hc' : ∀ q ∈ Q, |c q| ≤ (fouvryTau (j + 1) q : ℝ) := by
    intro q hq
    exact (hc q hq).trans (by exact_mod_cast fouvryTau_le_succ j q)
  have hclean := hreduce z' M L hM hL hscale hlowHalf hhigh hlevel
    S Q hS hQ α c hα' hc' a
  have hdeleted := (hdelete M (T z) L hM (hT z) hL hscale.symm hlow hlevel
    S (N z) Q hS (hN z) hQ α (β z) c hα (hβ z) hc a ha hax).1
  have hlog0 : 0 < Real.log x := by linarith
  have hB0 : 0 ≤ x / Real.log x ^ (A + 2) := by positivity
  have hdeletedSq :
      signedError S (N z) Q α (betaDivisorPart (β z) a) c a ^ 2 ≤
        (x / Real.log x ^ (A + 2)) ^ 2 := by
    nlinarith [sq_abs (signedError S (N z) Q α (betaDivisorPart (β z) a) c a),
      mul_nonneg (sub_nonneg.mpr hdeleted)
        (add_nonneg hB0 (abs_nonneg (signedError S (N z) Q α
          (betaDivisorPart (β z) a) c a)))]
  have hlogA : 1 ≤ Real.log x ^ (A + 2) :=
    one_le_pow₀ (by linarith : 1 ≤ Real.log x)
  have hdelpay : (x / Real.log x ^ (A + 2)) ^ 2 ≤
      x ^ 2 / Real.log x ^ (A + 2) := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg x) (pow_pos hlog0 _)
    nlinarith
  have hpay : 4 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog0)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 4 by nlinarith)]
  have hsplit := signedError_eq_clean_add_divisorPart S (N z) Q α (β z) c a
  have hsq : signedError S (N z) Q α (β z) c a ^ 2 ≤
      2 * signedError S (N z) Q α (betaClean (β z) a) c a ^ 2 +
        2 * signedError S (N z) Q α (betaDivisorPart (β z) a) c a ^ 2 := by
    rw [hsplit]
    nlinarith [sq_nonneg (signedError S (N z) Q α (betaClean (β z) a) c a -
      signedError S (N z) Q α (betaDivisorPart (β z) a) c a)]
  dsimp only [z'] at hclean
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKFirstGCD

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_sq_le_clean_firstGCD_truncated_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T z = x →
      x ^ ε ≤ T z → T z ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        2 * (∑ m ∈ S, α m ^ 2) *
          wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
            (betaClean (β z) a) c a
            (fun t ↦ (t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η) +
          x ^ 2 / Real.log x ^ A := by
  filter_upwards [
    kClean_signedError_sq_le_clean_nonzeroMode_c2 (i := i) (j := j) (A + 2) hSW hT hN hβ hCscale hε,
    wMaskedTail_uniformCutoff_alpha_log_payment i k j (A + 2) hη,
    betaClean_wMaskedTruncated_largeGCD_dyadic_kscale i k j (A + 2 : ℕ) hη hCscale,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)]
    with x hentry htail hlarge hx hlog
  intro z M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  have hM0 : 0 < M := by linarith
  have hMx : 2 * M ≤ x := by nlinarith [hT z]
  have hTx : 2 * T z ≤ x := by nlinarith [hT z]
  have hLx : L ≤ x := hlevel.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hSx : S ⊆ Ioc 0 ⌊x⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((hS m hm).2.trans hMx)⟩
    have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
    exact_mod_cast this
  have hNx : N z ⊆ Ioc 0 ⌊x⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((hN z n hn).2.trans hTx)⟩
    have : (0 : ℝ) < n := by have := (hN z n hn).1; have := hT z; linarith
    exact_mod_cast this
  have hQx : Q ⊆ Ioc 0 ⌊x⌋₊ :=
    hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hLx))
  have hcleanβ : ∀ n ∈ N z, |betaClean (β z) a n| ≤ (fouvryTau k n : ℝ) :=
    fun n hn ↦ (abs_betaClean_le _ _ _).trans (hβ z n hn)
  have ht := htail M hM0 S (N z) Q hSx hNx hQx α (betaClean (β z) a) c
    hα hcleanβ hc a (fun _ ↦ True)
  have hg := (hlarge M (T z) L hM (hT z) hL hscale hlevel S (N z) Q
    hS (hN z) hQ α (β z) c hα (hβ z) hc a hax
    (fun t ↦ x ^ η < (t.2.1.gcd t.2.2 : ℝ)) (fun _ _ hp ↦ hp)).2
  simp only [Real.rpow_natCast] at hg
  have hα0 : 0 ≤ ∑ m ∈ S, α m ^ 2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have htSigned :
      (∑ m ∈ S, α m ^ 2) *
        wMaskedTail M (wUniformCutoff M (x ^ η)) (N z) Q
          (betaClean (β z) a) c a (fun _ ↦ True) ≤ x ^ 2 / Real.log x ^ (A + 2) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hα0).trans ht
  have hgSigned :
      (∑ m ∈ S, α m ^ 2) *
        wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
          (betaClean (β z) a) c a
          (fun t ↦ x ^ η < (t.2.1.gcd t.2.2 : ℝ)) ≤ x ^ 2 / Real.log x ^ (A + 2) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hα0).trans hg
  have he := hentry z M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  rw [smoothWNonzeroMode_eq_firstGCD_small_add_large_add_tail
    M (x ^ η) (wUniformCutoff M (x ^ η)) (N z) Q (betaClean (β z) a) c a] at he
  have hlog0 : 0 < Real.log x := by linarith
  have hpay : 5 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog0)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 5 by nlinarith)]
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKHighOmegaReduction

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem highOmega_original_signedError_log_payment_kscale (i k j A : ℕ)
    {Cscale ε : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → 4 * M * T = x →
      x ^ ε ≤ T → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      |signedError S N Q α (betaHighOmega β (highOmegaCutoff x)) c a| ≤
          x / Real.log x ^ A ∧
      |signedError S N Q α β c a -
          signedError S N Q α (betaLowOmega β (highOmegaCutoff x)) c a| ≤
        x / Real.log x ^ A := by
  filter_upwards [
    kClean_signedError_log_payment i k j (A + 1) hCscale hε,
    betaClean_highOmega_signedError_log_payment_kscale i k j (A + 1) hCscale,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)]
    with x hdiv hhigh hx hlog
  intro M T L hM hT hL hscale hlow hlevel S N Q hS hN hQ α β c hα hβ hc a ha hax
  have hS' : S ⊆ Ioc 0 ⌊2 * M⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hS m hm).2⟩
    have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
    exact_mod_cast this
  have hN' : N ⊆ Ioc 0 ⌊2 * T⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hN n hn).2⟩
    have : (0 : ℝ) < n := by have := (hN n hn).1; linarith
    exact_mod_cast this
  have hLx : L ≤ x := hlevel.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hQx : Q ⊆ Ioc 0 ⌊x⌋₊ :=
    hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hLx))
  have hhighβ : ∀ n ∈ N,
      |betaHighOmega β (highOmegaCutoff x) n| ≤ (fouvryTau k n : ℝ) :=
    fun n hn => (abs_betaHighOmega_le _ _ _).trans (hβ n hn)
  have hd := (hdiv M T L hM hT hL hscale.symm hlow hlevel S N Q hS hN hQ
    α (betaHighOmega β (highOmegaCutoff x)) c hα hhighβ hc a ha hax).1
  have hh := (hhigh (2 * M) (2 * T) (by linarith) (by linarith)
    (by nlinarith) (by nlinarith) (by nlinarith) S N Q hS' hN' hQx
    α β c hα hβ hc a hax).1
  have hpay : 2 * (x / Real.log x ^ (A + 1)) ≤ x / Real.log x ^ A := by
    rw [pow_succ, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < Real.log x)).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlog
      (by positivity : 0 ≤ x / Real.log x ^ A)
  have hb : |signedError S N Q α (betaHighOmega β (highOmegaCutoff x)) c a| ≤
      x / Real.log x ^ A := by
    rw [signedError_eq_clean_add_divisorPart, betaClean_highOmega_comm]
    exact (abs_add_le _ _).trans ((add_le_add hh hd).trans (by linarith))
  refine ⟨hb, ?_⟩
  rw [signedError_eq_lowOmega_add_highOmega S N Q α β c a (highOmegaCutoff x), add_sub_cancel_left]
  exact hb

theorem signedError_sq_le_lowOmega_firstGCD_truncated_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T z = x →
      x ^ ε ≤ T z → T z ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        4 * (∑ m ∈ S, α m ^ 2) *
          wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
            (betaClean (β z) a) c a
            (fun t => (t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
              (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
              (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) +
          x ^ 2 / Real.log x ^ A := by
  have hN' : ∀ z, N z ⊆ Ioc 0 ⌊2 * T z⌋₊ := by
    intro z n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hN z n hn).2⟩
    have : (0 : ℝ) < n := by have := (hN z n hn).1; have := hT z; linarith
    exact_mod_cast this
  have hlowβ : ∀ z : BetaLowOmegaIndex T, ∀ n ∈ N z.index,
      |betaLowOmega (β z.index) (highOmegaCutoff z.scale) n| ≤ (fouvryTau k n : ℝ) :=
    fun z n hn => (abs_betaLowOmega_le _ _ _).trans (hβ z.index n hn)
  have hreduce := signedError_sq_le_clean_firstGCD_truncated_kscale
    (i := i) (j := j) (A + 2) (hSW.betaLowOmega hT hN' hβ)
    (fun z : BetaLowOmegaIndex T => hT z.index) (fun z => hN z.index) hlowβ hCscale hε hη
  filter_upwards [hreduce, highOmega_original_signedError_log_payment_kscale i k j (A + 2) hCscale hε,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)]
    with x hreduce hdelete hx hlog
  intro z M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  let z' : BetaLowOmegaIndex T := ⟨z, x, by nlinarith [hT z]⟩
  have he := hreduce z' M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  dsimp only [z'] at he
  rw [betaClean_lowOmega_comm, wMaskedTruncated_betaLowOmega] at he
  have hd := (hdelete M (T z) L hM (hT z) hL hscale hlow hlevel S (N z) Q hS
    (hN z) hQ α (β z) c hα (hβ z) hc a ha hax).1
  have hlog0 : 0 < Real.log x := by linarith
  have hdSq :
      signedError S (N z) Q α (betaHighOmega (β z) (highOmegaCutoff x)) c a ^ 2 ≤
        (x / Real.log x ^ (A + 2)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hlogA : 1 ≤ Real.log x ^ (A + 2) :=
    one_le_pow₀ (by linarith : 1 ≤ Real.log x)
  have hdelpay : (x / Real.log x ^ (A + 2)) ^ 2 ≤
      x ^ 2 / Real.log x ^ (A + 2) := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg x) (pow_pos hlog0 _)
    nlinarith
  have hpay : 4 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog0)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 4 by nlinarith)]
  have hsq : signedError S (N z) Q α (β z) c a ^ 2 ≤
      2 * signedError S (N z) Q α (betaLowOmega (β z) (highOmegaCutoff x)) c a ^ 2 +
        2 * signedError S (N z) Q α (betaHighOmega (β z) (highOmegaCutoff x)) c a ^ 2 := by
    rw [signedError_eq_lowOmega_add_highOmega S (N z) Q α (β z) c a (highOmegaCutoff x)]
    nlinarith [sq_nonneg (signedError S (N z) Q α
        (betaLowOmega (β z) (highOmegaCutoff x)) c a -
      signedError S (N z) Q α (betaHighOmega (β z) (highOmegaCutoff x)) c a)]
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKDeltaReduction

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_sq_le_lowOmega_twoGCD_truncated_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M L : ℝ,
      1 ≤ M → 1 ≤ L → 4 * M * T z = x →
      x ^ ε ≤ T z → T z ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      Q ⊆ Ioc 0 ⌊L⌋₊ → ∀ α c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      signedError S (N z) Q α (β z) c a ^ 2 ≤
        4 * (∑ m ∈ S, α m ^ 2) *
          wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
            (betaClean (β z) a) c a
            (fun t ↦ ((t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
              (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
              (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) ∧
              (t.1.1.gcd t.1.2 : ℝ) ≤ x ^ η) +
          x ^ 2 / Real.log x ^ A := by
  filter_upwards [
    signedError_sq_le_lowOmega_firstGCD_truncated_kscale
      (i := i) (j := j) (A + 2) hSW hT hN hβ hCscale hε hη,
    betaClean_wMaskedTruncated_largeDelta_dyadic_kscale i k j (A + 2) hε hη hCscale,
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)]
    with x hentry hdelta hlog
  intro z M L hM hL hscale hlow hhigh hlevel S Q hS hQ α c hα hc a ha hax
  let P : WOriginalTuple → Prop := fun t ↦
    (t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
      (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
      (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x
  have hg := hdelta M (T z) L hM (hT z) hL hscale hlow hhigh hlevel
    S (N z) Q hS (hN z) hQ α (β z) c hα (hβ z) hc a hax
    (fun t ↦ P t ∧ x ^ η < (t.1.1.gcd t.1.2 : ℝ))
    (fun _ _ hp ↦ hp.2)
  have hα0 : 0 ≤ ∑ m ∈ S, α m ^ 2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hgSigned :
      (∑ m ∈ S, α m ^ 2) *
        wMaskedTruncated M (wUniformCutoff M (x ^ η)) (N z) Q
          (betaClean (β z) a) c a
          (fun t ↦ P t ∧ x ^ η < (t.1.1.gcd t.1.2 : ℝ)) ≤
        x ^ 2 / Real.log x ^ (A + 2) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hα0).trans hg
  have he := hentry z M L hM hL hscale hlow hhigh hlevel
    S Q hS hQ α c hα hc a ha hax
  rw [wMaskedTruncated_eq_delta_small_add_large M (x ^ η)
    (wUniformCutoff M (x ^ η)) (N z) Q (betaClean (β z) a) c a P] at he
  have hlog0 : 0 < Real.log x := by linarith
  have hpay : 5 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hlog0)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 5 by nlinarith)]
  dsimp only [P] at he hgSigned
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKModulusHighOmega

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaClean_modulusHighOmega_signedError_bound_kscale (i k j : ℕ) {Cscale : ℝ} (hCscale : 1 ≤ Cscale)
    {U V x : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 1 ≤ x)
    (hUV : U * V ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (S N Q : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊U⌋₊)
    (hN : N ⊆ Ioc 0 ⌊V⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (a : ℤ) (ha : |(a : ℝ)| ≤ Cscale*x) (ξ : ℝ) (hω : ∀ q ∈ Q, c q ≠ 0 → ξ < (q.primeFactors.card : ℝ)) :
    |signedError S N Q α (betaClean β a) c a| ≤
      (6*Cscale*(1+Real.log Cscale)^modulusHighOmegaLogExponent i k j) * (2 : ℝ) ^ (-ξ) * x *
        (1 + Real.log (2 * x)) ^ modulusHighOmegaLogExponent i k j := by
  have hxx : x ≤ Cscale*x := le_mul_of_one_le_left (by linarith) hCscale
  have hh := betaClean_modulusHighOmega_signedError_bound i k j hU hV (hx.trans hxx)
    (hUV.trans hxx) (hUx.trans hxx) (hVx.trans hxx) S N Q hS hN
    (hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hxx))) α β c hα hβ hc a ha ξ hω
  have hl := kscale_log_cost hCscale hx (modulusHighOmegaLogExponent i k j)
  calc
    _ ≤ 6*(2 : ℝ)^(-ξ)*(Cscale*x)*
        (1+Real.log (2*Cscale*x))^modulusHighOmegaLogExponent i k j := by
      simpa only [mul_assoc] using hh
    _ ≤ 6*(2 : ℝ)^(-ξ)*(Cscale*x)*
        ((1+Real.log Cscale)^modulusHighOmegaLogExponent i k j *
          (1+Real.log (2*x))^modulusHighOmegaLogExponent i k j) := by gcongr
    _ = _ := by ring

private theorem wu1689_kModulusHighOmega_dyadic_support {M : ℝ} (hM : 1 ≤ M)
    (S : Finset ℕ) (hS : ∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) :
    S ⊆ Ioc 0 ⌊2 * M⌋₊ := by
  intro m hm
  refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hS m hm).2⟩
  have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
  exact_mod_cast this

theorem betaClean_modulusHighOmega_signedError_dyadic_bound_kscale (i k j : ℕ)
    {Cscale : ℝ} (hCscale : 1 ≤ Cscale)
    {M T L x : ℝ} (hM : 1 ≤ M) (hT : 1 ≤ T) (hx : 1 ≤ x)
    (hscale : x = 4 * M * T) (hLx : L ≤ x)
    (S N Q : Finset ℕ)
    (hS : ∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hN : ∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T)
    (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (a : ℤ) (ha : |(a : ℝ)| ≤ Cscale*x)
    (ξ : ℝ) (hω : ∀ q ∈ Q, c q ≠ 0 → ξ < (q.primeFactors.card : ℝ)) :
    |signedError S N Q α (betaClean β a) c a| ≤
      (6*Cscale*(1+Real.log Cscale)^modulusHighOmegaLogExponent i k j) * (2 : ℝ) ^ (-ξ) * x *
        (1 + Real.log (2 * x)) ^ modulusHighOmegaLogExponent i k j := by
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ T := by linarith
  exact betaClean_modulusHighOmega_signedError_bound_kscale i k j hCscale
    (by linarith : 1 ≤ 2 * M) (by linarith : 1 ≤ 2 * T) hx
    (by nlinarith : (2 * M) * (2 * T) ≤ x)
    (by nlinarith : 2 * M ≤ x) (by nlinarith : 2 * T ≤ x)
    S N Q (wu1689_kModulusHighOmega_dyadic_support hM S hS)
    (wu1689_kModulusHighOmega_dyadic_support hT N hN)
    (hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hLx)))
    α β c hα hβ hc a ha ξ hω

theorem betaClean_modulusHighOmega_signedError_dyadic_log_payment_kscale (i k j A : ℕ)
    {Cscale : ℝ} (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → x = 4 * M * T → L ≤ x →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      (∀ q ∈ Q, c q ≠ 0 → highOmegaCutoff x < (q.primeFactors.card : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale*x →
      |signedError S N Q α (betaClean β a) c a| ≤ x / Real.log x ^ A := by
  have hlogC := Real.log_nonneg hCscale
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    highOmega_eventually_log_payment (6*Cscale*(1+Real.log Cscale)^modulusHighOmegaLogExponent i k j) (by positivity) (modulusHighOmegaLogExponent i k j) A]
    with x hx hpay
  intro M T L hM hT hscale hLx S N Q hS hN hQ α β c hα hβ hc hω a ha
  calc
    _ ≤ (6*Cscale*(1+Real.log Cscale)^modulusHighOmegaLogExponent i k j) * (2 : ℝ) ^ (-highOmegaCutoff x) * x *
        (1 + Real.log (2 * x)) ^ modulusHighOmegaLogExponent i k j :=
      betaClean_modulusHighOmega_signedError_dyadic_bound_kscale i k j hCscale hM hT hx hscale hLx
        S N Q hS hN hQ α β c hα hβ hc a ha (highOmegaCutoff x) hω
    _ = x * ((6*Cscale*(1+Real.log Cscale)^modulusHighOmegaLogExponent i k j) * (2 : ℝ) ^ (-highOmegaCutoff x) *
        (1 + Real.log (2 * x)) ^ modulusHighOmegaLogExponent i k j) := by ring
    _ ≤ x * (1 / Real.log x ^ A) :=
      mul_le_mul_of_nonneg_left hpay (by linarith)
    _ = _ := by ring

theorem modulusHighOmega_signedError_dyadic_log_payment_kscale (i k j A : ℕ)
    {Cscale ε : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → x = 4 * M * T →
      x ^ ε ≤ T → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      (∀ q ∈ Q, c q ≠ 0 → highOmegaCutoff x < (q.primeFactors.card : ℝ)) →
      ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
      |signedError S N Q α β c a| ≤ x / Real.log x ^ A := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ),
    betaClean_modulusHighOmega_signedError_dyadic_log_payment_kscale i k j (A + 1) hCscale,
    kClean_signedError_log_payment i k j (A + 1) hCscale hε] with x hx hlog hclean hdiv
  intro M T L hM hT hL hscale hlow hlevel S N Q hS hN hQ α β c hα hβ hc hω a ha hax
  have hLx : L ≤ x := hlevel.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
      (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hcpaid := hclean M T L hM hT hscale hLx S N Q hS hN hQ α β c hα hβ hc hω a hax
  have hdpaid := (hdiv M T L hM hT hL hscale hlow hlevel
    S N Q hS hN hQ α β c hα hβ hc a ha hax).1
  have hpay : 2 * (x / Real.log x ^ (A + 1)) ≤ x / Real.log x ^ A := by
    rw [pow_succ, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < Real.log x by linarith)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x / Real.log x ^ A)
      (show 0 ≤ Real.log x - 2 by linarith)]
  calc
    _ = |signedError S N Q α (betaClean β a) c a +
        signedError S N Q α (betaDivisorPart β a) c a| := by
      rw [← signedError_eq_clean_add_divisorPart]
    _ ≤ |signedError S N Q α (betaClean β a) c a| +
        |signedError S N Q α (betaDivisorPart β a) c a| := abs_add_le _ _
    _ ≤ x / Real.log x ^ (A + 1) + x / Real.log x ^ (A + 1) := by
      exact add_le_add hcpaid hdpaid
    _ = 2 * (x / Real.log x ^ (A + 1)) := by ring
    _ ≤ _ := hpay

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuGoldbachErrorFoundations

open scoped BigOperators

open Finset



open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable def largePrimeDivisors (n : ℕ) (z : ℝ) : Finset ℕ :=
  n.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ))

private theorem wu1446_largePrimeDivisors_prod_dvd (n : ℕ) (z : ℝ) :
    ∏ p ∈ largePrimeDivisors n z, p ∣ n := by
  have hsubset : largePrimeDivisors n z ⊆ n.primeFactors := Finset.filter_subset _ _
  exact (Finset.prod_dvd_prod_of_subset _ _ id hsubset).trans (Nat.prod_primeFactors_dvd n)

private theorem wu1446_real_pow_card_le_prod_of_mem_ge (s : Finset ℕ) (z : ℝ)
    (hz : 0 ≤ z) (hmem : ∀ p ∈ s, z ≤ (p : ℝ)) :
    z ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
  simpa only [Finset.prod_const] using
    (Finset.prod_le_prod₀ (fun _ _ => hz) hmem)

theorem largePrimeDivisors_card_le_twenty
    {n N : ℕ} {κ : ℝ}
    (hn1 : 1 ≤ n) (hnN : n < N) (hk : (1 : ℝ) / 21 < κ) :
    (largePrimeDivisors n ((N : ℝ) ^ κ)).card ≤ 20 := by
  let s := largePrimeDivisors n ((N : ℝ) ^ κ)
  have hNtwo : 2 ≤ N := by omega
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hNtwo
  have hk0 : 0 < κ := by nlinarith
  have hz0 : 0 ≤ (N : ℝ) ^ κ := Real.rpow_nonneg hN0 _
  have hs_ge :
      ((N : ℝ) ^ κ) ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
    apply wu1446_real_pow_card_le_prod_of_mem_ge
    · exact hz0
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  have hs_le_n_nat : ∏ p ∈ s, p ≤ n := by
    exact Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one hn1) (wu1446_largePrimeDivisors_prod_dvd n _)
  have hs_le_n : (∏ p ∈ s, (p : ℝ)) ≤ (n : ℝ) := by
    simpa using (show (((∏ p ∈ s, p : ℕ)) : ℝ) ≤ (n : ℝ) by exact_mod_cast hs_le_n_nat)
  by_contra hsCard
  have hs21 : 21 ≤ s.card := Nat.succ_le_of_lt (lt_of_not_ge hsCard)
  have hz1 : 1 < (N : ℝ) ^ κ := by
    simpa using Real.rpow_lt_rpow (show (0 : ℝ) ≤ 1 by positivity) hN1 hk0
  have hs21_ge : ((N : ℝ) ^ κ) ^ 21 ≤ ((N : ℝ) ^ κ) ^ s.card := by
    exact pow_le_pow_right₀ hz1.le hs21
  have hN_lt : (N : ℝ) < ((N : ℝ) ^ κ) ^ 21 := by
    have hk21 : (1 : ℝ) < κ * (21 : ℝ) := by
      nlinarith [hk]
    have hpowEq : ((N : ℝ) ^ κ) ^ 21 = (N : ℝ) ^ (κ * (21 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    calc
      (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := by simp
      _ < (N : ℝ) ^ (κ * (21 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hN1 hk21
      _ = ((N : ℝ) ^ κ) ^ 21 := hpowEq.symm
  have hN_lt_n : (N : ℝ) < (n : ℝ) := by
    exact lt_of_lt_of_le hN_lt <| le_trans hs21_ge <| le_trans hs_ge hs_le_n
  have hnN' : (n : ℝ) < N := by exact_mod_cast hnN
  exact (lt_irrefl (n : ℝ) (lt_trans hnN' hN_lt_n)).elim

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

section

-- Source: MathlibNt.SieveTheory.LiLiuGoldbachB10SieveProduct

noncomputable section

open scoped BigOperators

open Classical Filter

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable def goldbachB10PrimeProduct (N : ℕ) (Z : ℝ) : ℝ :=
  MertensTheorem.goldbachSieveProduct N (Nat.ceil Z)

private theorem wu1799_B10SieveProduct_delta_pos {η : ℝ} (hη : 0 < η) :
    0 < min (η / 7) 1 := by
  refine lt_min ?_ zero_lt_one
  positivity

private theorem wu1799_B10SieveProduct_one_add_cube_le
    {δ η : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδη : 7 * δ ≤ η) :
    (1 + δ) ^ 3 ≤ 1 + η := by
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith [sq_nonneg (δ - 1)]
  have hδ3 : δ ^ 3 ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_left hδ2 hδ0
    nlinarith
  have hmain : 3 * δ + 3 * δ ^ 2 + δ ^ 3 ≤ 7 * δ := by
    nlinarith
  nlinarith [hmain]

private theorem wu1799_B10SieveProduct_half_le_ceil_sub_one {Z : ℝ} (hZ : 2 ≤ Z) :
    Z / 2 ≤ ((Nat.ceil Z - 1 : ℕ) : ℝ) := by
  have hceil2r : (2 : ℝ) ≤ (Nat.ceil Z : ℝ) := hZ.trans (Nat.le_ceil Z)
  have hceil2 : 2 ≤ Nat.ceil Z := by exact_mod_cast hceil2r
  have hnat : Nat.ceil Z ≤ 2 * (Nat.ceil Z - 1) := by omega
  have hcast : (Nat.ceil Z : ℝ) ≤ 2 * ((Nat.ceil Z - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hZle : Z ≤ 2 * ((Nat.ceil Z - 1 : ℕ) : ℝ) := (Nat.le_ceil Z).trans hcast
  nlinarith

private theorem wu1799_B10SieveProduct_log_lower_of_two_mul_exp_le
    {A Z : ℝ} (hZ : 2 ≤ Z) (hZA : 2 * Real.exp A ≤ Z) :
    A ≤ Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by
  have hhalf := wu1799_B10SieveProduct_half_le_ceil_sub_one hZ
  have hExp : Real.exp A ≤ ((Nat.ceil Z - 1 : ℕ) : ℝ) := by
    have hmid : Real.exp A ≤ Z / 2 := by nlinarith
    exact hmid.trans hhalf
  have hlog := Real.log_le_log (Real.exp_pos A) hExp
  simpa [Real.log_exp] using hlog

private theorem wu1799_B10SieveProduct_log_transport
    {δ Z : ℝ} (hδ : 0 < δ) (hZ : 2 ≤ Z)
    (hZA : 2 * Real.exp (Real.log 2 / δ) ≤ Z) :
    Real.log Z ≤ (1 + δ) * Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by
  have hhalf := wu1799_B10SieveProduct_half_le_ceil_sub_one hZ
  have harg1le : (1 : ℝ) ≤ ((Nat.ceil Z - 1 : ℕ) : ℝ) := by
    nlinarith [hhalf]
  have harg0 : 0 < ((Nat.ceil Z - 1 : ℕ) : ℝ) := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZle : Z ≤ 2 * ((Nat.ceil Z - 1 : ℕ) : ℝ) := by
    nlinarith [hhalf]
  have hlog2div :
      Real.log 2 / δ ≤ Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) :=
    wu1799_B10SieveProduct_log_lower_of_two_mul_exp_le hZ hZA
  have hlog2le :
      Real.log 2 ≤ δ * Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog2div hδ.le
    have hδne : δ ≠ 0 := ne_of_gt hδ
    simpa [hδne, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hlogZ :
      Real.log Z ≤ Real.log (2 * (((Nat.ceil Z - 1 : ℕ) : ℝ))) := by
    exact Real.log_le_log hZ0 hZle
  calc
    Real.log Z ≤ Real.log (2 * (((Nat.ceil Z - 1 : ℕ) : ℝ))) := hlogZ
    _ = Real.log 2 + Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by
      rw [Real.log_mul (by positivity) (show (((Nat.ceil Z - 1 : ℕ) : ℝ)) ≠ 0 by positivity)]
    _ ≤ δ * Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
          Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by
            gcongr
    _ = (1 + δ) * Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by ring

private theorem wu1799_B10SieveProduct_absConst_div_log_le
    {δ C Z : ℝ} (hδ : 0 < δ) (hZ : 4 ≤ Z)
    (hZA : 2 * Real.exp (|C| / (δ * Real.exp (-Real.eulerMascheroniConstant))) ≤ Z) :
    |C| / Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) ≤
      δ * Real.exp (-Real.eulerMascheroniConstant) := by
  have hE : 0 < Real.exp (-Real.eulerMascheroniConstant) := Real.exp_pos _
  have hL :
      |C| / (δ * Real.exp (-Real.eulerMascheroniConstant)) ≤
        Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) :=
    wu1799_B10SieveProduct_log_lower_of_two_mul_exp_le (by linarith) hZA
  have hδE : 0 < δ * Real.exp (-Real.eulerMascheroniConstant) := mul_pos hδ hE
  have hceil4r : (4 : ℝ) ≤ (Nat.ceil Z : ℝ) := hZ.trans (Nat.le_ceil Z)
  have hceil4 : 4 ≤ Nat.ceil Z := by exact_mod_cast hceil4r
  have harg1 : (1 : ℝ) < ((Nat.ceil Z - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < Nat.ceil Z - 1 by omega)
  have hlogpos : 0 < Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := Real.log_pos harg1
  have hmul := mul_le_mul_of_nonneg_left hL hδE.le
  have hcancel :
      (δ * Real.exp (-Real.eulerMascheroniConstant)) *
          (|C| / (δ * Real.exp (-Real.eulerMascheroniConstant))) = |C| := by
    field_simp [hδ.ne', (Real.exp_pos _).ne']
  have hbound' :
      (δ * Real.exp (-Real.eulerMascheroniConstant)) *
          (|C| / (δ * Real.exp (-Real.eulerMascheroniConstant))) ≤
      (δ * Real.exp (-Real.eulerMascheroniConstant)) *
        Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := hmul
  have hbound : |C| ≤
      (δ * Real.exp (-Real.eulerMascheroniConstant)) *
        Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by
    simpa [hcancel] using hbound'
  exact (div_le_iff₀ hlogpos).2 <| by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hbound

theorem goldbachB10PrimeProduct_log_le_liuSingularSeries
    (η : ℝ) (hη : 0 < η) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ (N : ℕ), 4 ≤ N → ∀ _hEven : Even N, ∀ Z : ℝ, Z₀ ≤ Z →
      goldbachB10PrimeProduct N Z * Real.log Z ≤
        2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + η) *
          SingularSeries.liuSingularSeries N := by
  let δ : ℝ := min (η / 7) 1
  have hδ : 0 < δ := wu1799_B10SieveProduct_delta_pos hη
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_right _ _
  have hδη : 7 * δ ≤ η := by
    have hle : δ ≤ η / 7 := by
      dsimp [δ]
      exact min_le_left _ _
    nlinarith
  have hδcube : (1 + δ) ^ 3 ≤ 1 + η :=
    wu1799_B10SieveProduct_one_add_cube_le hδ0 hδ1 hδη
  obtain ⟨C, hC⟩ := MertensTheorem.sieve_product_asymptotic
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (SingularSeries.eventually_liuSingularSeriesTruncated_le δ hδ)
  let logThreshold : ℝ := 2 * Real.exp (Real.log 2 / δ)
  let errThreshold : ℝ :=
    2 * Real.exp (|C| / (δ * Real.exp (-Real.eulerMascheroniConstant)))
  let Z₀ : ℝ := max ((T + 1 : ℕ) : ℝ) (max 4 (max logThreshold errThreshold))
  refine ⟨Z₀, ?_, ?_⟩
  · dsimp [Z₀]
    exact le_trans (by norm_num : (2 : ℝ) ≤ 4)
      ((le_max_left 4 (max logThreshold errThreshold)).trans (le_max_right _ _))
  · intro N hN _hEven Z hZ
    have hZT : ((T + 1 : ℕ) : ℝ) ≤ Z := (le_max_left _ _).trans hZ
    have hZrest : max 4 (max logThreshold errThreshold) ≤ Z :=
      (le_max_right _ _).trans hZ
    have hZ4 : 4 ≤ Z := (le_max_left _ _).trans hZrest
    have hZlogErr : max logThreshold errThreshold ≤ Z := (le_max_right _ _).trans hZrest
    have hZlog : logThreshold ≤ Z := (le_max_left _ _).trans hZlogErr
    have hZerr : errThreshold ≤ Z := (le_max_right _ _).trans hZlogErr
    have hzNat : 3 ≤ Nat.ceil Z := by
      exact_mod_cast (show (3 : ℝ) ≤ (Nat.ceil Z : ℝ) from
        (show (3 : ℝ) ≤ Z by linarith).trans (Nat.le_ceil Z))
    have hzTrunc : 2 ≤ Nat.ceil Z - 1 := by omega
    have hlogArg1 : (1 : ℝ) < (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show 1 < Nat.ceil Z - 1 by omega)
    have hlogArgPos : 0 < (((Nat.ceil Z - 1 : ℕ) : ℝ)) := by linarith
    have hlogPos : 0 < Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) := Real.log_pos hlogArg1
    have hlogZPos : 0 < Real.log Z := Real.log_pos (by linarith)
    have hTnat1 : T + 1 ≤ Nat.ceil Z := by
      exact_mod_cast (hZT.trans (Nat.le_ceil Z))
    have hTnat : T ≤ Nat.ceil Z - 1 := by omega
    have hliuTrunc :
        SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) ≤
          (1 + δ) * SingularSeries.liuSingularSeries N := by
      exact hT (Nat.ceil Z - 1) hTnat N (by omega)
    have hsieveAbs :
        |goldbachB10PrimeProduct N Z -
            SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) *
              Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))| ≤
          |C| * SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
            (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := by
      have hbase := hC N (Nat.ceil Z) hzNat _hEven hN
      calc
        |goldbachB10PrimeProduct N Z -
            SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) *
              Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))|
          = |MertensTheorem.goldbachSieveProduct N (Nat.ceil Z) -
              SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) *
                Real.exp (-Real.eulerMascheroniConstant) /
                  Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))| := by
              rfl
        _ ≤ C * SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
              (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := hbase
        _ ≤ |C| * SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
              (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := by
              have hSpos :
                  0 < SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) :=
                SingularSeries.singularSeriesTruncated_pos N (Nat.ceil Z - 1) (by omega)
              have hterm :
                  0 ≤ SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                    (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := by
                positivity
              have hCabs :
                  C * (SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                      (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) ≤
                    |C| * (SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                      (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) :=
                mul_le_mul_of_nonneg_right (le_abs_self C) hterm
              calc
                C * SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                    (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2
                  = C * (SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                      (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) := by ring
                _ ≤ |C| * (SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                      (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) := hCabs
                _ = |C| * SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                      (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := by ring
    have hLegacyToLiu :
        SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) =
          2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) :=
      SingularSeries.singularSeriesTruncated_eq_two_mul_liuSingularSeriesTruncated
        N (Nat.ceil Z - 1) _hEven hzTrunc
    have hPrimeUpper :
        goldbachB10PrimeProduct N Z ≤
          2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
            (Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
              |C| / (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) := by
      have hsub :
          goldbachB10PrimeProduct N Z -
              SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) *
                Real.exp (-Real.eulerMascheroniConstant) /
                  Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) ≤
            |C| * SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
              (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := by
        exact (le_abs_self _).trans hsieveAbs
      have hupper :
          goldbachB10PrimeProduct N Z ≤
            SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) *
              Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
              |C| * SingularSeries.singularSeriesTruncated N (Nat.ceil Z - 1) /
                (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := by
        linarith
      rw [hLegacyToLiu] at hupper
      have hrew :
          2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
            |C| * (2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1)) /
              (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 =
          2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
            (Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
              |C| / (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) := by
        ring
      calc
        goldbachB10PrimeProduct N Z
          ≤ 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
            |C| * (2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1)) /
              (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := hupper
        _ = 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              (Real.exp (-Real.eulerMascheroniConstant) /
                  Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
                |C| / (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) := hrew
    have hLogTransport :
        Real.log Z ≤
          (1 + δ) * Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) :=
      wu1799_B10SieveProduct_log_transport hδ (by linarith) hZlog
    have hErrTransport :
        |C| / Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) ≤
          δ * Real.exp (-Real.eulerMascheroniConstant) :=
      wu1799_B10SieveProduct_absConst_div_log_le hδ (by linarith) hZerr
    have hTruncPos :
        0 ≤ SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) := by
      exact (SingularSeries.liuSingularSeriesTruncated_pos N (Nat.ceil Z - 1)).le
    have hBracketNonneg :
        0 ≤ Real.exp (-Real.eulerMascheroniConstant) /
              Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
            |C| / (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2 := by
      positivity
    have hMul1 :
        goldbachB10PrimeProduct N Z * Real.log Z ≤
          2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
            (Real.exp (-Real.eulerMascheroniConstant) /
                Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
              |C| / (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) *
            ((1 + δ) * Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right hPrimeUpper hlogZPos.le
      exact hmul.trans <| by
        gcongr
    have hMul2 :
        goldbachB10PrimeProduct N Z * Real.log Z ≤
          2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
            (1 + δ) *
            (Real.exp (-Real.eulerMascheroniConstant) +
              |C| / Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) := by
      calc
        goldbachB10PrimeProduct N Z * Real.log Z
          ≤ 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              (Real.exp (-Real.eulerMascheroniConstant) /
                  Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) +
                |C| / (Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) ^ 2) *
              ((1 + δ) * Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) := hMul1
        _ = 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              (1 + δ) *
              (Real.exp (-Real.eulerMascheroniConstant) +
                |C| / Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) := by
              field_simp [hlogPos.ne']
    have hMul3 :
        goldbachB10PrimeProduct N Z * Real.log Z ≤
          2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
            Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 2 := by
      have hsum :
          Real.exp (-Real.eulerMascheroniConstant) +
              |C| / Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ)) ≤
            Real.exp (-Real.eulerMascheroniConstant) + δ * Real.exp (-Real.eulerMascheroniConstant) := by
        linarith
      calc
        goldbachB10PrimeProduct N Z * Real.log Z
          ≤ 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              (1 + δ) *
              (Real.exp (-Real.eulerMascheroniConstant) +
                |C| / Real.log (((Nat.ceil Z - 1 : ℕ) : ℝ))) := hMul2
        _ ≤ 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              (1 + δ) *
              (Real.exp (-Real.eulerMascheroniConstant) +
                δ * Real.exp (-Real.eulerMascheroniConstant)) := by
              gcongr
        _ = 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 2 := by
              ring
    have hCoeffNonneg :
        0 ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 2 := by
      positivity
    have hMul4 :
        goldbachB10PrimeProduct N Z * Real.log Z ≤
          2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 3 *
            SingularSeries.liuSingularSeries N := by
      calc
        goldbachB10PrimeProduct N Z * Real.log Z
          ≤ 2 * SingularSeries.liuSingularSeriesTruncated N (Nat.ceil Z - 1) *
              Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 2 := hMul3
        _ ≤ 2 * ((1 + δ) * SingularSeries.liuSingularSeries N) *
              Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 2 := by
              gcongr
        _ = 2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 3 *
              SingularSeries.liuSingularSeries N := by
              ring
    have hfinalCoeff :
        2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 3 *
            SingularSeries.liuSingularSeries N ≤
          2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + η) *
            SingularSeries.liuSingularSeries N := by
      have hliuNonneg : 0 ≤ SingularSeries.liuSingularSeries N := by
        exact (SingularSeries.liuSingularSeries_pos N).le
      have hcoef :
          2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + δ) ^ 3 ≤
            2 * Real.exp (-Real.eulerMascheroniConstant) * (1 + η) := by
        gcongr
      exact mul_le_mul_of_nonneg_right hcoef hliuNonneg
    exact hMul4.trans hfinalCoeff

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuGoldbachB9LogGrid

open scoped BigOperators Topology

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open Filter Finset

open MathlibNt.SieveTheory.LiuWeight

open PrimeReciprocalLogRectangle

noncomputable def goldbachB9AlphaGridWidth : ℝ := 17 / 60

noncomputable def goldbachB9BetaGridWidth : ℝ := 1 / 4

noncomputable def goldbachB9AlphaGridPoint (n i : ℕ) : ℝ :=
  1 / 20 + (i : ℝ) / (n : ℝ) * goldbachB9AlphaGridWidth

noncomputable def goldbachB9BetaGridPoint (n j : ℕ) : ℝ :=
  1 / 4 + (j : ℝ) / (n : ℝ) * goldbachB9BetaGridWidth

noncomputable def goldbachB9AlphaGridStep (n : ℕ) : ℝ := goldbachB9AlphaGridWidth / n

noncomputable def goldbachB9BetaGridStep (n : ℕ) : ℝ := goldbachB9BetaGridWidth / n

theorem goldbachB9AlphaGridStep_pos {n : ℕ} (hn : 0 < n) :
    0 < goldbachB9AlphaGridStep n := by
  unfold goldbachB9AlphaGridStep goldbachB9AlphaGridWidth
  positivity

theorem goldbachB9BetaGridStep_pos {n : ℕ} (hn : 0 < n) :
    0 < goldbachB9BetaGridStep n := by
  unfold goldbachB9BetaGridStep goldbachB9BetaGridWidth
  positivity

theorem goldbachB9AlphaGridPoint_eq_step (n i : ℕ) :
    goldbachB9AlphaGridPoint n i = 1 / 20 + (i : ℝ) * goldbachB9AlphaGridStep n := by
  unfold goldbachB9AlphaGridPoint goldbachB9AlphaGridStep
  ring

theorem goldbachB9BetaGridPoint_eq_step (n i : ℕ) :
    goldbachB9BetaGridPoint n i = 1 / 4 + (i : ℝ) * goldbachB9BetaGridStep n := by
  unfold goldbachB9BetaGridPoint goldbachB9BetaGridStep
  ring

theorem goldbachB9AlphaGridPoint_succ (n i : ℕ) :
    goldbachB9AlphaGridPoint n (i + 1) =
      goldbachB9AlphaGridPoint n i + goldbachB9AlphaGridStep n := by
  rw [goldbachB9AlphaGridPoint_eq_step, goldbachB9AlphaGridPoint_eq_step]
  push_cast
  ring

theorem goldbachB9BetaGridPoint_succ (n i : ℕ) :
    goldbachB9BetaGridPoint n (i + 1) =
      goldbachB9BetaGridPoint n i + goldbachB9BetaGridStep n := by
  rw [goldbachB9BetaGridPoint_eq_step, goldbachB9BetaGridPoint_eq_step]
  push_cast
  ring

theorem goldbachB9AlphaGridPoint_pos (n i : ℕ) :
    0 < goldbachB9AlphaGridPoint n i := by
  unfold goldbachB9AlphaGridPoint goldbachB9AlphaGridWidth
  positivity

theorem goldbachB9BetaGridPoint_pos (n i : ℕ) :
    0 < goldbachB9BetaGridPoint n i := by
  unfold goldbachB9BetaGridPoint goldbachB9BetaGridWidth
  positivity

theorem goldbachB9AlphaGridPoint_lt_succ {n i : ℕ} (hn : 0 < n) :
    goldbachB9AlphaGridPoint n i < goldbachB9AlphaGridPoint n (i + 1) := by
  rw [goldbachB9AlphaGridPoint_succ]
  exact lt_add_of_pos_right _ (goldbachB9AlphaGridStep_pos hn)

theorem goldbachB9BetaGridPoint_lt_succ {n i : ℕ} (hn : 0 < n) :
    goldbachB9BetaGridPoint n i < goldbachB9BetaGridPoint n (i + 1) := by
  rw [goldbachB9BetaGridPoint_succ]
  exact lt_add_of_pos_right _ (goldbachB9BetaGridStep_pos hn)

theorem goldbachB9AlphaGridPoint_mono {n i j : ℕ} (hn : 0 < n) (hij : i ≤ j) :
    goldbachB9AlphaGridPoint n i ≤ goldbachB9AlphaGridPoint n j := by
  rw [goldbachB9AlphaGridPoint_eq_step, goldbachB9AlphaGridPoint_eq_step]
  have h := mul_le_mul_of_nonneg_right
    (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) (goldbachB9AlphaGridStep_pos hn).le
  linarith

theorem goldbachB9BetaGridPoint_mono {n i j : ℕ} (hn : 0 < n) (hij : i ≤ j) :
    goldbachB9BetaGridPoint n i ≤ goldbachB9BetaGridPoint n j := by
  rw [goldbachB9BetaGridPoint_eq_step, goldbachB9BetaGridPoint_eq_step]
  have h := mul_le_mul_of_nonneg_right
    (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) (goldbachB9BetaGridStep_pos hn).le
  linarith

theorem goldbachB9AlphaGridPoint_end {n : ℕ} (hn : 0 < n) :
    goldbachB9AlphaGridPoint n n = (1 / 3 : ℝ) := by
  unfold goldbachB9AlphaGridPoint goldbachB9AlphaGridWidth
  rw [div_self (Nat.cast_ne_zero.mpr hn.ne')]
  norm_num

theorem goldbachB9BetaGridPoint_end {n : ℕ} (hn : 0 < n) :
    goldbachB9BetaGridPoint n n = (1 / 2 : ℝ) := by
  unfold goldbachB9BetaGridPoint goldbachB9BetaGridWidth
  rw [div_self (Nat.cast_ne_zero.mpr hn.ne')]
  norm_num

theorem goldbachB9AlphaGridPoint_succ_le_end {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    goldbachB9AlphaGridPoint n (i + 1) ≤ (1 / 3 : ℝ) := by
  rw [← goldbachB9AlphaGridPoint_end hn]
  exact goldbachB9AlphaGridPoint_mono hn (Nat.succ_le_iff.mpr hi)

theorem goldbachB9BetaGridPoint_succ_le_end {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    goldbachB9BetaGridPoint n (i + 1) ≤ (1 / 2 : ℝ) := by
  rw [← goldbachB9BetaGridPoint_end hn]
  exact goldbachB9BetaGridPoint_mono hn (Nat.succ_le_iff.mpr hi)

theorem goldbachB9LogGridCell_cornerGap_ge {n : ℕ} (hn : 0 < n) (q : Fin n × Fin n) :
    (1 / 6 : ℝ) ≤ 1 - goldbachB9AlphaGridPoint n (q.1 + 1) -
      goldbachB9BetaGridPoint n (q.2 + 1) := by
  have ha := goldbachB9AlphaGridPoint_succ_le_end hn q.1.isLt
  have hb := goldbachB9BetaGridPoint_succ_le_end hn q.2.isLt
  linarith

theorem goldbachB9LogGridCell_cornerGap_pos {n : ℕ} (hn : 0 < n) (q : Fin n × Fin n) :
    0 < 1 - goldbachB9AlphaGridPoint n (q.1 + 1) -
      goldbachB9BetaGridPoint n (q.2 + 1) :=
  lt_of_lt_of_le (by norm_num) (goldbachB9LogGridCell_cornerGap_ge hn q)

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

section

-- Source: MathlibNt.SieveTheory.LiLiuGoldbachB9LogGridRegion

open MeasureTheory Set

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable section

def goldbachB9LogGridCell (n : ℕ) (q : Fin n × Fin n) : Set (ℝ × ℝ) :=
  Ioc (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1 + 1)) ×ˢ
    Ioc (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2 + 1))

def goldbachB9LogSourceRegion : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioc (4 / 53) (1 / 3) ∧ x.2 ∈ Ioc (1 / 3) ((1 - x.1) / 2)}

def goldbachB9LogAmbientBox : Set (ℝ × ℝ) :=
  Icc (1 / 20) (1 / 3) ×ˢ Icc (1 / 4) (1 / 2)

theorem measurableSet_goldbachB9LogGridCell (n : ℕ) (q : Fin n × Fin n) :
    MeasurableSet (goldbachB9LogGridCell n q) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem isCompact_goldbachB9LogAmbientBox : IsCompact goldbachB9LogAmbientBox :=
  isCompact_Icc.prod isCompact_Icc

theorem goldbachB9LogGridCell_pairwiseDisjoint {n : ℕ} (hn : 0 < n) :
    (Set.univ : Set (Fin n × Fin n)).Pairwise
      (Function.onFun Disjoint (goldbachB9LogGridCell n)) := by
  intro q _ r _ hqr
  change Disjoint (goldbachB9LogGridCell n q) (goldbachB9LogGridCell n r)
  rw [Set.disjoint_left]
  intro x hxq hxr
  change
    x.1 ∈ Ioc (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1 + 1)) ∧
      x.2 ∈ Ioc (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2 + 1))
    at hxq
  change
    x.1 ∈ Ioc (goldbachB9AlphaGridPoint n r.1) (goldbachB9AlphaGridPoint n (r.1 + 1)) ∧
      x.2 ∈ Ioc (goldbachB9BetaGridPoint n r.2) (goldbachB9BetaGridPoint n (r.2 + 1))
    at hxr
  by_cases hi : q.1 = r.1
  · have hj : q.2 ≠ r.2 := fun h => hqr (Prod.ext hi h)
    rcases lt_or_gt_of_ne hj with hjlt | hjgt
    · have hle := goldbachB9BetaGridPoint_mono hn
        (show (q.2 : ℕ) + 1 ≤ (r.2 : ℕ) by omega)
      exact not_lt_of_ge hle (hxr.2.1.trans_le hxq.2.2)
    · have hle := goldbachB9BetaGridPoint_mono hn
        (show (r.2 : ℕ) + 1 ≤ (q.2 : ℕ) by omega)
      exact not_lt_of_ge hle (hxq.2.1.trans_le hxr.2.2)
  · rcases lt_or_gt_of_ne hi with hilt | higt
    · have hle := goldbachB9AlphaGridPoint_mono hn
        (show (q.1 : ℕ) + 1 ≤ (r.1 : ℕ) by omega)
      exact not_lt_of_ge hle (hxr.1.1.trans_le hxq.1.2)
    · have hle := goldbachB9AlphaGridPoint_mono hn
        (show (r.1 : ℕ) + 1 ≤ (q.1 : ℕ) by omega)
      exact not_lt_of_ge hle (hxq.1.1.trans_le hxr.1.2)

theorem goldbachB9LogGridCell_subset_ambientBox {n : ℕ} (hn : 0 < n)
    (q : Fin n × Fin n) : goldbachB9LogGridCell n q ⊆ goldbachB9LogAmbientBox := by
  intro x hx
  have ha : (1 / 20 : ℝ) ≤ goldbachB9AlphaGridPoint n q.1 := by
    rw [goldbachB9AlphaGridPoint_eq_step]
    exact le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (goldbachB9AlphaGridStep_pos hn).le)
  have hb : (1 / 4 : ℝ) ≤ goldbachB9BetaGridPoint n q.2 := by
    rw [goldbachB9BetaGridPoint_eq_step]
    exact le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (goldbachB9BetaGridStep_pos hn).le)
  exact ⟨⟨ha.trans hx.1.1.le,
      hx.1.2.trans (goldbachB9AlphaGridPoint_succ_le_end hn q.1.isLt)⟩,
    ⟨hb.trans hx.2.1.le,
      hx.2.2.trans (goldbachB9BetaGridPoint_succ_le_end hn q.2.isLt)⟩⟩

theorem goldbachB9LogAmbientBox_gap {x : ℝ × ℝ} (hx : x ∈ goldbachB9LogAmbientBox) :
    (1 / 6 : ℝ) ≤ 1 - x.1 - x.2 := by
  linarith [hx.1.2, hx.2.2]

end

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

section

-- Source: MathlibNt.SieveTheory.LiLiuGoldbachB9LogGridLimit

open Finset MeasureTheory Set

open scoped ENNReal BigOperators Interval

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable section

open MathlibNt.SieveTheory.LiuWeight

open PrimeReciprocalLogRectangle

set_option maxHeartbeats 800000 in

theorem goldbachB9LogDensity_bounds {x : ℝ × ℝ}
    (hx : x ∈ goldbachB9LogAmbientBox) :
    0 ≤ liuLogDensity x ∧ liuLogDensity x ≤ 80 := by
  have hprod : (1 / 80 : ℝ) ≤ x.1 * x.2 := by
    calc
      (1 / 80 : ℝ) = (1 / 20 : ℝ) * (1 / 4 : ℝ) := by norm_num
      _ ≤ x.1 * x.2 := mul_le_mul hx.1.1 hx.2.1 (by norm_num) (by linarith [hx.1.1])
  change 0 ≤ 1 / (x.1 * x.2) ∧ 1 / (x.1 * x.2) ≤ 80
  constructor
  · exact one_div_nonneg.mpr (by linarith)
  · rw [div_le_iff₀ (by linarith : 0 < x.1 * x.2)]
    linarith

set_option maxHeartbeats 800000 in

theorem continuousOn_goldbachB9LogDensity :
    ContinuousOn liuLogDensity goldbachB9LogAmbientBox := by
  unfold liuLogDensity
  apply ContinuousOn.div continuousOn_const
    (continuous_fst.continuousOn.mul continuous_snd.continuousOn)
  intro x hx
  exact mul_ne_zero (by linarith [hx.1.1]) (by linarith [hx.2.1])

set_option maxHeartbeats 800000 in

theorem integrableOn_goldbachB9LogDensity {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hsub : s ⊆ goldbachB9LogAmbientBox) :
    IntegrableOn liuLogDensity s := by
  apply ContinuousOn.integrableOn_of_subset_isCompact continuousOn_goldbachB9LogDensity
    isCompact_goldbachB9LogAmbientBox hs hsub
  exact (lt_of_le_of_lt (measure_mono hsub)
    isCompact_goldbachB9LogAmbientBox.measure_lt_top).ne

end

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9ModulusSupport

noncomputable section

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem SignedWellFactorable.factorSupported {j : ℕ} {L : ℝ} {c : ℕ → ℝ}
    (hc : SignedWellFactorable j L c) (hL : 1 ≤ L) : factorSupported L c := by
  obtain ⟨γ,ζ,hγ,hζ,_,_,heq⟩ := hc.2 L 1 hL le_rfl (mul_one L)
  simpa only [← heq,mul_one] using factorConvolution_supported hγ hζ

theorem signedError_level_eq_of_support {L L' : ℝ} (hLL' : L ≤ L')
    (U V : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) (hc : factorSupported L c) :
    signedError U V (Ioc 0 ⌊L⌋₊) α β c a =
      signedError U V (Ioc 0 ⌊L'⌋₊) α β c a := by
  unfold signedError reducedModuli
  apply sum_subset (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono hLL')))
  intro q hq hnot
  have hz : c q = 0 := by
    by_contra hn
    obtain ⟨hq0,hqL⟩ := hc q hn
    exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq0,Nat.le_floor hqL⟩,(mem_filter.mp hq).2⟩)
  simp only [hz,zero_mul]

theorem signedError_levels_eq_of_support {L L' : ℝ}
    (U V : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ)
    (hc : factorSupported L c) (hc' : factorSupported L' c) :
    signedError U V (Ioc 0 ⌊L⌋₊) α β c a =
      signedError U V (Ioc 0 ⌊L'⌋₊) α β c a := by
  rcases le_total L L' with h | h
  · exact signedError_level_eq_of_support h U V α β c a hc
  · exact (signedError_level_eq_of_support h U V α β c a hc').symm

theorem g9Scale_global_level_ge_one {N T δ : ℝ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N^(1/10 : ℝ)) (hδ : δ ≤ 1/2) :
    1 ≤ N^(5/9-δ)/T^(5/9 : ℝ) := by
  have hden : T^(5/9 : ℝ) ≤ N^(5/9-δ) := by
    calc
      T^(5/9 : ℝ) ≤ (N^(1/10 : ℝ))^(5/9 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hTN (by norm_num)
      _ = N^(1/18 : ℝ) := by rw [← Real.rpow_mul (by linarith : 0 ≤ N)]; norm_num
      _ ≤ N^(5/9-δ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < T) _)).2
    (by simpa using hden)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: U8TwoLinearInterval

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

theorem interval_eq_Ico (N : ℕ) (e : ℝ) (t : ℕ × ℕ) :
    ∃ L U : ℕ, L ≤ U ∧ interval N e t = Ico L U := by
  classical
  by_cases h : (interval N e t).Nonempty
  · let L := (interval N e t).min' h
    let M := (interval N e t).max' h
    have hL : L ∈ interval N e t := min'_mem _ h
    have hM : M ∈ interval N e t := max'_mem _ h
    have hLM : L ≤ M := le_max' _ _ hL
    refine ⟨L, M+1, by omega, ?_⟩
    ext r
    constructor
    · intro hr
      exact mem_Ico.mpr ⟨min'_le _ _ hr, by have := le_max' _ _ hr; omega⟩
    · intro hr
      obtain ⟨hLr,hrM⟩ := mem_Ico.mp hr
      have hrM' : r ≤ M := by omega
      obtain ⟨hMN,_,hMN',hMe⟩ := mem_filter.mp hM
      have hbr := (mem_filter.mp hL).2.1
      have hmul := Nat.mul_le_mul_left (t.1*t.2) hrM'
      have hmulR : ((t.1*t.2*r : ℕ) : ℝ) ≤ (t.1*t.2*M : ℕ) := by exact_mod_cast hmul
      exact mem_filter.mpr ⟨mem_range.mpr (hrM'.trans_lt (mem_range.mp hMN)),
        hbr.trans hLr, hmul.trans_lt hMN', hmulR.trans hMe⟩
  · exact ⟨0,0,le_rfl, by rw [not_nonempty_iff_eq_empty.mp h]; simp⟩

theorem prefix_modEq_error (b v m : ℕ) (hm : 0 < m) :
    |((b.count (· ≡ v [MOD m]) : ℕ) : ℝ) - (b : ℝ)/m| ≤ 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrem0 : (0 : ℝ) ≤ (b % m : ℕ) := Nat.cast_nonneg _
  have hrem : ((b % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt b hm
  have heq : (b : ℝ) = (b / m : ℕ) * (m : ℝ) + (b % m : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' b m).symm
  have hdiv : (b : ℝ) / m * m = b := div_mul_cancel₀ _ hmR.ne'
  rw [Nat.count_modEq_card b hm v]
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> nlinarith

theorem Ico_filter_card_sub (L U : ℕ) (hLU : L ≤ U) (P : ℕ → Prop) [DecidablePred P] :
    ((Ico L U).filter P).card = U.count P - L.count P := by
  have hs : (range L).filter P ⊆ (range U).filter P :=
    filter_subset_filter _ (range_mono hLU)
  have he : (Ico L U).filter P = (range U).filter P \ (range L).filter P := by
    ext r
    simp only [mem_filter, mem_Ico, mem_sdiff, mem_range]
    by_cases hr : P r <;> simp only [hr, and_true, and_false, not_false_eq_true]
    omega
  rw [he, card_sdiff_of_subset hs, ← Nat.count_eq_card_filter_range,
    ← Nat.count_eq_card_filter_range]

theorem Ico_modEq_error (L U v m : ℕ) (hLU : L ≤ U) (hm : 0 < m) :
    |((((Ico L U).filter (· ≡ v [MOD m])).card : ℕ) : ℝ) -
      ((U-L : ℕ) : ℝ)/m| ≤ 2 := by
  have hcnt := Nat.count_monotone (p := (· ≡ v [MOD m])) hLU
  rw [Ico_filter_card_sub L U hLU, Nat.cast_sub hcnt, Nat.cast_sub hLU, sub_div]
  have heq : (U.count (· ≡ v [MOD m]) : ℝ) - L.count (· ≡ v [MOD m]) -
      ((U : ℝ)/m-(L : ℝ)/m) =
      ((U.count (· ≡ v [MOD m]) : ℝ)-(U : ℝ)/m) -
      ((L.count (· ≡ v [MOD m]) : ℝ)-(L : ℝ)/m) := by ring
  rw [heq]
  have hb := (abs_sub _ _).trans (add_le_add (prefix_modEq_error U v m hm)
    (prefix_modEq_error L v m hm))
  norm_num only [one_add_one_eq_two] at hb
  exact hb

theorem interval_class_error (N m : ℕ) [NeZero m] (e : ℝ) (t : ℕ × ℕ) (v : ZMod m) :
    |(((interval N e t).filter fun r : ℕ => (r : ZMod m) = v).card : ℝ) -
      ((interval N e t).card : ℝ)/m| ≤ 2 := by
  obtain ⟨L,U,hLU,hI⟩ := interval_eq_Ico N e t
  have hpred (r : ℕ) : (r : ZMod m) = v ↔ r ≡ v.val [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp_rw [hI, hpred]
  rw [Nat.card_Ico]
  exact Ico_modEq_error L U v.val m hLU (Nat.pos_of_ne_zero (NeZero.ne m))

def residueRoots (m N a : ℕ) [NeZero m] : Finset (ZMod m) := by
  classical
  exact univ.filter fun x => x*((N : ZMod m)-(a : ZMod m)*x)=0

theorem residueRoots_card (m N a : ℕ) [NeZero m] :
    (residueRoots m N a).card = residueRootCount m N a := by
  classical
  simp only [residueRoots, residueRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem residueRootCount_le (m N a : ℕ) [NeZero m] : residueRootCount m N a ≤ m := by
  rw [← residueRoots_card]
  exact (card_filter_le _ _).trans_eq (by simp [ZMod.card])

theorem twoLinear_dvd_iff_residue {m N r : ℕ} [NeZero m]
    {e : ℝ} {t : ℕ × ℕ} (hr : r ∈ interval N e t) :
    m ∣ twoLinear N t r ↔ (r : ZMod m) ∈ residueRoots m N (t.1*t.2) := by
  have hprod := (mem_filter.mp hr).2.2.1
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [twoLinear, residueRoots, mem_filter, mem_univ, true_and]
  rw [Nat.cast_mul, Nat.cast_sub hprod.le]
  simp only [Nat.cast_mul]

theorem interval_residue_count (N m : ℕ) [NeZero m] (e : ℝ) (t : ℕ × ℕ)
    (S : Finset (ZMod m)) :
    ((interval N e t).filter fun r : ℕ => (r : ZMod m) ∈ S).card =
      ∑ v ∈ S, ((interval N e t).filter fun r : ℕ => (r : ZMod m) = v).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun r : ℕ => (r : ZMod m))
    (s := (interval N e t).filter fun r : ℕ => (r : ZMod m) ∈ S)
    (t := S) (fun r hr => (mem_filter.mp hr).2)]
  apply sum_congr rfl
  intro v hv
  congr 1
  ext r
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,h.2 ▸ hv⟩,h.2⟩

theorem interval_residue_error (N m : ℕ) [NeZero m] (e : ℝ) (t : ℕ × ℕ)
    (S : Finset (ZMod m)) :
    |(((interval N e t).filter fun r : ℕ => (r : ZMod m) ∈ S).card : ℝ) -
      (interval N e t).card * (S.card : ℝ)/m| ≤ 2*(S.card : ℝ) := by
  classical
  rw [interval_residue_count, Nat.cast_sum]
  have he : (∑ v ∈ S, (((interval N e t).filter fun r : ℕ => (r : ZMod m) = v).card : ℝ)) -
      (interval N e t).card * (S.card : ℝ)/m =
      ∑ v ∈ S, ((((interval N e t).filter fun r : ℕ => (r : ZMod m) = v).card : ℝ) -
        ((interval N e t).card : ℝ)/m) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ ∑ v ∈ S, |((((interval N e t).filter fun r : ℕ => (r : ZMod m) = v).card : ℝ) -
        ((interval N e t).card : ℝ)/m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ S, (2 : ℝ) := sum_le_sum fun v _ => interval_class_error N m e t v
    _ = _ := by simp [mul_comm]

theorem divisibilityCount_error (N d f : ℕ) (hd : d ≠ 0) (hf : f ≠ 0)
    (e : ℝ) (t : ℕ × ℕ) :
    |(divisibilityCount N e t d f : ℝ) - (interval N e t).card *
      (residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ)/(Nat.lcm d f)| ≤
      2*(residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ) := by
  classical
  have : NeZero (Nat.lcm d f) := ⟨Nat.lcm_ne_zero hd hf⟩
  have he : ((interval N e t).filter fun r => d ∣ twoLinear N t r ∧ f ∣ twoLinear N t r) =
      (interval N e t).filter fun r : ℕ =>
        (r : ZMod (Nat.lcm d f)) ∈ residueRoots (Nat.lcm d f) N (t.1*t.2) := by
    apply filter_congr
    intro r hr
    rw [← Nat.lcm_dvd_iff, twoLinear_dvd_iff_residue hr]
  unfold divisibilityCount
  rw [he, ← residueRoots_card]
  exact interval_residue_error N (Nat.lcm d f) e t _

end U8Literal.SmallProduct

end

end

section

-- Source: U8TwoLinearRemainder

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

def quadraticRemainder (N : ℕ) (e : ℝ) (t : ℕ × ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ f ∈ D, w d*w f * ((divisibilityCount N e t d f : ℝ) -
    (interval N e t).card * (residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ)/(Nat.lcm d f))

theorem quadratic_eq_main_add_remainder (N : ℕ) (e : ℝ) (t : ℕ × ℕ)
    (D : Finset ℕ) (w : ℕ → ℝ) :
    quadratic N e t D w = (interval N e t).card *
      (∑ d ∈ D, ∑ f ∈ D, w d*w f *
        (residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ)/(Nat.lcm d f)) +
      quadraticRemainder N e t D w := by
  unfold quadratic quadraticRemainder
  simp_rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro f _
  ring

theorem quadraticRemainder_abs_le (N : ℕ) (e : ℝ) (t : ℕ × ℕ)
    (D : Finset ℕ) (w : ℕ → ℝ) (hD : ∀ d ∈ D, d ≠ 0) :
    |quadraticRemainder N e t D w| ≤
      2 * ∑ d ∈ D, ∑ f ∈ D, |w d| *|w f| *
        (residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ) := by
  unfold quadraticRemainder
  calc
    _ ≤ ∑ d ∈ D, |∑ f ∈ D, w d*w f * ((divisibilityCount N e t d f : ℝ) -
        (interval N e t).card * (residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ)/(Nat.lcm d f))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ f ∈ D, |w d| *|w f| *
        (2*(residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ)) := by
      apply sum_le_sum
      intro d hd
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro f hf
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (divisibilityCount_error N d f (hD d hd) (hD f hf) e t)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro f _
      ring

theorem quadraticRemainder_abs_le_height (N : ℕ) (e : ℝ) (t : ℕ × ℕ)
    (D : Finset ℕ) (w : ℕ → ℝ) (hD : ∀ d ∈ D, d ≠ 0) :
    |quadraticRemainder N e t D w| ≤ 2*(∑ d ∈ D, |w d| *(d : ℝ))^2 := by
  apply (quadraticRemainder_abs_le N e t D w hD).trans
  rw [pow_two, sum_mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro d hd
  apply sum_le_sum
  intro f hf
  have : NeZero (Nat.lcm d f) := ⟨Nat.lcm_ne_zero (hD d hd) (hD f hf)⟩
  have hl : Nat.lcm d f ≤ d*f := Nat.le_of_dvd
    (Nat.mul_pos (Nat.pos_of_ne_zero (hD d hd)) (Nat.pos_of_ne_zero (hD f hf)))
    (Nat.lcm_dvd (dvd_mul_right d f) (dvd_mul_left f d))
  have hroot : (residueRootCount (Nat.lcm d f) N (t.1*t.2) : ℝ) ≤ (d : ℝ)*f := by
    exact_mod_cast (residueRootCount_le (Nat.lcm d f) N (t.1*t.2)).trans hl
  calc
    _ ≤ |w d| *|w f| *((d : ℝ)*f) := mul_le_mul_of_nonneg_left hroot
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

theorem quadraticRemainder_abs_le_polynomial (N R : ℕ) (e : ℝ) (t : ℕ × ℕ)
    (D : Finset ℕ) (w : ℕ → ℝ) (hD : ∀ d ∈ D, d ≠ 0)
    (hR : ∀ d ∈ D, d ≤ R) (hw : ∀ d ∈ D, |w d| ≤ d) :
    |quadraticRemainder N e t D w| ≤ 2*((R : ℝ)+1)^2*(R : ℝ)^4 := by
  have hcard : D.card ≤ R+1 := by
    apply (card_le_card (show D ⊆ range (R+1) from fun d hd => mem_range.mpr (by
      have := hR d hd; omega))).trans_eq
    exact card_range _
  have hsum : (∑ d ∈ D, |w d| *(d : ℝ)) ≤ ((R : ℝ)+1)*(R : ℝ)^2 := by
    calc
      _ ≤ ∑ _d ∈ D, (R : ℝ)^2 := by
        apply sum_le_sum
        intro d hd
        have hdR : (d : ℝ) ≤ R := by exact_mod_cast hR d hd
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        nlinarith [hw d hd, abs_nonneg (w d)]
      _ = (D.card : ℝ)*(R : ℝ)^2 := by simp
      _ ≤ ((R : ℝ)+1)*(R : ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast hcard
  have hsum0 : 0 ≤ ∑ d ∈ D, |w d| *(d : ℝ) := sum_nonneg fun d _ =>
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg d)
  have hb := quadraticRemainder_abs_le_height N e t D w hD
  nlinarith [sq_le_sq₀ hsum0 (by positivity : 0 ≤ ((R : ℝ)+1)*(R : ℝ)^2) |>.mpr hsum]

theorem quadratic_eq_nuN_of_small_support {N : ℕ} {e Z : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e) (D : Finset ℕ) (w : ℕ → ℝ)
    (hD : ∀ d ∈ D, d ∣ (sievePrimes Z).prod id)
    (hs : ∀ d ∈ D, ∀ p ∈ d.primeFactors, (p : ℝ) < (N : ℝ)^originalAlpha) :
    quadratic N e t D w = (interval N e t).card *
      (∑ d ∈ D, ∑ f ∈ D, w d*w f * (nuN N (Nat.lcm d f) : ℝ)/(Nat.lcm d f)) +
      quadraticRemainder N e t D w := by
  rw [quadratic_eq_main_add_remainder]
  congr 2
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  rw [lcm_rootCount_small_support ht (hD d hd) (hD f hf) (hs d hd) (hs f hf)]

theorem pairs_subset_box (N : ℕ) (e : ℝ) :
    pairs N e ⊆ (range (N+1)) ×ˢ (range (N+1)) := by
  intro t ht
  obtain ⟨ht,_⟩ := mem_filter.mp ht
  obtain ⟨ht,_⟩ := mem_filter.mp ht
  obtain ⟨ht,_⟩ := mem_filter.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  have ha' := (Wu2008DoubleSieve.mem_primeWindow.mp ha).2.2.2
  have hb' := (Wu2008DoubleSieve.mem_primeWindow.mp hb).2.2.2
  exact mem_product.mpr ⟨mem_range.mpr (by exact_mod_cast ha'),
    mem_range.mpr (by exact_mod_cast hb')⟩

end U8Literal.SmallProduct

end

end

section

-- Source: U8TwoDimensionalConvolution

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct.TwoDimensional

open scoped Classical

def liuFactor (N : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => if p ∣ N then 0 else 1 / ((p : ℝ)-2))

def harmonicFactor : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => 1 / ((p : ℝ)-1))

def dimensionTwoFactor (N : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => roots N p / ((p : ℝ)-roots N p))

def lcmConvolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, if n = Nat.lcm d e then f d*g e else 0

theorem sum_lcmConvolution (f g : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (∑ k ∈ n.divisors, lcmConvolution f g k) =
      (∑ d ∈ n.divisors, f d)*(∑ e ∈ n.divisors, g e) := by
  have extend (k : ℕ) (hk : k ∈ n.divisors) :
      lcmConvolution f g k =
      ∑ d ∈ n.divisors, ∑ e ∈ n.divisors,
        if k = Nat.lcm d e then f d*g e else 0 := by
    unfold lcmConvolution
    rw [← Nat.divisors_filter_dvd_of_dvd hn (Nat.mem_divisors.mp hk).1]
    simp only [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hdk : d ∣ k
    · simp only [ite_eq_left hdk]
      apply sum_congr rfl
      intro e _
      by_cases hek : e ∣ k
      · simp [hek]
      · have hne : k ≠ Nat.lcm d e := fun h => hek (h ▸ Nat.dvd_lcm_right d e)
        simp [hek,hne]
    · have hne (e : ℕ) : k ≠ Nat.lcm d e := fun h => hdk (h ▸ Nat.dvd_lcm_left d e)
      simp [hdk,hne]
  rw [sum_congr rfl extend, sum_comm, sum_mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  exact sum_ite_eq_of_mem' n.divisors (Nat.lcm d e) (fun _ => f d*g e) (Nat.mem_divisors.mpr
    ⟨Nat.lcm_dvd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1,hn⟩)

theorem local_lcm_identity {N p : ℕ} (hN : Even N) (hp : p.Prime) :
    1 + dimensionTwoFactor N p = (1 + liuFactor N p)*(1 + harmonicFactor p) := by
  simp only [dimensionTwoFactor, liuFactor, harmonicFactor,
    ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
  have hp1 : (p : ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hp.one_lt))
  unfold roots
  split_ifs with h
  · ring
  · have hp2 : (p : ℝ)-2 ≠ 0 := by
      have := roots_lt hN hp
      rw [roots, ite_eq_right h] at this
      linarith
    field_simp
    ring

theorem divisor_sum_dimensionTwoFactor {N n : ℕ} (hN : Even N) (hn : Squarefree n) :
    (∑ d ∈ n.divisors, dimensionTwoFactor N d) =
      (∑ d ∈ n.divisors, liuFactor N d)*(∑ e ∈ n.divisors, harmonicFactor e) := by
  rw [← (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).prodPrimeFactors_one_add_of_squarefree hn,
    ← (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).prodPrimeFactors_one_add_of_squarefree hn,
    ← (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).prodPrimeFactors_one_add_of_squarefree hn,
    ← prod_mul_distrib]
  exact prod_congr rfl (fun p hp => local_lcm_identity hN (Nat.prime_of_mem_primeFactors hp))

theorem dimensionTwoFactor_eq_lcmConvolution {N n : ℕ} (hN : Even N) (hn : Squarefree n) :
    dimensionTwoFactor N n = lcmConvolution (liuFactor N) harmonicFactor n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hs := (divisor_sum_dimensionTwoFactor hN hn).trans
      (sum_lcmConvolution (liuFactor N) harmonicFactor hn.ne_zero).symm
    have hnmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne_zero⟩
    rw [← add_sum_erase _ _ hnmem, ← add_sum_erase _ _ hnmem] at hs
    have heq :
        (∑ d ∈ n.divisors.erase n, dimensionTwoFactor N d) =
        ∑ d ∈ n.divisors.erase n, lcmConvolution (liuFactor N) harmonicFactor d := by
      apply sum_congr rfl
      intro d hd
      have hdm := mem_erase.mp hd
      have hdn := (Nat.mem_divisors.mp hdm.2).1
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) hdn) hdm.1)
        (hn.squarefree_of_dvd hdn)
    linarith

end U8Literal.SmallProduct.TwoDimensional

end

end

section

-- Source: U8TwoLogRectangle

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct.TwoDimensional

open scoped Classical

def squarefreePrefix (T : ℕ) : Finset ℕ := (Icc 1 T).filter Squarefree

theorem mem_squarefreePrefix {d T : ℕ} :
    d ∈ squarefreePrefix T ↔ 1 ≤ d ∧ d ≤ T ∧ Squarefree d := by
  simp [squarefreePrefix, and_assoc]

theorem liuFactor_nonneg {N : ℕ} (hN : Even N) (d : ℕ) : 0 ≤ liuFactor N d := by
  by_cases hd : d = 0
  · simp [hd]
  rw [liuFactor, ArithmeticFunction.prodPrimeFactors_apply hd]
  apply prod_nonneg
  intro p hp
  split_ifs with h
  · exact le_rfl
  · have ht := roots_lt hN (Nat.prime_of_mem_primeFactors hp)
    rw [roots, ite_eq_right h] at ht
    exact le_of_lt (one_div_pos.mpr (sub_pos.mpr ht))

theorem harmonicFactor_nonneg (d : ℕ) : 0 ≤ harmonicFactor d := by
  by_cases hd : d = 0
  · simp [hd]
  rw [harmonicFactor, ArithmeticFunction.prodPrimeFactors_apply hd]
  apply prod_nonneg
  intro p hp
  have ht : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact le_of_lt (one_div_pos.mpr (sub_pos.mpr ht))

theorem squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero he.ne_zero)
  intro p
  rw [Nat.factorization_lcm hd.ne_zero he.ne_zero]
  exact max_le (hd.natFactorization_le_one p) (he.natFactorization_le_one p)

theorem lcm_mem_prefix {d e T U : ℕ} (hd : d ∈ squarefreePrefix T)
    (he : e ∈ squarefreePrefix T) (hTU : T*T ≤ U) :
    Nat.lcm d e ∈ squarefreePrefix U := by
  obtain ⟨hd1, hdT, hds⟩ := mem_squarefreePrefix.mp hd
  obtain ⟨he1, heT, hes⟩ := mem_squarefreePrefix.mp he
  exact mem_squarefreePrefix.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero hds.ne_zero hes.ne_zero),
    (Nat.lcm_le_mul hd1 he1).trans ((Nat.mul_le_mul hdT heT).trans hTU),
    squarefree_lcm hds hes⟩

theorem prefix_product_le {N T U : ℕ} (hN : Even N) (hTU : T*T ≤ U) :
    (∑ d ∈ squarefreePrefix T, liuFactor N d) *
      (∑ e ∈ squarefreePrefix T, harmonicFactor e) ≤
    ∑ n ∈ squarefreePrefix U, dimensionTwoFactor N n := by
  let S := (squarefreePrefix T) ×ˢ (squarefreePrefix T)
  have hmap : ∀ a ∈ S, Nat.lcm a.1 a.2 ∈ squarefreePrefix U := by
    intro a ha
    exact lcm_mem_prefix (mem_product.mp ha).1 (mem_product.mp ha).2 hTU
  rw [sum_mul_sum, ← sum_product _ _ (fun a : ℕ × ℕ => liuFactor N a.1 * harmonicFactor a.2)]
  rw [← sum_fiberwise_of_maps_to hmap (fun a => liuFactor N a.1 * harmonicFactor a.2)]
  apply sum_le_sum
  intro n hn
  rw [dimensionTwoFactor_eq_lcmConvolution hN (mem_squarefreePrefix.mp hn).2.2]
  unfold lcmConvolution
  rw [← sum_product _ _ (fun a : ℕ × ℕ =>
    if n = Nat.lcm a.1 a.2 then liuFactor N a.1 * harmonicFactor a.2 else 0)]
  calc
    _ = ∑ a ∈ S.filter (fun a => Nat.lcm a.1 a.2 = n),
        if n = Nat.lcm a.1 a.2 then liuFactor N a.1 * harmonicFactor a.2 else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [ite_eq_left (mem_filter.mp ha).2.symm]
    _ ≤ ∑ a ∈ n.divisors ×ˢ n.divisors,
        if n = Nat.lcm a.1 a.2 then liuFactor N a.1 * harmonicFactor a.2 else 0 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        have heq := (mem_filter.mp ha).2
        exact mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨heq ▸ Nat.dvd_lcm_left _ _,
              (mem_squarefreePrefix.mp hn).2.2.ne_zero⟩,
           Nat.mem_divisors.mpr ⟨heq ▸ Nat.dvd_lcm_right _ _,
              (mem_squarefreePrefix.mp hn).2.2.ne_zero⟩⟩
      · intro a _ _
        split_ifs
        · exact mul_nonneg (liuFactor_nonneg hN _) (harmonicFactor_nonneg _)
        · exact le_rfl

theorem denominator_eq_prefix (N : ℕ) {Z R : ℝ} (hRZ : R < Z) :
    denominator N Z R = ∑ n ∈ squarefreePrefix ⌊R⌋₊, dimensionTwoFactor N n := by
  rw [denominator, carrier_eq_squarefree hRZ]
  apply sum_congr rfl
  intro n hn
  exact (ArithmeticFunction.prodPrimeFactors_apply (f := fun p => roots N p / ((p : ℝ)-roots N p))
    (mem_squarefreePrefix.mp hn).2.2.ne_zero).symm

theorem denominator_ge_prefix_product {N T : ℕ} (hN : Even N) {Z R : ℝ}
    (hRZ : R < Z) (hTR : (T : ℝ)^2 ≤ R) :
    (∑ d ∈ squarefreePrefix T, liuFactor N d) *
      (∑ e ∈ squarefreePrefix T, harmonicFactor e) ≤ denominator N Z R := by
  rw [denominator_eq_prefix N hRZ]
  apply prefix_product_le hN
  apply Nat.le_floor
  simpa only [Nat.cast_mul, pow_two] using hTR

end U8Literal.SmallProduct.TwoDimensional

end

end

section

-- Source: U8OptimalCRTJoint

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

open TwoDimensional

theorem nuN_cast_eq_rootCount (N m : ℕ) : (nuN N m : ℝ) = rootCount N m := by
  classical
  unfold nuN rootCount roots
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro p _
  split_ifs <;> norm_num

theorem carrier_dvd {Z R : ℝ} {d : ℕ} (hd : d ∈ carrier Z R) :
    d ∣ (sievePrimes Z).prod id := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1

theorem carrier_bound {Z R : ℝ} {d : ℕ} (hd : d ∈ carrier Z R) : (d : ℝ) ≤ R :=
  (mem_filter.mp hd).2

theorem carrier_one {Z R : ℝ} (hR : 1 ≤ R) : 1 ∈ carrier Z R :=
  mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,sievePrimes_prod_ne_zero Z⟩,
    by simpa using hR⟩

theorem carrier_small_support {N : ℕ} {Z R : ℝ} (hR : R < (N : ℝ)^originalAlpha)
    {d : ℕ} (hd : d ∈ carrier Z R) {p : ℕ} (hp : p ∈ d.primeFactors) :
    (p : ℝ) < (N : ℝ)^originalAlpha := by
  have hd0 := ne_zero_of_dvd_ne_zero (sievePrimes_prod_ne_zero Z) (carrier_dvd hd)
  have hp_le : (p : ℝ) ≤ d := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_primeFactors hp)
  exact hp_le.trans_lt ((carrier_bound hd).trans_lt hR)

theorem quadratic_optimal_exact {N : ℕ} (hN : Even N) {e Z R : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e) (hR1 : 1 ≤ R) (hRa : R < (N : ℝ)^originalAlpha) :
    quadratic N e t (carrier Z R) (optimalWeight N hN Z R) =
      ((interval N e t).card : ℝ) / denominator N Z R +
      quadraticRemainder N e t (carrier Z R) (optimalWeight N hN Z R) := by
  rw [quadratic_eq_nuN_of_small_support ht _ _ (fun _ hd => carrier_dvd hd)
    (fun _ hd _ hp => carrier_small_support hRa hd hp)]
  simp_rw [nuN_cast_eq_rootCount]
  change (interval N e t).card * mainMatrix N Z R (optimalWeight N hN Z R) + _ = _
  rw [mainMatrix_optimal N hN Z hR1]
  ring

theorem optimal_remainder_bound (N : ℕ) (hN : Even N) (e Z R : ℝ) (t : ℕ × ℕ)
    (hR1 : 1 ≤ R) :
    |quadraticRemainder N e t (carrier Z R) (optimalWeight N hN Z R)| ≤
      2*(R+1)^2*R^4 := by
  have h0 : 0 ≤ R := zero_le_one.trans hR1
  have hf0 : (0 : ℝ) ≤ ⌊R⌋₊ := Nat.cast_nonneg _
  have hf : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le h0
  apply (quadraticRemainder_abs_le_polynomial N ⌊R⌋₊ e t _ _
    (fun _ hd => ne_zero_of_dvd_ne_zero (sievePrimes_prod_ne_zero Z) (carrier_dvd hd))
    (fun _ hd => Nat.le_floor (carrier_bound hd))
    (fun d _ => optimalWeight_abs_le N hN Z hR1 d)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by norm_num)) (pow_le_pow_left₀ hf0 hf 4) (by positivity) (by positivity)

theorem smallPrefix_optimal_card_bound (N : ℕ) (hNe : Even N) (e R : ℝ)
    (hN : 4 ≤ N) (he : e ≤ 1/2) (hR1 : 1 ≤ R)
    (hRa : R < (N : ℝ)^originalAlpha) :
    ((smallPrefix N e).card : ℝ) ≤
      (∑ t ∈ pairs N e, ((interval N e t).card : ℝ)) /
        denominator N ((N : ℝ)^(1/3 : ℝ)) R +
      (pairs N e).card * (2*(R+1)^2*R^4) := by
  let Z := (N : ℝ)^(1/3 : ℝ)
  have hb := smallPrefix_card_le_cubeRootQuadratic N e hN he (carrier Z R)
    (optimalWeight N hNe Z R) (carrier_one hR1) (fun _ hd => carrier_dvd hd)
    (optimalWeight_one N hNe Z hR1)
  calc
    _ ≤ ∑ t ∈ pairs N e, quadratic N e t (carrier Z R) (optimalWeight N hNe Z R) := hb
    _ = (∑ t ∈ pairs N e, ((interval N e t).card : ℝ)) / denominator N Z R +
        ∑ t ∈ pairs N e, quadraticRemainder N e t (carrier Z R) (optimalWeight N hNe Z R) := by
      rw [sum_div, ← sum_add_distrib]
      exact sum_congr rfl (fun _ ht => quadratic_optimal_exact hNe ht hR1 hRa)
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ t ∈ pairs N e, |quadraticRemainder N e t (carrier Z R) (optimalWeight N hNe Z R)| :=
          sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ _t ∈ pairs N e, 2*(R+1)^2*R^4 :=
          sum_le_sum fun t _ => optimal_remainder_bound N hNe e Z R t hR1
        _ = _ := by simp

end U8Literal.SmallProduct

end

end

section

-- Source: U8PairGeometry

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

theorem pair_second_le_sqrt {N : ℕ} {e : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e) (he : e ≤ 1) : (t.2 : ℝ) ≤ Real.sqrt N := by
  have hd := pairs_data ht
  have h1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast hd.1.one_lt.le
  have hsq : (t.2 : ℝ)^2 ≤ (N : ℝ) := by
    have hcut := hd.2.2.2.2.2.2.2
    push_cast at hcut
    have heN := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N)
    nlinarith [sq_nonneg (t.2 : ℝ)]
  exact (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr hsq

theorem pairs_card_le_sharp_box (N : ℕ) {e : ℝ} (he : e ≤ 1) :
    ((pairs N e).card : ℝ) ≤ ((N : ℝ)^(1/10 : ℝ)+1)*(Real.sqrt N+1) := by
  have hs : pairs N e ⊆ range (⌊(N : ℝ)^(1/10 : ℝ)⌋₊+1) ×ˢ
      range (⌊Real.sqrt N⌋₊+1) := by
    intro t ht
    have h1 := Nat.le_floor (pairs_data ht).2.2.2.2.1.le
    have h2 := Nat.le_floor (pair_second_le_sqrt ht he)
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hc := card_le_card hs
  rw [card_product, card_range, card_range] at hc
  have hcr : ((pairs N e).card : ℝ) ≤
      ((⌊(N : ℝ)^(1/10 : ℝ)⌋₊ : ℝ)+1)*((⌊Real.sqrt N⌋₊ : ℝ)+1) := by exact_mod_cast hc
  apply hcr.trans
  exact mul_le_mul (add_le_add (Nat.floor_le (by positivity)) le_rfl)
    (add_le_add (Nat.floor_le (Real.sqrt_nonneg _)) le_rfl) (by positivity) (by positivity)

theorem pairs_card_le_three_fifths {N : ℕ} {e : ℝ} (hN : 1 ≤ N) (he : e ≤ 1) :
    ((pairs N e).card : ℝ) ≤ 4*(N : ℝ)^(3/5 : ℝ) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 1 ≤ (N : ℝ)^(1/10 : ℝ) := Real.one_le_rpow hN' (by norm_num)
  have hb : 1 ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hN' (by norm_num)
  have heq : (N : ℝ)^(1/10 : ℝ)*Real.sqrt N = (N : ℝ)^(3/5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    norm_num
  calc
    _ ≤ ((N : ℝ)^(1/10 : ℝ)+1)*(Real.sqrt N+1) := pairs_card_le_sharp_box N he
    _ ≤ (2*(N : ℝ)^(1/10 : ℝ))*(2*Real.sqrt N) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by nlinarith [heq]

theorem interval_card_le_cutoff {N : ℕ} {e : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e) (he : 0 ≤ e) :
    ((interval N e t).card : ℝ) ≤ e*(N : ℝ)/((t.1 : ℝ)*t.2) := by
  classical
  have hd := pairs_data ht
  have hp : (0 : ℝ) < (t.1 : ℝ)*t.2 := by
    exact mul_pos (by exact_mod_cast hd.1.pos) (by exact_mod_cast hd.2.1.pos)
  let X := e*(N : ℝ)/((t.1 : ℝ)*t.2)
  have hs : interval N e t ⊆ Icc 1 ⌊X⌋₊ := by
    intro r hr
    obtain ⟨_,hbr,_,hcut⟩ := mem_filter.mp hr
    have hrX : (r : ℝ) ≤ X := by
      apply (le_div_iff₀ hp).mpr
      push_cast at hcut
      nlinarith
    exact mem_Icc.mpr ⟨hd.2.1.one_lt.le.trans hbr, Nat.le_floor hrX⟩
  have hc : (interval N e t).card ≤ ⌊X⌋₊ := by
    have := card_le_card hs
    simpa using this
  exact (show ((interval N e t).card : ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hc).trans
    (Nat.floor_le (div_nonneg (mul_nonneg he (Nat.cast_nonneg N)) hp.le))

end U8Literal.SmallProduct

end

end

section

-- Source: U8SquarefreeHarmonicLower

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct.TwoDimensional

open scoped Classical

theorem reciprocal_le_harmonicFactor {s : ℕ} (hs : Squarefree s) :
    (s : ℝ)⁻¹ ≤ harmonicFactor s := by
  rw [harmonicFactor, ArithmeticFunction.prodPrimeFactors_apply hs.ne_zero]
  have heq : (s : ℝ)⁻¹ = ∏ p ∈ s.primeFactors, (p : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  rw [heq]
  apply Finset.prod_le_prod₀
  · intro p _
    positivity
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    simpa only [one_div] using
      (one_div_le_one_div_of_le (sub_pos.mpr hp1) (show (p : ℝ)-1 ≤ p by linarith))

theorem reciprocal_square_sum_le_two (T : ℕ) :
    (∑ k ∈ Icc 1 T, ((k : ℝ)^2)⁻¹) ≤ 2 := by
  have heq : Icc 1 T = Ioo 0 (T+1) := by ext k; simp; omega
  rw [heq]
  simpa using (sum_Ioo_inv_sq_le 0 (T+1) : (∑ k ∈ Ioo 0 (T+1), ((k : ℝ)^2)⁻¹) ≤ _)

theorem harmonic_le_twice_squarefree_reciprocal (T : ℕ) :
    (harmonic T : ℝ) ≤ 2 * ∑ s ∈ squarefreePrefix T, (s : ℝ)⁻¹ := by
  let S := squarefreePrefix T ×ˢ Icc 1 T
  let f : ℕ × ℕ → ℕ := fun a => a.2^2*a.1
  have hsub : Icc 1 T ⊆ S.image f := by
    intro n hn
    have hn' := mem_Icc.mp hn
    obtain ⟨s,k,hs,hk,heq,hsf⟩ := Nat.sq_mul_squarefree_of_pos hn'.1
    have hsle : s ≤ n := Nat.le_of_dvd hn'.1 ⟨k^2, by simpa [mul_comm] using heq.symm⟩
    have hkle : k ≤ n := Nat.le_of_dvd hn'.1 ⟨k*s, by simpa [pow_two, mul_assoc] using heq.symm⟩
    exact mem_image.mpr ⟨(s,k), mem_product.mpr
      ⟨mem_squarefreePrefix.mpr ⟨hs,hsle.trans hn'.2,hsf⟩,
        mem_Icc.mpr ⟨hk,hkle.trans hn'.2⟩⟩, heq⟩
  have hrec := reciprocal_square_sum_le_two T
  have hsum : 0 ≤ ∑ s ∈ squarefreePrefix T, (s : ℝ)⁻¹ :=
    sum_nonneg fun s _ => inv_nonneg.mpr (Nat.cast_nonneg s)
  calc
    (harmonic T : ℝ) = ∑ n ∈ Icc 1 T, (n : ℝ)⁻¹ := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ ∑ n ∈ S.image f, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ ≤ ∑ a ∈ S, ((f a : ℕ) : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun n _ => by positivity)
    _ = (∑ s ∈ squarefreePrefix T, (s : ℝ)⁻¹) *
        (∑ k ∈ Icc 1 T, ((k : ℝ)^2)⁻¹) := by
      simp only [S, f, sum_product, Nat.cast_mul, Nat.cast_pow, mul_inv_rev,
        ← sum_mul, ← mul_sum]
    _ ≤ (∑ s ∈ squarefreePrefix T, (s : ℝ)⁻¹)*2 := mul_le_mul_of_nonneg_left hrec hsum
    _ = _ := mul_comm _ _

theorem log_le_twice_harmonicFactor_sum (T : ℕ) :
    Real.log T ≤ 2 * ∑ s ∈ squarefreePrefix T, harmonicFactor s := by
  have hl : Real.log (T : ℝ) ≤ (harmonic T : ℝ) := by
    simpa using log_le_harmonic_floor (T : ℝ) (Nat.cast_nonneg T)
  apply hl.trans ((harmonic_le_twice_squarefree_reciprocal T).trans _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun s hs => reciprocal_le_harmonicFactor (mem_squarefreePrefix.mp hs).2.2

end U8Literal.SmallProduct.TwoDimensional

end

end
