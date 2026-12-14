import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Hyper.Pairing
import Conjectures.Goldbach.BwSphereMeanSquare.Hyper.Recurrence

namespace SpHG
open Finset SpBW

private lemma higher_base {H : ℕ} {t : ℝ} (hH : 32 ≤ H) (ht : t ≤ (H:ℝ)/2+4)
    (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) (S : Finset ℕ) (k : ℕ)
    (hk : 2*k ≤ S.card) (hn : H ≤ S.card+4) (hs : ‖∑ i ∈ S, z i‖ ≤ t) :
    ‖sym z S k‖ ≤ (Nat.choose S.card k : ℝ) * fade k := by
  have nh : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hh : (32:ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (H:ℝ) ≤ (S.card:ℝ)+4 := by exact_mod_cast hn
  have hs' : ‖∑ i ∈ S, z i‖ / (S.card:ℝ) ≤ 3/4 :=
    (div_le_iff₀ nh).mpr (by linarith only [hh,hn',hs,ht])
  have hkr : (k:ℝ) ≤ (S.card:ℝ)-k := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show k+k ≤ S.card by omega)
  have hmin : (min k (S.card-k) : ℝ) = (k:ℝ) := by
    simp [min_eq_left (show k ≤ S.card-k by omega), Nat.cast_sub (show k ≤ S.card by omega),
      min_eq_left hkr]
  refine (decay S z hz k (by omega) (by omega)).trans ?_
  rw [hmin, fade]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α:=ℝ) k)]

private lemma higher_recur (S : Finset ℕ) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) (k : ℕ) :
    ((k:ℝ)+2) * ‖sym z S (k+2)‖ ≤
    ‖∑ i ∈ S, z i‖ * ‖sym z S (k+1)‖ + ∑ i ∈ S, ‖sym z (S.erase i) k‖ := by
  have he := congrArg (fun a : ℂ => ‖a‖) (recur S z (k+1) (by omega))
  rw [norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Nat.add_sub_cancel] at he
  rw [show ((k:ℝ)+2) = ((k+2:ℕ):ℝ) by push_cast; ring, he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i _ => by simp [norm_mul, norm_pow, hz]

private lemma higher_drop {t : ℝ} {m i : ℕ} {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    {S : Finset ℕ} (hi : i ∈ S) (hs : ‖∑ i ∈ S, z i‖ + ((m+1:ℕ):ℝ) ≤ t) :
    ‖∑ j ∈ S.erase i, z j‖ + ((m-1:ℕ):ℝ) ≤ t := by
  have he : (∑ j ∈ S.erase i, z j) = (∑ j ∈ S, z j) - z i :=
    eq_sub_of_add_eq (sum_erase_add _ _ hi)
  have hm : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.sub_le m 1)
  rw [he]
  push_cast at hs
  have hn := norm_sub_le (∑ j ∈ S, z j) (z i)
  rw [hz] at hn
  linarith only [hm,hn,hs]

theorem higher (H K : ℕ) (t : ℝ) (hH : 32 ≤ H) (ht : 1 ≤ t)
    (ht' : t ≤ (H:ℝ)/2+4) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (m : ℕ) (S : Finset ℕ) (k : ℕ) (hm : m ≤ 4) (hmk : m ≤ k)
    (hk : 2*k ≤ S.card) (hK : k ≤ K) (hn : H ≤ S.card+4-m) (hn' : S.card ≤ H)
    (hs : ‖∑ i ∈ S, z i‖ + m ≤ t) :
    ‖sym z S k‖ ≤ (Nat.choose S.card k : ℝ) * gain H K t ^ m * Real.exp (-(1/16384:ℝ)*(k:ℝ)) := by
  change ‖sym z S k‖ ≤ (Nat.choose S.card k : ℝ) * gain H K t ^ m * fade k
  induction m using Nat.strong_induction_on generalizing S k with
  | ind m ih =>
    cases m with
    | zero =>
      rw [pow_zero,mul_one]
      exact higher_base hH ht' z hz S k hk (by omega) (by simpa using hs)
    | succ m =>
      have htS : ‖∑ i ∈ S, z i‖ ≤ t :=
        (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs
      match k with
      | 0 => omega
      | 1 =>
        have hm0 : m = 0 := by omega
        subst m
        have he : sym z S 1 = ∑ i ∈ S, z i := by
          simp [sym, powersetCard_one, sum_map]
        rw [he,Nat.choose_one_right]
        exact htS.trans (gain_one hH ht (by omega))
      | k+2 =>
        have hprev := ih m (by omega) S (k+1) (by omega) (by omega)
          (by omega) (by omega) (by omega) hn' (by push_cast at hs; linarith only [hs])
        have hrem (i : ℕ) (hi : i ∈ S) :
            ‖sym z (S.erase i) k‖ ≤
              (Nat.choose (S.card-1) k : ℝ) * gain H K t ^ (m-1) * fade k := by
          have hi' := card_erase_of_mem hi
          rw [← hi']
          exact ih (m-1) (by omega) (S.erase i) k (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (higher_drop hz hi hs)
        apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+2)
        refine (higher_recur S z hz k).trans (le_trans ?_
          (gain_step hH ht (by omega : H ≤ S.card+4) hk hK m))
        apply add_le_add
        · exact mul_le_mul htS hprev (norm_nonneg _) (by linarith only [ht])
        · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hrem

end SpHG

namespace SpHG
open Real

theorem growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n k : ℕ) (Z : ℝ), 32 ≤ n → 0 ≤ Z →
    (24*((k:ℝ)+1)*((Z+4)/n + 1/Real.sqrt n))^4 * Real.exp (-(1/16384:ℝ)*(k:ℝ)) ≤
    C * ((Z/n)^4 + ((n:ℝ)^2)⁻¹) * Real.exp (-(1/32768:ℝ)*(k:ℝ)*(1 - Z/n)) := by
  let K : ℝ := 24 * 131072 * 6
  refine ⟨K^4, by norm_num [K], ?_⟩
  intro n k Z hn hZ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  let R := max (Z/n) (1/Real.sqrt n)
  have hR : 0 ≤ R := le_max_of_le_left (by positivity)
  have hsmall : (Z+4)/n + 1/Real.sqrt n ≤ 6*R := by
    have hz : Z/n ≤ R := le_max_left _ _
    have ht : 1/Real.sqrt n ≤ R := le_max_right _ _
    have hu : 1/(n : ℝ) ≤ R :=
      (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_self_iff.mpr (.inr hn'))).trans ht
    rw [add_div,show 4/(n:ℝ) = 4*(1/n) by ring]
    linarith
  have hfour : R^4 ≤ (Z/n)^4 + ((n : ℝ)^2)⁻¹ := by
    have he : (1/Real.sqrt n)^4 = ((n : ℝ)^2)⁻¹ := by
      rw [one_div, inv_pow, show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hn0.le]
    rw [← he]
    unfold R
    rcases le_total (Z/n) (1/Real.sqrt n) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have hk : (k:ℝ)+1 ≤ 131072 * Real.exp ((k:ℝ)/131072) := by
    linarith [Real.add_one_le_exp ((k:ℝ)/131072)]
  have hbig : 24*((k:ℝ)+1)*((Z+4)/n + 1/Real.sqrt n) ≤ K*R*Real.exp ((k:ℝ)/131072) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 24))
      hsmall (by positivity) (by positivity)).trans_eq ?_
    unfold K
    ring
  have hdecay : -(1/32768:ℝ)*(k:ℝ) ≤ -(1/32768:ℝ)*(k:ℝ)*(1-Z/n) := by
    linarith [show 0 ≤ (k:ℝ)*(Z/n) by positivity]
  calc
    _ ≤ (K*R*Real.exp ((k:ℝ)/131072))^4 * Real.exp (-(1/16384:ℝ)*(k:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbig 4) (by positivity)
    _ = K^4 * R^4 * Real.exp (-(1/32768:ℝ)*(k:ℝ)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_pow]
      congr 2
      push_cast
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hfour (by positivity))
      (Real.exp_le_exp.mpr hdecay) (by positivity) (by positivity)

end SpHG

namespace SpHG
open Finset SpBW

private lemma strong_trivial {N Z C : ℝ} (hN : 0 < N) (hc : 1024 ≤ C)
    (h : N ≤ 32 ∨ N/2 ≤ Z) : 1 ≤ C * ((Z/N)^4 + (N^2)⁻¹) := by
  rcases h with hn | hw
  · have hsq : 1 ≤ (1024 : ℝ)*(N^2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < N^2)]
      nlinarith
    exact hsq.trans (mul_le_mul hc (le_add_of_nonneg_left (by positivity))
      (by positivity) (by linarith))
  · have hz : (1/2:ℝ) ≤ Z/N := (le_div_iff₀ hN).mpr (by linarith)
    have h4 := pow_le_pow_left₀ (by norm_num) hz 4
    exact le_trans (by norm_num : (1:ℝ) ≤ 1024*(1/2)^4)
      (mul_le_mul hc (h4.trans (le_add_of_nonneg_right (by positivity)))
        (by positivity) (by linarith))

theorem strong : ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Finset ℕ) (z : ℕ → ℂ),
    (∀ i, ‖z i‖ = 1) → ∀ k : ℕ, k ≤ S.card → 4 ≤ min k (S.card-k) →
    ‖sym z S k‖ ≤ (Nat.choose S.card k : ℝ) *
      (C * ((‖∑ i ∈ S, z i‖ / (S.card:ℝ)) ^ 4 + ((S.card:ℝ)^2)⁻¹) *
        Real.exp (-(1/32768:ℝ) * (min k (S.card-k) : ℝ) *
          (1 - ‖∑ i ∈ S, z i‖ / (S.card:ℝ)))) := by
  obtain ⟨C,hc,hgrowth⟩ := growth
  refine ⟨max C 1024, hc.trans (le_max_left _ _), ?_⟩
  intro S z hz k hk hr
  let Z := ‖∑ i ∈ S, z i‖
  let K := min k (S.card-k)
  have hk4 : 4 ≤ K := hr
  have hk2 : 2*K ≤ S.card := by unfold K; omega
  have hmin : (min k (S.card-k) : ℝ) = (K : ℝ) := by simp [K, Nat.cast_sub hk]
  rw [hmin]
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hZ : 0 ≤ Z := norm_nonneg _
  by_cases hcse : 32 ≤ S.card ∧ Z ≤ (S.card:ℝ)/2
  · have hflip : ‖sym z S k‖ = ‖sym z S K‖ := by
      dsimp [K]
      rcases le_total k (S.card-k) with h|h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; exact SpHG.flip S z hz k hk
    have hbin : Nat.choose S.card K = Nat.choose S.card k := by
      dsimp [K]
      rcases le_total k (S.card-k) with h|h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; exact Nat.choose_symm hk
    have h := higher S.card K (Z+4) hcse.1 (by linarith) (by linarith [hcse.2])
      z hz 4 S K (by decide) hk4 hk2 le_rfl (by omega) le_rfl (by simp [Z])
    rw [← hflip, hbin, mul_assoc] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (hgrowth S.card K Z hcse.1 hZ).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le
  · have hsmall : (S.card:ℝ) ≤ 32 ∨ (S.card:ℝ)/2 ≤ Z := by
      by_cases hN : 32 ≤ S.card
      · right
        exact (lt_of_not_ge (fun h => hcse ⟨hN,h⟩)).le
      · left
        exact_mod_cast (show S.card ≤ 32 by omega)
    have hbase := strong_trivial hn (le_max_right C 1024) hsmall
    have hZS : Z ≤ S.card := by simpa [Z,hz] using norm_sum_le S z
    have hw : Z/S.card ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using hZS)
    have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (sub_nonneg.mpr hw)
    have h := decay S z hz k hk (by omega)
    rw [hmin] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hbase)
    apply Real.exp_le_exp.mpr
    dsimp only [Z] at hp
    linarith only [hp]

end SpHG
