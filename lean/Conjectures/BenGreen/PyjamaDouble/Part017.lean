import Conjectures.BenGreen.PyjamaDouble.Part016

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)












namespace OMA.Port25


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pc (p K : ℕ) : ℕ := Nat.clog p K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pL (p K : ℕ) : ℕ := 6 * pc p K + 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pℓ (p K : ℕ) : ℕ := 4 * pL p K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pS (p K : ℕ) : ℕ := (p - 1) * p ^ (pℓ p K - 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pA (p K : ℕ) : ℕ := 2 * pS p K + 2 * pc p K + 3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pn (p K : ℕ) : ℕ := 8 * (pA p K + pℓ p K)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pα (p K : ℕ) : ℕ := pn p K - pA p K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def pH (K : ℕ) : ℕ := 2 * K ^ 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pL_pos (p K : ℕ) : 0 < pL p K := by unfold pL; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pℓ_ge (p K : ℕ) : 16 ≤ pℓ p K := by unfold pℓ pL; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pn_eq (p K : ℕ) : pn p K = 8 * (pA p K + pℓ p K) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pα_eq (p K : ℕ) : pα p K = pn p K - pA p K := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pA_le_pn (p K : ℕ) : pA p K ≤ pn p K := by unfold pn; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pS_le (p K : ℕ) : pS p K ≤ p ^ pℓ p K := by
  unfold pS
  have hℓ := pℓ_ge p K
  have : p ^ pℓ p K = p * p ^ (pℓ p K - 1) := by
    rw [← pow_succ']; congr 1
  rw [this]
  exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_pc_le (p K : ℕ) (hp : 2 ≤ p) (hK : 2 ≤ K) : p ^ pc p K ≤ p * K := by
  unfold pc
  rcases Nat.eq_zero_or_pos (Nat.clog p K) with h0 | h0
  · rw [h0, pow_zero]; nlinarith
  · have h1 := Nat.pow_pred_clog_lt_self p (by omega : 1 < K)
    have : p ^ Nat.clog p K = p * p ^ (Nat.clog p K).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h0).symm
    rw [this]
    exact Nat.mul_le_mul_left _ h1.le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma le_pow_pc (p K : ℕ) (hp : 2 ≤ p) : K ≤ p ^ pc p K := Nat.le_pow_clog (by omega) K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_pL_eq (p K : ℕ) : p ^ pL p K = p ^ 4 * (p ^ pc p K) ^ 6 := by
  unfold pL; rw [← pow_mul, ← pow_add]; ring_nf

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_pℓ_eq (p K : ℕ) : p ^ pℓ p K = (p ^ pL p K) ^ 4 := by
  unfold pℓ; rw [← pow_mul]; ring_nf


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_pL_ge (p K : ℕ) (hp : 5 ≤ p) : 625 * K ^ 6 ≤ p ^ pL p K := by
  rw [pow_pL_eq]
  have h1 : 625 ≤ p ^ 4 := by
    calc 625 = 5 ^ 4 := by norm_num
      _ ≤ p ^ 4 := Nat.pow_le_pow_left hp 4
  have h2 : K ^ 6 ≤ (p ^ pc p K) ^ 6 := Nat.pow_le_pow_left (le_pow_pc p K (by omega)) 6
  exact Nat.mul_le_mul h1 h2


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pH_cube_lt (p K : ℕ) (hp : 5 ≤ p) (hK : 1 ≤ K) : 25 * pH K ^ 3 < 4 * p ^ pL p K := by
  have h := pow_pL_ge p K hp
  unfold pH
  have hK6 : 1 ≤ K ^ 6 := Nat.one_le_pow _ _ hK
  have : 25 * (2 * K ^ 2) ^ 3 = 200 * K ^ 6 := by ring
  rw [this]
  omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_pℓ_le (p K : ℕ) (hp : 2 ≤ p) (hK : 2 ≤ K) : p ^ pℓ p K ≤ p ^ 40 * K ^ 24 := by
  rw [pow_pℓ_eq, pow_pL_eq]
  have h := pow_pc_le p K hp hK
  calc (p ^ 4 * (p ^ pc p K) ^ 6) ^ 4 ≤ (p ^ 4 * (p * K) ^ 6) ^ 4 := by
        apply Nat.pow_le_pow_left
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 6)
    _ = p ^ 40 * K ^ 24 := by ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pn_add_four_le (p K : ℕ) (hp : 5 ≤ p) (hK : 2 ≤ K) :
    pn p K + 4 ≤ 25 * (p ^ 40 * K ^ 24) := by
  have hS := pS_le p K
  have hℓ := pℓ_ge p K
  have hℓp : 3 * pℓ p K + 3 ≤ p ^ pℓ p K := by
    have h2 : pℓ p K + 1 ≤ 2 ^ pℓ p K := Nat.lt_two_pow_self
    have h4 : 2 ^ pℓ p K * 2 ^ pℓ p K ≤ p ^ pℓ p K := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    nlinarith
  have hc : pc p K ≤ pℓ p K := by unfold pℓ pL; omega
  have hpl := pow_pℓ_le p K (by omega) hK
  have hA : pA p K + pℓ p K ≤ 3 * p ^ pℓ p K := by unfold pA; omega
  unfold pn
  have : 1 ≤ p ^ pℓ p K := Nat.one_le_pow _ _ (by omega)
  omega

end OMA.Port25
