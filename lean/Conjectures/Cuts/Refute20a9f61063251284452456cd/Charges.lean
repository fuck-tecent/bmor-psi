import Conjectures.Cuts.Refute20a9f61063251284452456cd.Choice

/-! Three integral moments, with all nonmultiplicative cutoffs explicit. -/
noncomputable section
namespace Shift20.Dir
open Finset ArithmeticFunction

variable {m H R K : ℕ} {A B : Finset ℕ}

def harm (A : Finset ℕ) := ∑ p ∈ A, 1 / (p:ℝ)
def cosSum (A : Finset ℕ) (s : ℝ) := ∑ p ∈ A, Real.cos (s * Real.log p) / p
def diagonal (K : ℕ) (f : ArithmeticFunction ℂ) :=
  ∑ n ∈ Icc 1 K, ‖f n‖^2 / (n:ℝ)
def highCost (K H : ℕ) := Real.exp (8 * harm (primes K) + eulerLoss) / 2^H
def premium (m : ℕ) : ℝ := (1 + (m:ℝ)⁻¹)^2 - 1

theorem diag_major {f : ArithmeticFunction ℂ} {g : ArithmeticFunction ℝ}
    (hf : Major f g) (hg : IsMultiplicative g)
    (hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖g (p^k)‖ ≤ k+1) (K : ℕ) :
    diagonal K f ≤ Real.exp ((∑ p ∈ primes K, ‖g p‖^2/(p:ℝ)) + eulerLoss) := by
  refine le_trans (sum_le_sum fun n _ => ?_) (squared_bound hg hb K)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]
  gcongr
  exact hf n

theorem harm_mono (h : A ⊆ B) : harm A ≤ harm B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem costR (m H R : ℕ) (K : ℕ) (hm : 0 < m) (hd : Disjoint A B) (hs : A ∪ B ⊆ primes K) :
    diagonal K (approx m H R A B * rest R (A∪B)) ≤
      Real.exp (4 * harm (primes K) - 3 * harm (A ∪ B) + eulerLoss) := by
  refine le_trans (diag_major ((approx_major m H R A B).mul (rest_major R _))
    ((full_flat m hd).mult.mul (residual_flat _).mult)
    ((full_flat m hd).pair (residual_flat _)) K) ?_
  suffices ∑ p ∈ primes K, ‖(full m A B * residual (A∪B)) p‖^2/(p:ℝ) =
      4 * harm (primes K) - 3 * harm (A∪B) by rw [this]
  have ht : (primes K).filter (· ∈ A∪B) = A∪B := filter_mem_eq_inter.trans
    (inter_eq_right.mpr hs)
  unfold harm
  conv_rhs => rhs; rhs; rw [← ht,sum_filter]
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have pp := (mem_primes.mp hp).1
  have hx := residual_local (A∪B) pp 0
  rw [pow_one] at hx
  rw [(full_flat m hd).prime (residual_flat _) pp,full_unit hm hd pp,hx]
  split <;> norm_num <;> ring

theorem costL (m H R : ℕ) (K : ℕ) (hm : 0 < m) (hd : Disjoint A B) (hs : A ⊆ primes K) :
    diagonal K (approx m H R A B * piece m H A) ≤
      Real.exp (harm (primes K) + premium m * harm A + eulerLoss) := by
  refine le_trans (diag_major ((approx_major m H R A B).mul (piece_major m H A))
    ((full_flat m hd).mult.mul (root_flat hm _).mult)
    ((full_flat m hd).pair (root_flat hm _)) K) ?_
  suffices ∑ p ∈ primes K, ‖(full m A B * root m A) p‖^2/(p:ℝ) =
      harm (primes K) + premium m * harm A by rw [this]
  have ht : (primes K).filter (· ∈ A) = A := filter_mem_eq_inter.trans
    (inter_eq_right.mpr hs)
  unfold harm
  conv_rhs => rhs; rhs; rw [← ht,sum_filter]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have pp := (mem_primes.mp hp).1
  rw [(full_flat m hd).prime (root_flat hm _) pp,full_unit hm hd pp]
  have hx : root m A p = if p ∈ A then (m:ℝ)⁻¹ else 0 := by
    have hh := linear_local (fun p => if p ∈ A then (m:ℝ)⁻¹ else 0) pp 0
    simpa [root] using hh
  rw [hx,Real.norm_eq_abs,sq_abs]
  split <;> simp [premium]
  ring

theorem ideal_cost (m K : ℕ) (hm : 0 < m) (hd : Disjoint A B)
    (hs : A ∪ B ⊆ primes K) (s : ℝ) :
    diagonal K (ideal m A B s) ≤
      Real.exp (harm A + (2 * harm B + 2 * cosSum B s) + eulerLoss) := by
  refine le_trans (squared_bound (ideal_mult m hd s) (ideal_le m hd s) K) ?_
  suffices ∑ p ∈ primes K, ‖ideal m A B s p‖^2/(p:ℝ) =
      harm A + (2 * harm B + 2 * cosSum B s) by rw [this]
  have hA : (primes K).filter (· ∈ A) = A := filter_mem_eq_inter.trans
    (inter_eq_right.mpr (subset_union_left.trans hs))
  have hB : (primes K).filter (· ∈ B) = B := filter_mem_eq_inter.trans
    (inter_eq_right.mpr (subset_union_right.trans hs))
  unfold harm cosSum
  conv_rhs =>
    lhs; rw [← hA,sum_filter]
  conv_rhs =>
    rhs; rw [← hB,sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [ideal_prime hm hd s (mem_primes.mp hp).1]
  split_ifs <;> ring

theorem pair_cost (m H K : ℕ) (hm : 0 < m) (hd : Disjoint A B)
    (hs : A ∪ B ⊆ primes K) (s : ℝ) :
    diagonal K (pair m H A B s) ≤
      Real.exp (harm A + (2 * harm B + 2 * cosSum B s) + eulerLoss) + highCost K H := by
  have hf := both_flat m hd
  have hg := root_bound m B
  have hbig := huge_bound (hf.mult.mul hg.mult) (hf.pair hg) H K
  refine le_trans ?_ (add_le_add (ideal_cost m K hm hd hs s) hbig)
  unfold diagonal
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  split
  next h =>
    have hmj := pair_major m H A B s n
    apply le_add_of_nonneg_of_le (by positivity)
    change _ ≤ ‖large m A B n‖^2 / (n:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg ((pair_major m H A B s).nonneg n)]
    gcongr
  next h =>
    rw [pair_agree (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1) (le_of_not_gt h), add_zero]

def ones (X : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∈ Icc 1 X then 1 else 0, by simp⟩

theorem diff_apply (f g : ArithmeticFunction ℂ) (n : ℕ) : (f-g) n = f n - g n := rfl

def gapCost (X R : ℕ) := ∑ n ∈ Icc 1 X, if R < n then 1 / (n:ℝ) else 0

def squareCost (P K : ℕ) :=
  ∑ n ∈ Icc 1 K, (if ∃ p ∈ Icc (P+1) K, p^2 ∣ n then 1/(n:ℝ) else 0)

theorem high_count (K H : ℕ) :
    ∑ n ∈ Icc 1 K, (if H < n.primeFactors.card then 1/(n:ℝ) else 0) ≤ highCost K H := by
  have hf := residual_flat ∅
  have h₁ : ∀ n : ℕ, 0 < n → ‖residual ∅ n‖^2 = 1 := by
    intro n hn
    simp [residual,prodPrimeFactors_apply hn.ne']
  refine le_trans (sum_le_sum fun n hn => ?_) (huge_bound hf.mult
    (fun p hp k => (hf.le p hp k).trans (by simp)) H K)
  rw [h₁ n (mem_Icc.mp hn).1]

theorem approx_cost (m H R K X P : ℕ) (hm : 0 < m) (hd : Disjoint A B)
    (hs : A ∪ B ⊆ Icc (P+1) K)
    (hX : X ≤ K) (hsize : Supported (approx m H R A B) X) :
    diagonal K (ones X - approx m H R A B) ≤
      4 * (gapCost X R + squareCost P K + highCost K H) := by
  have h₁ : diagonal K (ones X - approx m H R A B) =
      diagonal X (ones X - approx m H R A B) := by
    symm
    apply sum_subset (Icc_subset_Icc le_rfl hX)
    intro n hn hx
    have hz : approx m H R A B n = 0 := by
      by_contra h
      exact hx (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,hsize n h⟩)
    rw [diff_apply,hz,show ones X n = 0 from ite_eq_right hx]
    simp
  rw [h₁]
  have h₂ : squareCost P X ≤ squareCost P K := by
    refine le_trans (sum_le_sum (g := fun n =>
      if ∃ p ∈ Icc (P+1) K, p^2 ∣ n then 1/(n:ℝ) else 0) ?_)
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hX)
        (fun _ _ _ => by split <;> positivity))
    intro n _
    split
    next h =>
      obtain ⟨p,hp,hd⟩ := h
      rw [ite_eq_left (show ∃ p ∈ Icc (P+1) K, p^2 ∣ n from
        ⟨p,Icc_subset_Icc le_rfl hX hp,hd⟩)]
    next => split <;> positivity
  have h₃ : ∑ n ∈ Icc 1 X, (if H < n.primeFactors.card then 1/(n:ℝ) else 0) ≤ highCost K H := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hX)
      (fun _ _ _ => by split <;> positivity)) (high_count K H)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h₂) h₃)
    (by norm_num : (0:ℝ) ≤ 4))
  unfold diagonal gapCost squareCost
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  have hf : ‖approx m H R A B n‖ ≤ 1 :=
    (approx_major m H R A B n).trans (le_trans (le_abs_self _) ((full_flat m hd).bound n))
  rw [diff_apply,show ones X n = 1 from ite_eq_left hn]
  have hsq : ‖1 - approx m H R A B n‖^2 / (n:ℝ) ≤ 4 * (1/(n:ℝ)) := by
    have hl := norm_sub_le (1:ℂ) (approx m H R A B n)
    rw [norm_one] at hl
    rw [← mul_div_assoc,mul_one]
    gcongr
    nlinarith [norm_nonneg (1 - approx m H R A B n)]
  by_cases h : R < n ∨ (∃ p ∈ Icc (P+1) X, p^2 ∣ n) ∨ H < n.primeFactors.card
  · apply hsq.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hpos : (0:ℝ) ≤ 1/n := by positivity
    rcases h with h|h|h <;> rw [ite_eq_left h] <;> split_ifs <;> linarith only [hpos]
  push Not at h
  have hx : ∀ p ∈ A∪B, ¬ p^2 ∣ n := by
    intro p hp hdiv
    have hu := mem_Icc.mp (hs hp)
    have hle : p ≤ X := (Nat.le_of_dvd hn₁ (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0))
      hdiv)).trans hn₂
    exact h.2.1 p (mem_Icc.mpr ⟨hu.1,hle⟩) hdiv
  rw [approx_agree hn₁ h.2.2 h.1, lift_apply, full_exact hm (by omega) hd hx]
  simp
  split_ifs <;> positivity

end Shift20.Dir
