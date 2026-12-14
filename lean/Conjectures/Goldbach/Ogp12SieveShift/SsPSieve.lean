import Conjectures.Goldbach.Ogp12SieveShift.SsPLcm

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset
open scoped Classical
noncomputable section

def ssSelbergSift {α : Type*} (B : Finset α) (a : α → ℝ) (event : α → ℕ → Prop) (A : Finset ℕ) :
    ℝ := ∑ x ∈ B.filter (fun x => ∀ p ∈ A, ¬ event x p), a x

def ssSelbergCount {α : Type*} (B : Finset α) (a : α → ℝ) (event : α → ℕ → Prop) (d : ℕ) :
    ℝ := ∑ x ∈ B.filter (fun x => ∀ p ∈ d.primeFactors, event x p), a x

def ssErrorSum (A : Finset ℕ) (R : ℕ → ℝ) (U : ℕ) :=
  ∑ m ∈ ssD A (U^2), (3:ℝ)^m.primeFactors.card * R m

namespace SComp
variable {α : Type*} {A : Finset ℕ} {U d e : ℕ}

def piece (l : ℕ → ℝ) (event : α → ℕ → Prop) (x : α) (d : ℕ) :=
  if ∀ p ∈ d.primeFactors, event x p then l d else 0

lemma hit_one (hs : ∀ p ∈ A, Nat.Prime p) (hU : 1 ≤ U) (l : ℕ → ℝ) (hl : l 1 = 1)
    (event : α → ℕ → Prop) (x : α) (hx : ∀ p ∈ A, ¬event x p) :
    ∑ d ∈ ssD A U, piece l event x d = 1 := by
  have h1 : 1 ∈ ssD A U :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,(sq_prod hs).ne_zero⟩,hU⟩
  rw [sum_eq_single_of_mem 1 h1]
  · simp [piece,hl]
  · intro d hd hne
    unfold piece
    apply ite_eq_right
    intro hf
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpf := Nat.mem_primeFactors.mpr ⟨hp,hpd,(sqD hs hd).ne_zero⟩
    exact hx p (facD hs hd hpf) (hf p hpf)

lemma piece_prod (l : ℕ → ℝ) (event : α → ℕ → Prop) (x : α) (y : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) :
    y * (piece l event x d * piece l event x e) =
      l d * l e * (if ∀ p ∈ (Nat.lcm d e).primeFactors, event x p then y else 0) := by
  have h : (∀ p ∈ (Nat.lcm d e).primeFactors, event x p) ↔
      ((∀ p ∈ d.primeFactors, event x p) ∧ (∀ p ∈ e.primeFactors, event x p)) := by
    rw [fac_lcm hd he]
    exact ⟨fun h => ⟨fun p hp => h p (mem_union_left _ hp),
      fun p hp => h p (mem_union_right _ hp)⟩,
      fun h p hp => (mem_union.mp hp).elim (h.1 p) (h.2 p)⟩
  unfold piece
  by_cases hd' : ∀ p ∈ d.primeFactors, event x p
  · rw [ite_eq_left hd']
    by_cases he' : ∀ p ∈ e.primeFactors, event x p
    · rw [ite_eq_left he', ite_eq_left (h.mpr ⟨hd', he'⟩), mul_comm y]
    · rw [ite_eq_right he',ite_eq_right (fun b => he' (h.mp b).2),mul_zero,mul_zero,mul_zero]
  · rw [ite_eq_right hd',ite_eq_right (fun b => hd' (h.mp b).1),zero_mul,mul_zero,mul_zero]

lemma sieve_count (hs : ∀ p ∈ A, Nat.Prime p) (hU : 1 ≤ U) (l : ℕ → ℝ) (hl : l 1 = 1)
    (B : Finset α) (a : α → ℝ) (ha : ∀ x ∈ B, 0 ≤ a x)
    (event : α → ℕ → Prop) :
    ssSelbergSift B a event A ≤
      ∑ d ∈ ssD A U, ∑ e ∈ ssD A U, l d * l e * ssSelbergCount B a event (Nat.lcm d e) := by
  calc
    _ ≤ ∑ x ∈ B, a x * (∑ d ∈ ssD A U, piece l event x d)^2 := by
      rw [ssSelbergSift,sum_filter]
      apply sum_le_sum
      intro x hx
      split
      · next hg => rw [hit_one hs hU l hl event x hg,one_pow,mul_one]
      · exact mul_nonneg (ha x hx) (sq_nonneg _)
    _ = _ := by
      simp only [sq,sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [ssSelbergCount,sum_filter,mul_sum]
      exact sum_congr rfl (fun x _ => piece_prod l event x (a x)
        (sqD hs hd).ne_zero (sqD hs he).ne_zero)

lemma small_coefficient {u v X M H R : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : |X-M*H| ≤ R) :
    u*v*X ≤ M*(u*v*H) + R := by
  have hu' : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv
  have hc : u*v*(X-M*H) ≤ R := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu').trans h
  linarith only [hc]

lemma sieve_estimate (hs : ∀ p ∈ A, Nat.Prime p) (hU : 1 ≤ U) (H : ℕ → ℝ)
    (l : ℕ → ℝ) (hl : l 1 = 1) (hl' : ∀ d ∈ ssD A U, |l d| ≤ 1)
    (hG : (∑ d ∈ ssD A U, ∑ e ∈ ssD A U,
      l d*l e*(∏ p ∈ (Nat.lcm d e).primeFactors, H p)) = 1/ssNorm A H U)
    (B : Finset α) (a : α → ℝ) (ha : ∀ x ∈ B, 0 ≤ a x)
    (event : α → ℕ → Prop) (M : ℝ) (R : ℕ → ℝ)
    (hr : ∀ m ∈ ssD A (U^2), |ssSelbergCount B a event m - M*(∏ p ∈ m.primeFactors,H p)| ≤ R m) :
    ssSelbergSift B a event A ≤ M/ssNorm A H U + ssErrorSum A R U := by
  refine (sieve_count hs hU l hl B a ha event).trans ?_
  have hr' : ∀ m ∈ ssD A (U^2), 0 ≤ R m :=
    fun m hm => (abs_nonneg _).trans (hr m hm)
  apply le_trans _ (add_le_add_right (lcm_sum hs R hr') (M/ssNorm A H U))
  rw [div_eq_mul_one_div M,← hG,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  exact small_coefficient (hl' d hd) (hl' e he) (hr _ (lcmD hd he))

end SComp
end
end Conjectures.Goldbach.Ogp12SieveShift_aux
