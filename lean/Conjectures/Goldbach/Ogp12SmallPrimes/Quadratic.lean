import Conjectures.Goldbach.Ogp12SmallPrimes.Modes

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter Topology
noncomputable section

lemma prime_roots (b : ℕ) {p : ℕ} (hp : p.Prime) :
    (roots b p).card ≤ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he (v : ℕ) (hv : v ∈ roots b p) : (b : ZMod p) * (v : ZMod p) ^ 2 = -1 := by
    have hv' := Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp hv).2
    rw [← ZMod.natCast_eq_zero_iff] at hv'
    simpa only [form, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, one_pow,
      one_mul, add_comm, ← eq_neg_iff_add_eq_zero] using hv'
  rcases (roots b p).eq_empty_or_nonempty with hz | ⟨r, hr⟩
  · rw [hz, card_empty]; omega
  have hb : (b : ZMod p) ≠ 0 := by
    intro h
    have := he r hr
    simp [h] at this
  refine (card_le_card_of_injOn (t := ({(r : ZMod p), -(r : ZMod p)} : Finset _))
    (fun v : ℕ => (v : ZMod p)) ?_ ?_).trans card_le_two
  · intro v hv
    have hs := mul_left_cancel₀ hb ((he v hv).trans (he r hr).symm)
    exact mem_insert.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).imp_right mem_singleton.mpr)
  · intro v hv w hw heq
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hv).1) (mem_range.mp (mem_filter.mp hw).1)

def twist (δ n : ℕ) : ℝ := if n.Coprime (4 * δ) then (jacobiSym (-(δ : ℤ)) n : ℝ) else 0

lemma twist_mod (δ n : ℕ) : twist δ (n % (4 * δ)) = twist δ n := by
  have he : (n % (4 * δ)).Coprime (4 * δ) ↔ n.Coprime (4 * δ) := by
    unfold Nat.Coprime; rw [(Nat.mod_modEq n (4 * δ)).gcd_eq]
  unfold twist
  by_cases hc : n.Coprime (4 * δ)
  · rw [ite_eq_left hc, ite_eq_left (he.mpr hc)]
    have ho : Odd n := Nat.coprime_two_right.mp (hc.of_dvd_right (dvd_mul_of_dvd_left (by decide) δ))
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (jacobiSym.mod_right (-(δ : ℤ)) ho).symm
  · rw [ite_eq_right hc, ite_eq_right (mt he.mp hc)]

lemma twist_mul (δ : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    twist δ (m * n) = twist δ m * twist δ n := by
  simp only [twist, Nat.coprime_mul_iff_left, jacobiSym.mul_right' _ hm.ne' hn.ne', Int.cast_mul]
  split_ifs <;> first | tauto | simp

lemma twist_bound (δ n : ℕ) : |twist δ n| ≤ 1 := by
  unfold twist
  split
  · rcases jacobiSym.trichotomy (-(δ : ℤ)) n with he | he | he <;> simp [he]
  · simp

lemma twist_prime {δ p : ℕ} (hp : p.Prime) (hc : p.Coprime (4 * δ)) :
    ((roots δ p).card : ℝ) = twist δ p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : 2 < p := by
    have h := hp.two_le
    have hn : p ≠ 2 := fun he => hp.coprime_iff_not_dvd.mp hc
      (dvd_mul_of_dvd_left (by rw [he]; decide) _)
    omega
  have hd : (δ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => hp.coprime_iff_not_dvd.mp hc (dvd_mul_of_dvd_right hd _)
  have he (v : ℕ) : form δ 1 v % p = 0 ↔ (δ : ZMod p) * (v : ZMod p) ^ 2 = -1 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp only [form, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul, one_pow, one_mul]
    rw [add_comm, ← eq_neg_iff_add_eq_zero]
  have hr : ((roots δ p).card : ℤ) = jacobiSym (-(δ : ℤ)) p + 1 := by
    rw [roots, ← sum_boole, ← jacobiSym.legendreSym.to_jacobiSym]
    simp_rw [he]
    rw [FiDiag.rangeZ (fun v : ZMod p => if δ * v ^ 2 = -1 then (1 : ℤ) else 0),
      FiDiag.sqCount ht _ _ hd]
    simp [legendreSym]
  rw [twist, ite_eq_left hc]
  exact_mod_cast hr

def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def twistedPrime (δ n : ℕ) := twist δ n * primeWeight n

def primeBalance (δ n : ℕ) := ∑ i ∈ range (n + 1), twistedPrime δ i

lemma balance_bound {δ : ℕ} (hd : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |primeBalance δ n| ≤ C * n / Real.log n := by
  have he : primeBalance δ = Ogp12DiagonalWeighted_aux.primeBalance 1 δ := by
    funext N
    refine sum_congr rfl fun n _ => ?_
    have ht : twist δ n = (Ogp12DiagonalWeighted_aux.quadChar 1 δ n : ℝ) := by
      simp [twist, Ogp12DiagonalWeighted_aux.quadChar]
    unfold twistedPrime
    rw [ht]
    rfl
  rw [he]
  exact Ogp12DiagonalWeighted_aux.balance_bound one_pos hd

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
