import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
Prime powers in the equal-gcd problem. Split the prime factorization at Y.
Below Y we retain the exact exponent vector. Above it the exponent e at p
contributes the e distinct entries (p,0), …, (p,e-1). Intersections therefore
recover the large-prime part of the gcd.

The prime-power set idea goes back to Erdős (1964), also discussed at
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7558.
-/
namespace GcdSunflower

open Finset

abbrev Letter := Sigma (fun _ : ℕ => ℕ)

def layers (Y a : ℕ) : Finset Letter :=
  a.primeFactors.sigma (fun p => range (if Y ≤ p then a.factorization p else 0))

def signature (Y N a : ℕ) : Fin Y → Fin (Nat.log 2 N + 1) :=
  fun i => ⟨min (a.factorization i.val) (Nat.log 2 N), Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {a b c d N p i Y : ℕ}

theorem mem_layers (ha : 0 < a) (hp : Y ≤ p) :
    (⟨p,i⟩ : Letter) ∈ layers Y a ↔ i < a.factorization p := by
  rw [layers, mem_sigma]
  change p ∈ a.primeFactors ∧ i ∈ range (if Y ≤ p then a.factorization p else 0) ↔ _
  rw [ite_eq_left hp, mem_range, Nat.mem_primeFactors_of_ne_zero ha.ne']
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hn
    rw [Nat.factorization_eq_zero_of_not_prime a hn] at h
    omega
  · exact Nat.dvd_of_factorization_pos (by omega)

theorem exponent_bound (ha : 0 < a) (hN : a ≤ N) (p : ℕ) :
    a.factorization p ≤ Nat.log 2 N := by
  by_cases hp : p.Prime
  · apply Nat.le_log_of_pow_le (by decide)
    calc
      2 ^ a.factorization p ≤ p ^ a.factorization p := Nat.pow_le_pow_left hp.two_le _
      _ ≤ a := Nat.le_of_dvd ha (Nat.ordProj_dvd a p)
      _ ≤ N := hN
  · rw [Nat.factorization_eq_zero_of_not_prime a hp]
    exact Nat.zero_le _

theorem small_eq (ha : 0 < a) (haN : a ≤ N) (hb : 0 < b) (hbN : b ≤ N)
    (hs : signature Y N a = signature Y N b) (hp : p < Y) :
    a.factorization p = b.factorization p := by
  have h := congrArg Fin.val (congrFun hs ⟨p, hp⟩)
  change min (a.factorization p) (Nat.log 2 N) = min (b.factorization p) (Nat.log 2 N) at h
  rwa [min_eq_left (exponent_bound ha haN p), min_eq_left (exponent_bound hb hbN p)] at h

theorem layers_bound (ha : 0 < a) (hN : a ≤ N) (hY : 1 < Y) :
    (layers Y a).card ≤ Nat.log Y N := by
  apply Nat.le_log_of_pow_le hY
  unfold layers
  rw [card_sigma]
  simp only [card_range]
  rw [← prod_pow_eq_pow_sum]
  refine le_trans ?_ ((Nat.prod_primeFactors_pow_factorization ha.ne').symm.le.trans hN)
  apply prod_le_prod
  intro p hp
  split
  · exact Nat.pow_le_pow_left (by assumption) _
  · rw [pow_zero]
    exact Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp hp).1.pos

theorem layers_inj (ha : 0 < a) (haN : a ≤ N) (hb : 0 < b) (hbN : b ≤ N)
    (hs : signature Y N a = signature Y N b) (hl : layers Y a = layers Y b) : a = b := by
  apply Nat.eq_of_factorization_eq ha.ne' hb.ne'
  intro p
  rcases Nat.lt_or_ge p Y with hp | hp
  · exact small_eq ha haN hb hbN hs hp
  · have he (i : ℕ) : i < a.factorization p ↔ i < b.factorization p := by
      rw [← mem_layers ha hp, ← mem_layers hb hp, hl]
    exact Nat.le_antisymm (not_lt.mp fun h => (Nat.lt_irrefl _ ((he _).mp h)))
      (not_lt.mp fun h => (Nat.lt_irrefl _ ((he _).mpr h)))

theorem gcd_eq_of_inter
    (ha : 0 < a) (haN : a ≤ N) (hb : 0 < b) (hbN : b ≤ N)
    (hc : 0 < c) (hcN : c ≤ N) (hd : 0 < d) (hdN : d ≤ N)
    (hac : signature Y N a = signature Y N c)
    (hbd : signature Y N b = signature Y N d)
    (h : layers Y a ∩ layers Y b = layers Y c ∩ layers Y d) :
    Nat.gcd a b = Nat.gcd c d := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ ha).ne'
    (Nat.gcd_pos_of_pos_left _ hc).ne'
  intro p
  rw [Nat.factorization_gcd ha.ne' hb.ne', Nat.factorization_gcd hc.ne' hd.ne',
    Finsupp.inf_apply, Finsupp.inf_apply]
  rcases Nat.lt_or_ge p Y with hp | hp
  · rw [small_eq ha haN hc hcN hac hp, small_eq hb hbN hd hdN hbd hp]
  · have he (i : ℕ) : i < min (a.factorization p) (b.factorization p) ↔
         i < min (c.factorization p) (d.factorization p) := by
      rw [lt_min_iff, lt_min_iff, ← mem_layers ha hp, ← mem_layers hb hp,
        ← mem_layers hc hp, ← mem_layers hd hp, ← mem_inter, ← mem_inter, h]
    exact Nat.le_antisymm (not_lt.mp fun hlt => (Nat.lt_irrefl _ ((he _).mp hlt)))
      (not_lt.mp fun hlt => (Nat.lt_irrefl _ ((he _).mpr hlt)))

end GcdSunflower
