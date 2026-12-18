import Conjectures.Goldbach.FctQuartic.Part2Split
import Conjectures.Goldbach.FctQuartic.Part6Odd
import Conjectures.Goldbach.FctQuartic.Part7Dyadic
import Conjectures.Goldbach.FctQuartic.Part1Range
import Conjectures.Goldbach.FctQuartic.Part4Six
import Conjectures.Goldbach.FctQuartic.Part5Small
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof

theorem difference_prime {u v y z n : ℕ} (hu : 0 < u) (hv : 0 < v) (hy : 1 < y) (hz : 1 < z)
    (hn : n = 6 ∨ n = 9 ∨ (Nat.Prime n ∧ 5 ≤ n))
    (hc : Nat.Coprime u v) (he : v^2 + z^n = u^2) (hs : u = y^2 ∨ v = y^2) :
    Nat.Prime n := by
  have h5 : 5 ≤ n := by rcases hn with h | h | h <;> omega
  have hlt : v < u := by
    have hpos : 0 < z^n := by positivity
    nlinarith only [he, hpos]
  rcases split_diff hu hv hz h5 hc he with
    ⟨a,b,hab,ha,hb,h₁,h₂,_⟩ | ⟨a,b,hab,ha,hz',h⟩
  · exact (odd_reduction (y := y) (n := n) hn hab ha hb hy (by omega) (by omega)).1
  · have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hz'; omega)
    have hp : 2^(n-1)*b^n = 2*(2^(n-2)*b^n) := by
      rw [← mul_assoc, ← pow_succ', show n-2+1=n-1 by omega]
    exact (dyadic_reduction hn hab ha hb hy (by omega)).1

-- For any divisor of the exponent in the reduced list, the only
-- surviving possibility is a prime. This does not use the prime bounds.
theorem divisor_prime {x y z n : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (hn : n = 4 ∨ n = 6 ∨ n = 9 ∨ (Nat.Prime n ∧ 5 ≤ n))
    (he : x^2+y^4=z^n ∨ x^2+z^n=y^4 ∨ y^4+z^n=x^2) : Nat.Prime n ∧ 5 ≤ n := by
  rcases hn with rfl | hn
  · exact (four hx hy hz he).elim
  refine ⟨?_, by omega⟩
  rcases he with h|h|h
  · rcases hn with rfl|rfl|⟨hp,_⟩
    · exact (six hx hy hz hxy hxz hyz h).elim
    · exact (small_sum hx hy hz (.inr rfl) hxy h).elim
    · exact hp
  · exact difference_prime (u := y^2) (v := x) (by positivity) (by omega)
      hy hz hn (hxy.symm.pow_left 2) (by rw [h, ← pow_mul]) (.inl rfl)
  · exact difference_prime (u := x) (v := y^2) (by omega) (by positivity)
      hy hz hn (hxy.pow_right 2) (by rw [← pow_mul, ← h]) (.inr rfl)

theorem smallDivisor {x y z k : ℕ} (hk : 0 < k) (hd : 4 ∣ k ∨ 6 ∣ k ∨ 9 ∣ k)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (he : x^2+y^4=z^k ∨ x^2+z^k=y^4 ∨ y^4+z^k=x^2) : False := by
  obtain ⟨n, ⟨d, hd⟩, hn⟩ : ∃ n, n ∣ k ∧ (n = 4 ∨ n = 6 ∨ n = 9) := by
    rcases hd with h|h|h
    · exact ⟨4,h,.inl rfl⟩
    · exact ⟨6,h,.inr (.inl rfl)⟩
    · exact ⟨9,h,.inr (.inr rfl)⟩
  have hpos : d ≠ 0 := by rintro rfl; simp at hd; omega
  rw [hd, Nat.mul_comm n d, pow_mul] at he
  have hp := (divisor_prime hx hy (Nat.one_lt_pow hpos hz) hxy
    (hxz.pow_right d) (hyz.pow_right d) (by tauto) he).1
  rcases hn with rfl|rfl|rfl <;> revert hp <;> decide

private theorem fifth_difference {u v y z : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hy : 1 < y) (hz : 1 < z) (hc : Nat.Coprime u v)
    (he : v^2 + z^5 = u^2) (hs : u = y^2 ∨ v = y^2) : Nat.Coprime y 10 := by
  have hlt : v < u := by nlinarith only [he, show 0 < z^5 by positivity]
  suffices h : IsCoprime (y:ℤ) 10 by simpa [Int.isCoprime_iff_nat_coprime] using h
  rcases split_diff hu hv hz (by decide) hc he with
    ⟨a,b,hab,ha,hb,h₁,h₂,_⟩ | ⟨a,b,hab,ha,hz',h⟩
  · obtain ⟨_,t,_,ht⟩ := odd_reduction (y := y) (n := 5) (by decide)
      hab ha hb hy (by omega) (by omega)
    exact (OddFive.parameters ht).1
  · have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hz'; omega)
    norm_num at h
    exact (DyadicFive.signed_cover hab ha hb hy (by omega)).1

-- A necessary condition for either difference when the exponent is
-- divisible by five. The sum is impossible by Gaussian descent.
theorem fifth_restriction {x y z k : ℕ} (hk : 0 < k) (hd : 5 ∣ k)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) (hxy : Nat.Coprime x y)
    (he : x^2+y^4=z^k ∨ x^2+z^k=y^4 ∨ y^4+z^k=x^2) : Nat.Coprime y 10 := by
  obtain ⟨d,hd⟩ := hd
  have hpos : d ≠ 0 := by rintro rfl; simp at hd; omega
  rw [hd, Nat.mul_comm 5 d, pow_mul] at he
  have hz' := Nat.one_lt_pow hpos hz
  rcases he with h|h|h
  · exact (small_sum hx hy hz' (.inl rfl) hxy h).elim
  · exact fifth_difference (u := y^2) (v := x) (by positivity) (by omega)
      hy hz' (hxy.symm.pow_left 2) (by rw [h, ← pow_mul]) (.inl rfl)
  · exact fifth_difference (u := x) (v := y^2) (by omega) (by positivity)
      hy hz' (hxy.pow_right 2) (by rw [← pow_mul, ← h]) (.inr rfl)

-- The odd split gives 122 and 121, and the split at two gives 9 and 7.
-- This calculation is independent of the prime level lowering arguments.
theorem fifth_pair {u v y z : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hy : 1 < y) (hz : 1 < z) (hc : Nat.Coprime u v)
    (he : v^2 + z^5 = u^2) (hs : u = y^2 ∨ v = y^2) :
    (u = 122 ∧ v = 121 ∧ y = 11 ∧ z = 3) ∨
    (u = 9 ∧ v = 7 ∧ y = 3 ∧ z = 2) := by
  have hlt : v < u := by nlinarith only [he, show 0 < z^5 by positivity]
  rcases split_diff hu hv hz (by decide) hc he with
    ⟨a,b,hab,ha,hb,h₁,h₂,hz'⟩ | ⟨a,b,hab,ha,hz',h⟩
  · obtain ⟨_,t,ht,hw⟩ := odd_reduction (y := y) (n := 5) (by decide)
      hab ha hb hy (by omega) (by omega)
    obtain ⟨ha',rfl,hy'⟩ := twiceFive hw
    have : a = 3 := by omega
    have : b = 1 := by norm_num at ht; omega
    subst a b
    left
    norm_num at h₁ h₂ hz'
    omega
  · have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hz'; omega)
    norm_num at h
    obtain ⟨rfl,rfl,rfl⟩ := fiveDyadic hab ha hb hy (by omega)
    right
    norm_num at h hz'
    omega

theorem fifth_classification {x y z k : ℕ} (hk : 0 < k) (hd : 5 ∣ k)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z) (hxy : Nat.Coprime x y)
    (he : x^2+y^4=z^k ∨ x^2+z^k=y^4 ∨ y^4+z^k=x^2) :
    k = 5 ∧ ((x = 7 ∧ y = 3 ∧ z = 2) ∨ (x = 122 ∧ y = 11 ∧ z = 3)) := by
  obtain ⟨d,rfl⟩ := hd
  have hpos : d ≠ 0 := by omega
  rw [Nat.mul_comm 5 d, pow_mul] at he
  have hz' := Nat.one_lt_pow hpos hz
  have hsmall (h : z^d ≤ 3) : d = 1 := by
    by_contra hne
    have h4 : 4 ≤ z^d := (Nat.pow_le_pow_left (show 2 ≤ z from hz) 2).trans (Nat.pow_le_pow_right (by omega : 0 < z)
      (by omega : 2 ≤ d))
    omega
  rcases he with h|h|h
  · exact (small_sum hx hy hz' (.inl rfl) hxy h).elim
  · rcases fifth_pair (u := y^2) (v := x) (by positivity) (by omega)
      hy hz' (hxy.symm.pow_left 2) (by rw [h, ← pow_mul]) (.inl rfl) with
      ⟨hu,_,rfl,_⟩ | ⟨_,rfl,rfl,hz''⟩
    · norm_num at hu
    · obtain rfl := hsmall (by omega)
      exact ⟨rfl,.inl ⟨rfl,rfl,by simpa using hz''⟩⟩
  · rcases fifth_pair (u := x) (v := y^2) (by omega) (by positivity)
      hy hz' (hxy.pow_right 2) (by rw [← pow_mul, ← h]) (.inr rfl) with
      ⟨rfl,_,rfl,hz''⟩ | ⟨_,hv,rfl,_⟩
    · obtain rfl := hsmall (by omega)
      exact ⟨rfl,.inr ⟨rfl,rfl,by simpa using hz''⟩⟩
    · norm_num at hv

-- Every counterexample would preserve its height at a prime exponent at least seven.
theorem prime_counterexample {x y z k : ℕ} (hk : 5 ≤ k)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (he : x^2+y^4=z^k ∨ x^2+z^k=y^4 ∨ y^4+z^k=x^2)
    (hbig : 14884 < max (x^2) (max (y^4) (z^k))) :
    ∃ p w : ℕ, p.Prime ∧ 7 ≤ p ∧ 1 < w ∧ Nat.Coprime x w ∧ Nat.Coprime y w ∧
      w^p = z^k ∧ (x^2+y^4=w^p ∨ x^2+w^p=y^4 ∨ y^4+w^p=x^2) := by
  have h5 : ¬ 5 ∣ k := by
    intro hd
    obtain ⟨rfl,h⟩ := fifth_classification (by omega) hd hx hy hz hxy he
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at hbig
  obtain ⟨p,hd,hp⟩ := divisor hk
  have hn : p ≠ 5 := by rintro rfl; contradiction
  obtain ⟨d,rfl⟩ := hd
  have hpos : d ≠ 0 := by rintro rfl; simp at hk
  rw [Nat.mul_comm p d, pow_mul] at he ⊢
  have hw := Nat.one_lt_pow hpos hz
  obtain ⟨hprime,hl⟩ := divisor_prime hx hy hw hxy (hxz.pow_right d) (hyz.pow_right d) hp he
  have h6 : p ≠ 6 := fun h6 => (by decide : ¬ Nat.Prime 6) (h6 ▸ hprime)
  exact ⟨p,z^d,hprime,by omega,hw,hxz.pow_right d,hyz.pow_right d,rfl,he⟩
end FctQuarticProof
