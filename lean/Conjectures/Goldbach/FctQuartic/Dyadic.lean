import Conjectures.Goldbach.FctQuartic.Boxes

namespace Quartic
open OAI.NumberTheory.Beal Real
variable {a b y k : ℕ}

def Split (a b y k : ℕ) : Prop :=
  a^k+2^(k-2)*b^k=y^2 ∨ a^k=y^2+2^(k-2)*b^k ∨ 2^(k-2)*b^k=y^2+a^k

lemma primitive {A B S : ℕ} (hA : 0 < A) (hB : 0 < B) (hS : 0 < S)
    (hc : A.Coprime B) (he : A+B=S ∨ A=S+B ∨ B=S+A) :
    PrimitiveSum A S B := by
  refine ⟨hA,hS,hB,?_,?_,hc,by omega⟩
  · rcases he with h|h|h
    · rwa [←h,Nat.coprime_self_add_right]
    · rw [h,Nat.coprime_add_self_left] at hc
      rw [h,Nat.coprime_self_add_left]; exact hc.symm
    · rw [h,Nat.coprime_add_self_right] at hc; exact hc
  · rcases he with h|h|h
    · rwa [←h,Nat.coprime_add_self_left]
    · rwa [h,Nat.coprime_add_self_left] at hc
    · rw [h,Nat.coprime_add_self_right] at hc
      rw [h,Nat.coprime_self_add_right]; exact hc.symm

lemma dyad_bound (ha : Odd a) (hb : 0 < b) (hy : 1 < y) (hc : Nat.Coprime a b)
    (he : Split a b y k) (hk : 7 ≤ k) :
    max (a^k) (2^(k-2)*b^k) ≤ 2^411 ∧
    (11 ≤ k → max (a^k) (2^(k-2)*b^k) ≤ 2^119) := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
  have hc' : (a^k).Coprime (2^(k-2)*b^k) :=
    ((ha.coprime_two_right.pow_right _).mul_right (hc.pow_right _)).pow_left _
  let B := 2^(k-2)*b^k
  have H := primitive (by positivity) (by positivity) (by positivity) hc' (S:=y^2) he
  have ord (p : Nat.Primes) (hd : p.val ∣ B) : k ≤ B.factorization p.val ∨
      (p.val = 2 ∧ k-2 ≤ B.factorization p.val) := by
    unfold B at *
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply]
    rcases p.property.dvd_or_dvd hd with d|d
    · exact .inr ⟨(Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp
        (p.property.dvd_of_dvd_pow d), (Full.pow (by decide : 0 < 2) (k-2) _ p.property d).trans
          (Nat.le_add_right ..)⟩
    exact .inl ((Full.pow hb k _ p.property d).trans (Nat.le_add_left ..))
  have fB : Full 4 B := by
    intro p hp hd
    rcases ord ⟨p,hp⟩ hd with h|⟨_,h⟩ <;> change _ ≤ B.factorization p at h <;> omega
  have fa := Full.pow ha0 k
  have fj := Full.pow (show 0 < y by omega) 2
  have aux {n : ℕ} {r u : ℝ} (h : Rate n r) (hn : n ≤ k) (hu : 0 ≤ u)
      (base : ∀ m : ℕ, k-2 ≤ m → m < n →
        (7 ≤ m ∧ (r-0.264)*(m:ℝ) ≤ u) ∨ r*(m:ℝ) ≤ u) :
      Conditions n r u (max (a^k) B) (y^2) (min (a^k) B) := by
    rcases le_total B (a^k) with hle|hle
    · rw [max_eq_left hle,min_eq_right hle]
      exact ⟨H,h,fB,fa.mono (by omega),hu,fun p d => .inl ((fa.mono hn) _ p.property d),
        fun p d => .inl (fj _ p.property d)⟩
    rw [max_eq_right hle,min_eq_left hle]
    refine ⟨H.cba,h,fa.mono (by omega),fB.mono (by decide),hu,?_,
      fun p d => .inl (fj _ p.property d)⟩
    intro p d
    by_cases hm : n ≤ B.factorization p.val
    · exact .inl hm
    rcases ord p d with h'|⟨hp,h'⟩
    · omega
    exact .inr ⟨hp,base _ h' (by omega)⟩
  have le : min (a^k) B ≤ max (a^k) B := min_le_max
  constructor
  · have h := aux seven hk (by norm_num : (0:ℝ) ≤ 1.584) (by
      intro m hm hm'
      right
      linarith [show (m:ℝ) ≤ 6 by exact_mod_cast (show m ≤ 6 by omega)])
    apply double_bound h (by norm_num) _ le <;> push_cast <;> linarith [log_two_gt_d9]
  · intro hk'
    have h := aux eleven hk' (by norm_num : (0:ℝ) ≤ 0.23) (by
      intro m hm hm'
      left
      refine ⟨by omega,?_⟩
      linarith [show (m:ℝ) ≤ 10 by exact_mod_cast (show m ≤ 10 by omega)])
    apply double_bound h (by norm_num) _ le <;> push_cast <;> linarith [log_two_gt_d9]
end Quartic
