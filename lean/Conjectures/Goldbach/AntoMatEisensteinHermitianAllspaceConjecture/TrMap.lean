import Mathlib

namespace Tr

def QuadraticHits : Prop :=
  ∀ (L A : ℕ), 0 < L → 0 < A →
  ∃ w : ℕ, 5 ≤ w ∧ ∀ W : ℕ, 1 ≤ W → (∀ r : ℕ, r.Prime → r ≤ w → r ∣ W) →
    ∀ p q : ℕ, 0 < p → p < W → p.Coprime W → 0 < q → q < W → q.Coprime W →
      ∀ B C : ℕ, ∃ n t : ℕ, (W*n+p).Prime ∧ (W*(L*n+A*t^2+B*t+C)+q).Prime

theorem shiftPositive (A : ℕ) (hA : 0 < A) (B C : ℤ) :
    ∃ k : ℤ, 0 ≤ 2*A*k+B ∧ 0 ≤ A*k^2+B*k+C := by
  have hb0 := abs_nonneg B
  have hc0 := abs_nonneg C
  have hb1 := neg_le_abs B
  have hc1 := neg_le_abs C
  let k := |B| + |C| + 1
  have ha : (1:ℤ) ≤ A := by omega
  have hk : 1 ≤ k := by dsimp [k]; omega
  have h1 : |B| + |C| + 1 ≤ (A:ℤ)*k := by
    exact le_mul_of_one_le_left (by omega) ha
  have h2 : |C| ≤ (A*k+B)*k := by
    have hb : |C| ≤ (A:ℤ)*k+B := by omega
    exact hb.trans (le_mul_of_one_le_right (by omega) hk)
  exact ⟨k,by linarith [neg_le_abs B], by linarith [neg_le_abs C]⟩

theorem hitSigned (h : QuadraticHits) (L A : ℕ) (hl : 0 < L) (ha : 0 < A) :
    ∃ w : ℕ, 5 ≤ w ∧ ∀ W : ℕ, 1 ≤ W → (∀ r : ℕ, r.Prime → r ≤ w → r ∣ W) →
      ∀ p : ℕ, 0 < p → p < W → p.Coprime W →
      ∀ B C : ℤ, C.natAbs.Coprime W →
      ∃ n : ℕ, ∃ t : ℤ, (W*n+p).Prime ∧
        0 < (W:ℤ)*(L*(n:ℤ)+A*t^2+B*t)+C ∧
        ((W:ℤ)*(L*(n:ℤ)+A*t^2+B*t)+C).natAbs.Prime := by
  obtain ⟨w,hw,hf⟩ := h L A hl ha
  refine ⟨w,hw,?_⟩
  intro W hp hw' p hpp hpW hpc B C hc
  have hw0 : (W:ℤ) > 0 := by omega
  let q := (C % (W:ℤ)).toNat
  have eq : (q:ℤ) = C % (W:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hlq : q < W := by have := Int.emod_lt_of_pos C hw0;omega
  have hq : q.Coprime W := by
    have hcop : IsCoprime C (W:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa)
    have h' : IsCoprime (q:ℤ) (W:ℤ) := by
      rw [eq,Int.emod_def]
      simpa using hcop
    simpa using Int.isCoprime_iff_nat_coprime.mp h'
  have hq0 : 0 < q := by
    by_contra! hn
    have e : q = 0 := by omega
    simp [e] at hq
    omega
  obtain ⟨k,hk,hlk⟩ := shiftPositive A ha B (C / (W:ℤ))
  obtain ⟨n,t,hn,ht⟩ := hf W hp hw' p q hpp hpW hpc hq0 hlq hq
    (2*A*k+B).toNat (A*k^2+B*k+C/(W:ℤ)).toNat
  refine ⟨n,k+t,hn,?_⟩
  have e : (W:ℤ)*(L*(n:ℤ)+A*(k+t)^2+B*(k+t))+C =
      ((W*(L*n+A*t^2+(2*A*k+B).toNat*t+(A*k^2+B*k+C/(W:ℤ)).toNat)+q:ℕ):ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hk,Int.toNat_of_nonneg hlk,eq,Int.emod_def]
    ring
  rw [e,Int.natAbs_natCast]
  exact ⟨by exact_mod_cast ht.pos,ht⟩

end Tr
