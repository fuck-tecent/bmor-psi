import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace PrimeCases
lemma repair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : Even (p+q)) :
    ∃ a b e : ℕ, a.Prime ∧ b.Prime ∧ 3≤a ∧ 3≤b ∧ 1≤e ∧ a+b+2^e=p+q+4 := by
  rcases hp.eq_two_or_odd with hp2 | hpo
  · subst p
    have hq2 : q = 2 := by
      rcases hq.eq_two_or_odd with hq2 | hqo
      · exact hq2
      · have hm := Nat.even_iff.mp h
        have hqm := hqo
        omega
    subst q
    exact ⟨3, 3, 1, by decide, by decide, by omega, by omega, by omega, by norm_num⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; have := hpo; omega
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      have := hpo
      have := Nat.even_iff.mp h
      omega
    exact ⟨p, q, 2, hp, hq, hp3, hq3, by omega, by norm_num⟩

lemma even_powers {k : ℕ} (a : Fin k → ℕ) : Even (∑ i, 2 ^ (a i + 1)) := by
  refine ⟨∑ i, 2 ^ a i, ?_⟩
  simp only [pow_succ, mul_two, Finset.sum_add_distrib]

lemma prime_sum_even {k N p q : ℕ} (a : Fin k → ℕ) (hN : Even N)
    (heq : N = p + q + ∑ i, 2 ^ (a i + 1)) : Even (p+q) := by
  rw [heq] at hN
  exact (Nat.even_add.mp hN).mpr (even_powers a)
end PrimeCases

open scoped BigOperators
namespace LinnikPad

def pad {k : ℕ} (ν : Fin k → ℕ) (e m : ℕ) : Fin (k+1+m) → ℕ :=
  Fin.addCases (Fin.cons e ν) (fun _ : Fin m => 1)

lemma pad_positive {k : ℕ} (ν : Fin k → ℕ) (e m : ℕ)
    (hν : ∀ i, 1 ≤ ν i) (he : 1 ≤ e) : ∀ i, 1 ≤ pad ν e m i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [pad, Fin.addCases_left]
    change 1 ≤ (Fin.cons e ν : Fin (k+1) → ℕ) j
    refine Fin.cases he (fun j => hν j) j
  · intro j
    simp [pad]

lemma pad_sum {k : ℕ} (ν : Fin k → ℕ) (e m : ℕ) :
    (∑ i : Fin (k+1+m), 2 ^ (pad ν e m i)) =
      (∑ i : Fin k, 2 ^ (ν i)) + 2^e + 2*m := by
  simp [pad, Fin.sum_univ_add, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Nat.mul_comm, Nat.add_comm]

end LinnikPad

namespace LinnikPadding

theorem from_five (h : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ,
      N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) : (letI := Classical.propDecidable;
(∃ N₈ : ℕ, 20 ≤ N₈ ∧
  ∀ N : ℕ, N₈ ≤ N → N % 2 = 0 →
    ∃ p₁ ∈ Finset.Icc 3 N, ∃ p₂ ∈ Finset.Icc 3 N, ∃ ν : Fin 8 → ℕ,
      p₁.Prime ∧ p₂.Prime ∧ (∀ i : Fin 8, 1 ≤ ν i) ∧
      p₁ + p₂ + (∑ i : Fin 8, (2 ^ (ν i))) = N) ∧
(∃ N₁₃ : ℕ, 30 ≤ N₁₃ ∧
  ∀ N : ℕ, N₁₃ ≤ N → N % 2 = 0 →
    ∃ p₁ ∈ Finset.Icc 3 N, ∃ p₂ ∈ Finset.Icc 3 N, ∃ ν : Fin 13 → ℕ,
      p₁.Prime ∧ p₂.Prime ∧ (∀ i : Fin 13, 1 ≤ ν i) ∧
      p₁ + p₂ + (∑ i : Fin 13, (2 ^ (ν i))) = N)) := by
  obtain ⟨B, hB⟩ := h
  have extend (m lower : ℕ) :
      ∃ K : ℕ, lower ≤ K ∧ ∀ N : ℕ, K ≤ N → N % 2 = 0 →
        ∃ p ∈ Finset.Icc 3 N, ∃ q ∈ Finset.Icc 3 N, ∃ v : Fin (5+1+m) → ℕ,
          p.Prime ∧ q.Prime ∧ (∀ i, 1 ≤ v i) ∧ p + q + (∑ i, 2 ^ (v i)) = N := by
    refine ⟨max lower (B + 4 + 2*m), le_max_left _ _, ?_⟩
    intro N hN hEven
    have hbig := (le_max_right lower (B+4+2*m)).trans hN
    let M := N - (4 + 2*m)
    have hM : B ≤ M := by dsimp [M]; omega
    have hshift : M + (4+2*m) = N := by dsimp [M]; omega
    have hmEven : Even M := (Nat.even_iff).2 (by omega)
    obtain ⟨p, q, hp, hq, a, heq⟩ := hB M hM hmEven
    have hpq := PrimeCases.prime_sum_even a hmEven heq
    obtain ⟨p',q',e,hp',hq',h3p,h3q,he,hr⟩ := PrimeCases.repair p q hp hq hpq
    let v := LinnikPad.pad (fun i => a i + 1) e m
    have hpos : ∀ i, 1 ≤ v i := LinnikPad.pad_positive _ _ _ (fun i => by omega) he
    have hv := LinnikPad.pad_sum (fun i => a i + 1) e m
    change (∑ i, 2 ^ (v i)) = _ at hv
    have hfinal : p' + q' + (∑ i, 2 ^ (v i)) = N := by omega
    exact ⟨p', Finset.mem_Icc.mpr ⟨h3p, by omega⟩,
      q', Finset.mem_Icc.mpr ⟨h3q, by omega⟩, v, hp', hq', hpos, hfinal⟩
  exact ⟨extend 2 20, extend 7 30⟩

end LinnikPadding
