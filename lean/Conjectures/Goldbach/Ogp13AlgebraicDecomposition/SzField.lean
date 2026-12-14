import Mathlib
import Conjectures.Erdos.SkolemActiveSubsum
import Conjectures.Erdos.SkolemEvalHeight

namespace Sz13

private theorem evalBound {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hk : 1 ≤ k) (Q : Polynomial K) (hd : Q.natDegree < k) (n : ℕ) (U : ℝ)
    (hb : Height.logHeight (fun j : Option (Fin k) =>
      j.elim (1 : K) (fun l => Q.coeff l.val)) ≤ (Module.finrank ℚ K : ℝ) * U) :
    Height.logHeight₁ (Q.eval (n : K)) ≤ (Module.finrank ℚ K : ℝ) *
      (U + (k : ℝ) + k * Real.log ((n : ℝ) + 2)) := by
  cases k with
  | zero => omega
  | succ d =>
    have h := Conjectures.Erdos.SkolemEvalHeight K d n Q (Nat.le_of_lt_succ hd)
    apply h.trans
    have hl : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hh : Real.log ((d : ℝ) + 1) ≤ (d : ℝ) + 1 :=
      Real.log_le_self (by positivity)
    rw [Nat.cast_succ, add_assoc U, mul_add _ U]
    apply add_le_add hb
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem evaluate {k L r n s : ℕ} {u : ℕ → ℤ} (hk : 1 ≤ k)
    {α : Fin s → ℂ} {P : Fin s → Polynomial ℂ}
    (hp : (∀ i, α i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
      (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
      ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n)
    {K : Type} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℂ}
    {a : Fin s → K} {Q : Fin s → Polynomial K}
    (ha : ∀ i, σ (a i) = α i ∧ (Q i).map σ = P i)
    (U : ℝ)
    (hb : ∀ i, Height.logHeight₁ (a i) ≤ (Module.finrank ℚ K : ℝ) * U ∧
      Height.logHeight (fun j : Option (Fin k) =>
        j.elim (1 : K) (fun l => (Q i).coeff l.val)) ≤ (Module.finrank ℚ K : ℝ) * U)
    (hn : u (k+r+L*n) = 0) (hactive : ∃ i, (P i).eval (n : ℂ) ≠ 0) :
    let e := (Module.finrank ℚ K : ℝ)
    let V := U + (k : ℝ) + k * Real.log ((n : ℝ) + 2)
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ s ∧ ∃ a' P' : Fin m → K,
      (∀ i, a' i ≠ 0) ∧ (∀ i, P' i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → a' i ^ q ≠ a' j ^ q) ∧
      (∀ i, Height.logHeight₁ (a' i) ≤ e * U) ∧
      (∀ i, Height.logHeight₁ (P' i) ≤ e * V) ∧
      (∑ i, P' i * a' i ^ n) = 0 ∧
      ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ →
        (∑ i ∈ I, P' i * a' i ^ n) ≠ 0 := by
  intro e V
  have hz (i : Fin s) : a i ≠ 0 := fun h => hp.1 i (by rw [← (ha i).1, h, map_zero])
  have he (i : Fin s) : σ ((Q i).eval (n : K)) = (P i).eval (n : ℂ) := by
    change σ.toRingHom ((Q i).eval (n : K)) = _
    have hqi : (Q i).map σ.toRingHom = P i := (ha i).2
    rw [← Polynomial.eval_map_apply, hqi, map_natCast]
  let x : Fin s → K := fun i => (Q i).eval (n : K) * a i ^ n
  have hx : (∑ i, x i) = 0 := by
    apply σ.injective
    change σ (∑ i, x i) = σ 0
    rw [map_sum, map_zero]
    have hs := hp.2.2.2 n
    rw [hn, Int.cast_zero] at hs
    rw [hs]
    apply Finset.sum_congr rfl
    intro i _
    change σ ((Q i).eval (n : K) * a i ^ n) = _
    rw [map_mul, map_pow, he i, (ha i).1]
  have hi : ∃ i, x i ≠ 0 := by
    obtain ⟨i, hi⟩ := hactive
    exact ⟨i, mul_ne_zero (fun h => hi (by rw [← he i, h, map_zero])) (pow_ne_zero n (hz i))⟩
  obtain ⟨m, hm, hms, f, hne, hsum, hproper⟩ :=
    Conjectures.Erdos.SkolemActiveSubsum K s x hx hi
  refine ⟨m, hm, hms, fun i => a (f i), fun i => (Q (f i)).eval (n : K),
    fun i => hz (f i), ?_, ?_, fun i => (hb (f i)).1, ?_, hsum, hproper⟩
  · intro i hi
    exact hne i (by simp only [x, hi, zero_mul])
  · intro i j hij q hq h
    apply hp.2.1 _ _ (f.injective.ne hij) q hq
    rw [← (ha (f i)).1, ← (ha (f j)).1, ← map_pow, ← map_pow, h]
  · intro i
    have hd : (Q (f i)).natDegree < k := by
      have hd' : Function.Injective σ.toRingHom := σ.injective
      rw [← Polynomial.natDegree_map_eq_of_injective hd']
      have heq : (Q (f i)).map σ.toRingHom = P (f i) := (ha (f i)).2
      rw [heq]
      exact (hp.2.2.1 (f i)).2
    exact evalBound hk _ hd n U (hb (f i)).2

end Sz13
