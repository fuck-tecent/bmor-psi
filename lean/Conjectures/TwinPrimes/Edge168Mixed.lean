import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

theorem Conjectures.TwinPrimes.Edge168Mixed : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (ψ : ZMod p → ℂ),
    ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
    let U := (Finset.univ : Finset (ZMod p)).erase 0
    let K := fun z : ZMod p => (∑ a ∈ U, ∑ b ∈ U, ψ (a+b+z/(a*b))) / (p : ℂ)
    let C := fun A B : ZMod p => ∑ h ∈ U, K (A*h) * star (K (B*h))
    ∀ B : ZMod p, B ≠ 0 → C 0 B = -1 / (p : ℂ)^2) := by
  classical
  intro p inst ψ h0 hadd hne U K
  obtain ⟨s, hs⟩ := hne
  have hall : (∑ x : ZMod p, ψ x) = 0 := by
    have h : ψ s * (∑ x : ZMod p, ψ x) = ∑ x : ZMod p, ψ x := by
      rw [Finset.mul_sum]
      simp_rw [← hadd]
      exact Equiv.sum_comp (Equiv.addLeft s) ψ
    exact (mul_eq_zero.mp (show (ψ s - 1) * (∑ x : ZMod p, ψ x) = 0 by
      rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hs)
  have hu : (∑ x ∈ U, ψ x) = -1 := by
    have h := Finset.sum_erase_add Finset.univ ψ (Finset.mem_univ (0 : ZMod p))
    rw [hall, h0] at h
    exact eq_neg_of_add_eq_zero_left h
  have hk : K 0 = 1 / (p : ℂ) := by
    dsimp only [K]
    simp only [zero_div, add_zero, hadd, ← Finset.mul_sum, ← Finset.sum_mul, hu, neg_mul_neg, one_mul]
  have hscale (d : ZMod p) (hd : d ≠ 0) : (∑ h ∈ U, ψ (d*h)) = -1 := by
    have hf : (∑ h : ZMod p, ψ (d*h)) = 0 := (Equiv.sum_comp (Equiv.mulLeft₀ d hd) ψ).trans hall
    have h := Finset.sum_erase_add Finset.univ (fun x => ψ (d*x)) (Finset.mem_univ (0 : ZMod p))
    simp only [hf, mul_zero, h0] at h
    exact eq_neg_of_add_eq_zero_left h
  intro C B hB
  have hsum : (∑ h ∈ U, K (B*h)) = -(1 / (p : ℂ)) := by
    dsimp only [K]
    simp_rw [div_eq_mul_inv _ (p : ℂ)]
    rw [← Finset.sum_mul, Finset.sum_comm]
    have hh (a b : ZMod p) (ha : a ∈ U) (hb : b ∈ U) :
        (∑ h ∈ U, ψ (a+b+B*h/(a*b))) = -(ψ a * ψ b) := by
      have hd : B / (a*b) ≠ 0 := div_ne_zero hB (mul_ne_zero
        (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1)
      simp_rw [show ∀ h, B*h/(a*b) = B/(a*b)*h from fun h => by ring, hadd]
      rw [← Finset.mul_sum, hscale _ hd, mul_neg_one]
    have he : (∑ a ∈ U, ∑ h ∈ U, ∑ b ∈ U, ψ (a+b+B*h/(a*b))) =
        ∑ a ∈ U, ∑ b ∈ U, -(ψ a * ψ b) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b hb => hh a b ha hb
    rw [he]
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hu]
    ring
  dsimp only [C]
  simp only [zero_mul, hk, ← Finset.mul_sum, ← star_sum, hsum, star_neg,
    star_div₀, star_one, star_natCast]
  ring
