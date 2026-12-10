import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorReindex

open Finset KcShiftTII

namespace KcShiftTuple

/-- Transfer a sum weighted by G back to the original two finite sets. -/
theorem cofactor_weights {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (D S : Finset ℕ)
    (h c : ℕ → ℂ) (hD : D ⊆ Aset x N k lam) (ha : ∀ a ∈ D, 0 < a)
    (hq : ∀ q ∈ S, 0 < q) (hc : ∀ q ∉ S, c q = 0) (I : Finset ℕ)
    (hI : ∀ a ∈ D, ∀ q ∈ S, let v := (a : ℤ)*q+N; 0 ≤ v ∧ v.toNat ∈ I)
    (W : ℕ → ℂ) :
    ∑ n ∈ I, W n * Gh x N k lam (fun a => if a ∈ D then h a else 0) c ((n : ℤ)-N) =
    (1/(Vmass x N k lam : ℂ)) * ∑ q ∈ S, ∑ a ∈ D,
      h a*c q*W (((a : ℤ)*q+N).toNat) := by
  classical
  let v := fun a q : ℕ => (a : ℤ)*q+N
  simp_rw [cofactor_fiber D S h c hD ha hq hc]
  rw [show (∑ n ∈ I, W n * ((1 / (Vmass x N k lam : ℂ))* _)) =
    (1 / (Vmass x N k lam : ℂ)) * ∑ n ∈ I, W n * ∑ a ∈ D, ∑ q ∈ S,
      (if (n:ℤ) = v a q then h a*c q else 0) by
        rw [mul_sum]; apply sum_congr rfl; intro n _; dsimp [v]; ring]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a had
  rw [sum_comm]
  apply sum_congr rfl
  intro q hqs
  have hi := hI a had q hqs
  have he (n : ℕ) : (n : ℤ) = v a q ↔ n=(v a q).toNat := by
    rw [← Int.natCast_inj,Int.toNat_of_nonneg hi.1]
  simp only [he,mul_ite,mul_zero,sum_ite_eq']
  rw [ite_eq_left (show (v a q).toNat ∈ I from hi.2)]
  dsimp [v]; ring

/-- Equation (10.2) transfers to the support of the convolution for arbitrary
multiplier and cofactor weights. -/
theorem cofactor_support {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (D S : Finset ℕ)
    (h c : ℕ → ℂ) (hD : D ⊆ Aset x N k lam) (ha : ∀ a ∈ D, 0 < a)
    (hq : ∀ q ∈ S, 0 < q) (hc : ∀ q ∉ S, c q = 0)
    (hs : ∀ a ∈ D, ∀ q ∈ S, 4*x^(3/4:ℝ) ≤ (a : ℝ)*q+N ∧ (a : ℝ)*q+N ≤ x)
    (n : ℕ) (hn : Gh x N k lam (fun a => if a ∈ D then h a else 0) c ((n : ℤ)-N) ≠ 0) :
    4*x^(3/4:ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ x := by
  by_contra hb
  apply hn
  rw [cofactor_fiber D S h c hD ha hq hc,sum_eq_zero,mul_zero]
  intro a had
  apply sum_eq_zero
  intro q hqs
  refine ite_eq_right (fun h' => hb ?_)
  have he : (n : ℝ) = (a : ℝ)*q+N := by exact_mod_cast h'
  simpa only [he] using hs a had q hqs

end KcShiftTuple
