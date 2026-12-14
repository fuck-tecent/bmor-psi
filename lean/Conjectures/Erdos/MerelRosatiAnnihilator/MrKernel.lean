import Mathlib

/-!
The integer degree polynomial kills every point of the finite étale kernel.
This uses only the group law, the degree count, and Lagrange's theorem.
-/

namespace MrBridge

variable {A : Type*} [AddCommGroup A]

theorem kernel_killed (T : A →+ A) (P : Polynomial ℤ) (n r : ℕ)
    (hc : Set.encard {x : A | n • x - T x = 0} = (r : ENat))
    (he : P.eval (n : ℤ) = r)
    {x : A} (hx : n • x - T x = 0) :
    (∑ i ∈ P.support, P.coeff i • (T^[i] x)) = 0 := by
  let D : A →+ A := n • AddMonoidHom.id A - T
  have hcard : Nat.card D.ker = r := by
    change Nat.card ↥{z : A | n • z - T z = 0} = r
    rw [Nat.card_coe_set_eq, Set.ncard_def, hc, ENat.toNat_natCast]
  let t : D.ker := ⟨x, hx⟩
  have hz : r • x = 0 := by
    have ht := addOrderOf_dvd_natCard t
    rw [hcard, addOrderOf_dvd_iff_nsmul_eq_zero] at ht
    exact congrArg (fun u : D.ker => (u : A)) ht
  have hp (i : ℕ) : T^[i] x = (n : ℤ)^i • x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_zsmul, ← sub_eq_zero.mp hx,
        pow_succ, mul_smul, natCast_zsmul]
  calc
    _ = P.eval (n : ℤ) • x := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [hp, mul_smul]
    _ = 0 := by rw [he, natCast_zsmul, hz]

theorem fiber_const (T : A →+ A) (P : Polynomial ℤ) (n r : ℕ)
    (hc : Set.encard {x : A | n • x - T x = 0} = (r : ENat))
    (he : P.eval (n : ℤ) = r)
    {x y : A} (h : n • x - T x = n • y - T y) :
    (∑ i ∈ P.support, P.coeff i • (T^[i] x)) =
      ∑ i ∈ P.support, P.coeff i • (T^[i] y) := by
  have hd : n • (x-y) - T (x-y) = 0 := by
    rw [smul_sub, map_sub]
    abel_nf at h ⊢
    linear_combination (norm := abel) h
  have hp (i : ℕ) : T^[i] (x-y) = T^[i] x - T^[i] y := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, map_sub]
  have hz := kernel_killed T P n r hc he hd
  simp only [hp, smul_sub, Finset.sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

end MrBridge
