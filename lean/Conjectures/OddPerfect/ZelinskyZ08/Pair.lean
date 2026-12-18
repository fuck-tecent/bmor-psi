import Conjectures.OddPerfect.ZelinskyZ08.Factors
namespace Zed08

theorem pairProduct {P T d x y : ℕ} (ha : P < T) (h1 : T < (T-P)*x)
    (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (he : P*(x*y) = T*((x-1)*(y-1)) + d) :
    ((T-P)*x-T)*((T-P)*y-T) = P*T-(T-P)*d := by
  have h2 := h1.trans (Nat.mul_lt_mul_of_pos_left hxy (Nat.sub_pos_of_lt ha))
  have heq : ((T-P)*x-T)*((T-P)*y-T) + (T-P)*d = P*T := by
    zify [ha.le,h1.le,h2.le,hx.one_lt.le,hy.one_lt.le] at he ⊢
    linear_combination -((T:ℤ)-P)*he
  omega

def pairB (P T m d c : ℕ) : Bool :=
  let A := T-P
  let N := P*T-A*d
  testFactors N c fun u =>
    if (u+T) % A ≠ 0 then true else
    if u*u ≥ N then true else
    let x := (u+T)/A
    if x ≤ m then true else
    let k := N/u + T
    if k % A ≠ 0 then true else
    let y := k/A
    !(couldPrime x) || !(couldPrime y) || listedB (P*(x*y))

theorem pairB_ok {P T m d c x y : ℕ} (h : pairB P T m d c = true)
    (ha : P < T) (h1 : T < (T-P)*x) (hx : x.Prime) (hy : y.Prime)
    (hm : m < x) (hxy : x < y) (he : P*(x*y) = T*((x-1)*(y-1)) + d) :
    Listed (P*(x*y)) := by
  let A := T-P
  let N := P*T-A*d
  let u := A*x-T
  let v := A*y-T
  have hA : 0 < A := Nat.sub_pos_of_lt ha
  have hN : N = u*v := (pairProduct ha h1 hx hy hxy he).symm
  have hu : 0 < u := Nat.sub_pos_of_lt h1
  have huv : u < v := Nat.sub_lt_sub_right h1.le (Nat.mul_lt_mul_of_pos_left hxy hA)
  have hsq : u*u < N := hN.symm ▸ Nat.mul_lt_mul_of_pos_left huv hu
  have hfst : u+T = A*x := Nat.sub_add_cancel h1.le
  have hsnd : N/u + T = A*y := by
    rw [Nat.div_eq_of_eq_mul_right hu hN]
    exact Nat.sub_add_cancel (h1.le.trans (Nat.mul_le_mul_left A hxy.le))
  unfold pairB at h
  have hf := testFactors_ok h u (show u ∣ N from ⟨v,hN⟩)
  change (if (u+T) % A ≠ 0 then true else if u*u ≥ N then true else
      if (u+T)/A ≤ m then true else if (N/u+T) % A ≠ 0 then true else
      !(couldPrime ((u+T)/A)) || !(couldPrime ((N/u+T)/A)) ||
        listedB (P*(((u+T)/A)*((N/u+T)/A)))) = true at hf
  rw [if_neg (not_not.mpr (Nat.mod_eq_zero_of_dvd (show A ∣ u+T from ⟨x,hfst⟩))),
      if_neg (not_le_of_gt hsq), Nat.div_eq_of_eq_mul_right hA hfst,
      if_neg (not_le_of_gt hm),
      if_neg (not_not.mpr (Nat.mod_eq_zero_of_dvd (show A ∣ N/u+T from ⟨y,hsnd⟩))),
      Nat.div_eq_of_eq_mul_right hA hsnd, couldPrime_ok hx, couldPrime_ok hy] at hf
  exact listedB_ok hf

end Zed08
