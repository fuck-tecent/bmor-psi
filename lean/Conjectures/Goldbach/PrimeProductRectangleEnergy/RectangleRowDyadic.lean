import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleDyadic

namespace RectangleRowDyadic
open Finset

structure Certificate {I : Type*} (S : Finset I) (w v : I → ℕ) (R Q : ℕ) where
  keys : Finset I
  nonempty : keys.Nonempty
  inside : keys ⊆ S
  k : ℕ
  m : ℕ
  hk : 0 < k
  hm : 0 < m
  per_key : ∀ i ∈ keys, k ≤ w i ∧ w i < 2*k ∧ m ≤ v i ∧ v i < 2*m
  capture : (∑ i∈S,w i*v i) ≤ 
    4*(Nat.log 2 R+1)*(Nat.log 2 Q+1)*keys.card*k*m

theorem two_weights {I : Type*} (S : Finset I) (w v : I → ℕ) (R Q : ℕ)
    (hR : ∀ i∈S,w i ≤ R) (hQ : ∀ i∈S,v i ≤ Q)
    (hpos : 0 < ∑ i∈S,w i*v i) : Nonempty (Certificate S w v R Q) := by
  obtain ⟨j,hj,hjS,hsj⟩ := RectangleDyadic.capture S w (fun i => w i*v i) R hR
    (fun i _ hi => by simp [hi]) hpos
  let T := RectangleDyadic.layer S w j
  have ht : T ⊆ S := fun _ hi => (RectangleDyadic.layer_bounds hi).1
  have hposT : 0 < ∑ i∈T,w i*v i := by
    by_contra! h
    have hzero := Nat.eq_zero_of_le_zero h
    rw [show (∑ i∈RectangleDyadic.layer S w j,w i*v i)=0 from hzero,mul_zero] at hsj
    exact (not_lt_of_ge hsj) hpos
  obtain ⟨l,hl,hlT,hsl⟩ := RectangleDyadic.capture T v (fun i => w i*v i) Q
    (fun i hi => hQ i (ht hi)) (fun i _ hi => by simp [hi]) hposT
  let U := RectangleDyadic.layer T v l
  let k := (2:ℕ)^j
  let m := (2:ℕ)^l
  have hU (i : I) (hi : i∈U) :
      i∈S ∧ k ≤ w i ∧ w i < 2*k ∧ m ≤ v i ∧ v i < 2*m := by
    obtain ⟨hiT,hm,hv⟩ := RectangleDyadic.layer_bounds hi
    obtain ⟨hiS,hk,hw⟩ := RectangleDyadic.layer_bounds hiT
    exact ⟨hiS,hk,hw,hm,hv⟩
  refine ⟨⟨U,hlT,(fun i hi => (hU i hi).1),k,m,by positivity,by positivity,
    (fun i hi => (hU i hi).2),?_⟩⟩
  calc
    _ ≤ (Nat.log 2 R+1)*(∑ i∈T,w i*v i) := hsj
    _ ≤ (Nat.log 2 R+1)*((Nat.log 2 Q+1)*(∑ i∈U,w i*v i)) := Nat.mul_le_mul_left _ hsl
    _ ≤ (Nat.log 2 R+1)*((Nat.log 2 Q+1)*(U.card*((2*k)*(2*m)))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ i∈U,(2*k)*(2*m) := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨_,_,hwi,_,hvi⟩ := hU i hi
          exact Nat.mul_le_mul hwi.le hvi.le
        _ = _ := by simp
    _ = _ := by ring

theorem Certificate.cube_budget {I : Type*} {S : Finset I} {w v : I → ℕ} {R Q : ℕ}
    (c : Certificate S w v R Q) : c.keys.card*c.k^3 ≤ ∑ i∈S,(w i)^3 := by
  calc
    _ = ∑ _i∈c.keys,c.k^3 := by simp
    _ ≤ ∑ i∈c.keys,(w i)^3 := by
      exact Finset.sum_le_sum fun i hi => Nat.pow_le_pow_left (c.per_key i hi).1 3
    _ ≤ _ := Finset.sum_le_sum_of_subset c.inside

theorem Certificate.edge_budget {I : Type*} {S : Finset I} {w v : I → ℕ} {R Q : ℕ}
    (c : Certificate S w v R Q) : c.keys.card*c.m ≤ ∑ i∈c.keys,v i := by
  calc
    _ = ∑ _i∈c.keys,c.m := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => (c.per_key i hi).2.2.1

end RectangleRowDyadic
