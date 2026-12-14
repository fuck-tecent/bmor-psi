import Conjectures.Goldbach.FctCube8.P16

/- DyFast -/
section Bundled_DyFast

namespace FctCube8.Tower.Dy

abbrev Mask (k s n : ℕ) : Prop :=
  n &&& (((base^k-1)/(base-1))*(2^s-1)) = n

abbrev FastId (D B C q k j R U t u v : ℕ) : Prop :=
  enc D * (enc q)^4 + enc B * (enc q)^2 + enc C + em base * enc t + 16*enc u =
    base^(2*j)*(enc R)^2 + base^k * enc U + ep base * enc t + 16*enc v ∧
  Mask 64 4 D ∧ Mask 64 4 B ∧ Mask 64 4 C ∧ Mask 12 1 q ∧ Mask 12 1 R ∧
  Mask 64 4 U ∧ Mask 64 4 t ∧ Mask 64 11 u ∧ Mask 64 11 v

abbrev FastLeaf (D B C a q n r k j R U t u v : ℕ) : Prop :=
  k % 2=1 ∧ k<24+2*j ∧ k<48 ∧ r≤64 ∧ q % base^r=0 ∧ U % 2=1 ∧ Gap a n r k ∧
    FastId D B C q k j R U t u v

def Tree.quick (D B C a : ℕ) : Tree → ℕ → ℕ → Bool
  | .tip r k j R U t u v,q,n => decide (FastLeaf D B C a q n r k j R U t u v)
  | .fork x y,q,n =>
    decide (n<64 ∧ q<base^n) && x.quick D B C a q (n+1) && y.quick D B C a (q+base^n) (n+1)

theorem fast_imp
    (bound : ∀ {n k s : ℕ}, k≤64 → s<32 → Mask k s n → wt n ≤ k*(2^s-1))
    {D B C a q n r k j R U t u v : ℕ}
    (h : FastLeaf D B C a q n r k j R U t u v) : LeafCert D B C a q n r k j R U t u v := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,hid,hD,hB,hC,hq,hR,hU,ht,hu,hv⟩ := h
  have m4 := fun {z : ℕ} (hz : Mask 64 4 z) => bound (by decide : 64≤64) (by decide : 4<32) hz
  have m1 := fun {z : ℕ} (hz : Mask 12 1 z) => bound (by decide : 12≤64) (by decide : 1<32) hz
  have m11 := fun {z : ℕ} (hz : Mask 64 11 z) => bound (by decide : 64≤64) (by decide : 11<32) hz
  refine ⟨h1,h2,h3,h4,h5,h6,h7,hid,?_,?_⟩
  · have hq' := m1 hq
    exact lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul (m4 hD) (Nat.pow_le_pow_left hq' 4))
        (Nat.mul_le_mul (m4 hB) (Nat.pow_le_pow_left hq' 2))) (m4 hC))
        (Nat.mul_le_mul_left _ (m4 ht))) (Nat.mul_le_mul_left _ (m11 hu))) (by decide)
  · exact lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left (m1 hR) 2) (m4 hU))
        (Nat.mul_le_mul_left _ (m4 ht))) (Nat.mul_le_mul_left _ (m11 hv))) (by decide)

theorem Tree.quick_imp
    (bound : ∀ {n k s : ℕ}, k≤64 → s<32 → Mask k s n → wt n ≤ k*(2^s-1))
    {T : Tree} {D B C a q n : ℕ} (h : T.quick D B C a q n = true) :
    T.check D B C a q n = true := by
  induction T generalizing q n with
  | tip r k j R U t u v =>
    rw [quick,decide_eq_true_eq] at h
    rw [check,decide_eq_true_eq]
    exact fast_imp bound h
  | fork x y ix iy =>
    rw [quick,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [check,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨h.1.1,ix h.1.2⟩,iy h.2⟩

end FctCube8.Tower.Dy

end Bundled_DyFast
