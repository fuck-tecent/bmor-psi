import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Value
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Mask

namespace LR
open TF Finset

def cost4 (y : ℕ) (f : ℕ → ℕ) : ℕ :=
  625 - (∑ x ∈ Finset.range 401, f x) +
    (fee f 201 + fee f 134 + fee f 301 + fee f 321 + fee f 67 + fee f 351 + fee f y)

private lemma diffMod (x : ℕ) (s : ZMod 401) :
    Nat.mod (x+401-s.val) 401 = ((x : ZMod 401) - s).val := by
  have hv := s.val_lt
  change (x + 401 - s.val) % 401 = _
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero]

private lemma expand (f : Fin 11 → ℕ) :
    (∑ i, if i ∈ Q then 0 else f i) = f 1 + f 2 + f 3 + f 4 + f 5 + f 7 + f 9 := by
  have aux (g : Fin 11 → ℕ) : (∑ i, g i) =
      g 0+(g 1+(g 2+(g 3+(g 4+(g 5+(g 6+(g 7+(g 8+(g 9+g 10))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
    rfl
  rw [aux]
  simp [Q, add_assoc]

lemma score4 {v : Fin 11 → ZMod 401} {w y : ℕ}
    (hv : (v = v₁ ∧ w = 71 ∧ y = 234) ∨ (v = v₂ ∧ w = 150 ∧ y = 101))
    (s : Fin 11 → ZMod 401) (hs : s 6 = 0)
    (h : 512 ≤ cost4 y (m4 w (s 8).val (s 10).val (s 0).val)) : 51 ≤ score v Q s := by
  let U := Q.biUnion (fun i => arc (v i) (s i))
  let f := m4 w (s 8).val (s 10).val (s 0).val
  have e : v 0 = 1 ∧ v 6 = 7 ∧ v 8 = 9 ∧ v 10 = w := by
    rcases hv with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  have hf : ∀ x : ℕ, f x = if (x:ZMod 401) ∈ U then 1 else 0 := by
    intro x
    simp only [f, m4, U, Q, biUnion_insert, singleton_biUnion, mem_union, arc,
      mem_filter, mem_univ, true_and, e.1,e.2.1,e.2.2.1,e.2.2.2, hs, sub_zero,
      one_mul, diffMod, Nat.cast_mul, Nat.cast_ofNat]
    rw [show Nat.mod (7*x) 401 = (7*(x:ZMod 401)).val by
      change (7*x) % 401 = _
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.val_natCast 401 (7*x)).symm]
    simp only [or_assoc, or_comm, or_left_comm]
  have hi : v 1 * (201:ℕ) = 1 ∧ v 2 * (134:ℕ) = 1 ∧ v 3 * (301:ℕ) = 1 ∧
      v 4 * (321:ℕ) = 1 ∧ v 5 * (67:ℕ) = 1 ∧ v 7 * (351:ℕ) = 1 ∧ v 9 * y = 1 := by
    rcases hv with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  obtain ⟨a,b,c,d,e',g,j⟩ := hi
  change 512 ≤ cost4 y f at h
  unfold cost4 at h
  rw [mem_card hf, min_card hf _ _ a, min_card hf _ _ b, min_card hf _ _ c,
    min_card hf _ _ d, min_card hf _ _ e', min_card hf _ _ g, min_card hf _ _ j] at h
  change 51 ≤ 41 * Q.card - U.card +
    ∑ i, if i ∈ Q then 0 else lo (fun r => (U ∩ arc (v i) r).card)
  rw [show Q.card = 4 by decide, expand (fun i => lo (fun r => (U ∩ arc (v i) r).card))]
  omega

end LR
