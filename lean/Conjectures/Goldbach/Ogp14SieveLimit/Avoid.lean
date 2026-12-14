import Conjectures.Goldbach.Ogp14SieveLimit.Base

open Filter WeierstrassCurve Affine
open scoped Classical
noncomputable section

namespace FiniteLevel

open Polynomial
variable {W : WeierstrassCurve ℤ} {r : ℕ}

lemma avoid_fiber (P : Fin r → (Curve W).Point) (hr : 1 ≤ r)
    (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0)
    (l : ℕ) (hl : l ≠ 0) (T : (Curve W).Point)
    (f g : Polynomial ℤ) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ U : (Curve W).Point, U ≠ 0 ∧ ¬ (aeval (px U) f = 0 ∧ aeval (py U) g = 0) ∧
      T + l • U ≠ 0 := by
  let j : Fin r := ⟨0,hr⟩
  let Q : ℕ → (Curve W).Point := fun n => n • P j
  have hi : Function.Injective Q := by
    intro n m h
    let a : Fin r → ℤ := fun i => if i = j then (n : ℤ) - m else 0
    have e : ∑ i, a i • P i = 0 := by
      rw [Finset.sum_eq_single j]
      · simpa [a, sub_smul, sub_eq_zero] using (show n • P j = m • P j from h)
      · intro i _ hij
        simp [a,hij]
      · simp
    have hnm : (n : ℤ) - m = 0 := by simpa [a] using hind a e j
    exact_mod_cast sub_eq_zero.mp hnm
  have hi' : Function.Injective fun n => T + l • Q n := by
    intro n m e
    have hm : Q (l*n) = Q (l*m) := by
      simpa only [Q, mul_smul] using add_left_cancel e
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl) (hi hm)
  have small : {U : (Curve W).Point | aeval (px U) f = 0 ∧ aeval (py U) g = 0}.Finite := by
    let s := (f.aroots ℚ).toFinset ×ˢ (g.aroots ℚ).toFinset
    refine ((s.finite_toSet.image (fun t => mkPt (Curve W) t.1 t.2)).insert 0).subset ?_
    rintro (_ | ⟨x,y,h⟩) he
    · exact Set.mem_insert _ _
    right
    refine ⟨(x,y), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hf,he.1⟩),
        Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hg,he.2⟩)⟩
    · simp [mkPt,h]
  obtain ⟨n,hn⟩ := (((Set.finite_singleton (0 : (Curve W).Point)).preimage hi.injOn).union
    ((small.preimage hi.injOn).union ((Set.finite_singleton 0).preimage hi'.injOn))).exists_notMem
  exact ⟨Q n,fun h => hn (.inl h), fun h => hn (.inr (.inl h)), fun h => hn (.inr (.inr h))⟩

end FiniteLevel
end
