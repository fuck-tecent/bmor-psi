import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart1

open Polynomial
open scoped BigOperators Classical

namespace HayesSets

noncomputable section

def poly3 (d : ℕ) (c : Fin d → ZMod 3) : Polynomial (ZMod 3) :=
  ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

def monic3 (d : ℕ) (c : Fin d → ZMod 3) : Polynomial (ZMod 3) :=
  X ^ d + poly3 d c

def vecSet3 (d : ℕ) : Finset (Polynomial (ZMod 3)) :=
  Finset.univ.image (poly3 d)

def monicSet3 (d : ℕ) : Finset (Polynomial (ZMod 3)) :=
  Finset.univ.image (monic3 d)

theorem poly3_eq_degreeLTEquiv_symm (d : ℕ) (c : Fin d → ZMod 3) :
    poly3 d c = ((degreeLTEquiv (ZMod 3) d).symm c).val := by
  change (∑ i : Fin d, C (c i) * X ^ (i : ℕ)) =
    ∑ i : Fin d, monomial (i : ℕ) (c i)
  simp only [C_mul_X_pow_eq_monomial]

theorem mem_vecSet3_iff (d : ℕ) (f : Polynomial (ZMod 3)) :
    f ∈ vecSet3 d ↔ f.degree < d := by
  simp only [vecSet3, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    rw [poly3_eq_degreeLTEquiv_symm]
    exact mem_degreeLT.mp ((degreeLTEquiv (ZMod 3) d).symm c).property
  · intro hf
    let f' : degreeLT (ZMod 3) d := ⟨f, mem_degreeLT.mpr hf⟩
    refine ⟨degreeLTEquiv (ZMod 3) d f', ?_⟩
    rw [poly3_eq_degreeLTEquiv_symm]
    exact congrArg Subtype.val ((degreeLTEquiv (ZMod 3) d).symm_apply_apply f')

theorem coe_vecSet3 (d : ℕ) :
    (vecSet3 d : Set (Polynomial (ZMod 3))) = {f | f.degree < (d : WithBot ℕ)} := by
  ext f
  exact mem_vecSet3_iff d f

theorem vecSet3_eq_of_mem_iff (d : ℕ) (s : Finset (Polynomial (ZMod 3)))
    (hs : ∀ f, f ∈ s ↔ f.degree < d) : vecSet3 d = s := by
  ext f
  exact (mem_vecSet3_iff d f).trans (hs f).symm

theorem monic3_eq_equiv_symm (d : ℕ) (c : Fin d → ZMod 3) :
    monic3 d c = (((monicEquivDegreeLT (R := ZMod 3) d).trans
      (degreeLTEquiv (ZMod 3) d).toEquiv).symm c).val := by
  change X ^ d + poly3 d c = X ^ d + ((degreeLTEquiv (ZMod 3) d).symm c).val
  rw [poly3_eq_degreeLTEquiv_symm]

theorem mem_monicSet3_iff (d : ℕ) (f : Polynomial (ZMod 3)) :
    f ∈ monicSet3 d ↔ f.Monic ∧ f.natDegree = d := by
  simp only [monicSet3, Finset.mem_image, Finset.mem_univ, true_and]
  let e := (monicEquivDegreeLT (R := ZMod 3) d).trans
    (degreeLTEquiv (ZMod 3) d).toEquiv
  constructor
  · rintro ⟨c, rfl⟩
    rw [monic3_eq_equiv_symm]
    exact (e.symm c).property
  · intro hf
    refine ⟨e ⟨f, hf⟩, ?_⟩
    rw [monic3_eq_equiv_symm]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨f, hf⟩)

theorem monicSet3_eq (d : ℕ) :
    monicSet3 d = FqMonicThree.TracePolynomial.monicDegreePolys (ZMod 3) d := by
  ext f
  exact (mem_monicSet3_iff d f).trans
    (FqMonicThree.TracePolynomial.mem_monicDegreePolys_iff (ZMod 3) d f).symm


end
end HayesSets
