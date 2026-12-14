import Conjectures.PlanarJacobian.DegreeWindowReduction.Standard
import Conjectures.PlanarJacobian.DegreeWindowReduction.Embedding
import Mathlib.Algebra.MvPolynomial.Nilpotent

noncomputable section
namespace DegreeWindow
open LaurentAudit MvPolynomial
variable {k : Type*} [Field k]

def switchVar : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

def rotated (P : Plane k) : L k := embed (rename switchVar P)

theorem rotated_support (P : Plane k) :
    (rotated P).coeff.support = P.support.image (fun u => ((u 1 : ℤ), u 0)) := by
  let g : Exp ↪ Index := ⟨includeExp, includeExp_inj⟩
  have hs := Finsupp.support_mapDomain_embedding g (AddMonoidAlgebra.coeff (rename switchVar P))
  rw [Finset.map_eq_image] at hs
  have he : (rotated P).coeff.support = (rename switchVar P).support.image includeExp := hs
  rw [he, support_rename_of_injective switchVar.injective, Finset.image_image]
  apply Finset.image_congr
  intro u _
  change (((Finsupp.mapDomain switchVar u) 0 : ℤ), (Finsupp.mapDomain switchVar u) 1) = _
  have h1 := Finsupp.mapDomain_apply_of_injective switchVar.injective u 1
  have h0 := Finsupp.mapDomain_apply_of_injective switchVar.injective u 0
  rw [show switchVar 1 = 0 by decide] at h1
  rw [show switchVar 0 = 1 by decide] at h0
  rw [h1, h0]

theorem rotated_bracket {P Q : Plane k} (hj : IsUnit (bracket P Q)) :
    ∃ c : k, c ≠ 0 ∧ jac (rotated P) (rotated Q) = AddMonoidAlgebra.single (0,0) c := by
  obtain ⟨a,ha,eq⟩ := isUnit_iff_eq_C_of_isReduced.mp hj
  have dx' (A : Plane k) : pderiv 0 (rename switchVar A) = rename switchVar (pderiv 1 A) := by
    simpa only [show switchVar 1 = 0 by decide] using pderiv_rename switchVar.injective 1 A
  have dy' (A : Plane k) : pderiv 1 (rename switchVar A) = rename switchVar (pderiv 0 A) := by
    simpa only [show switchVar 0 = 1 by decide] using pderiv_rename switchVar.injective 0 A
  have br : bracket (rename switchVar P) (rename switchVar Q) = C (-a) := by
    calc
      _ = -rename switchVar (bracket P Q) := by
        simp only [bracket, dx', dy', map_sub, map_mul, neg_sub]
      _ = _ := by rw [eq, rename_C, map_neg]
  refine ⟨-a,neg_ne_zero.mpr ha.ne_zero,?_⟩
  unfold rotated
  rw [← embed_bracket,br,C_apply,embed_monomial]
  simp [includeExp]

theorem Standard.rotated_second {P Q : Plane k} (s : Standard P Q 8 28) :
    (rotated Q).coeff (84,24) ≠ 0 ∧ ∀ e ∈ (rotated Q).coeff.support, e.2 ≤ 24 := by
  rw [← Finsupp.mem_support_iff, rotated_support]
  constructor
  · obtain ⟨u,hu,hx,hy⟩ := s.rightTop
    exact Finset.mem_image.mpr ⟨u,hu,by simp [hx,hy]⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
    exact (s.right u hu).1

end DegreeWindow
