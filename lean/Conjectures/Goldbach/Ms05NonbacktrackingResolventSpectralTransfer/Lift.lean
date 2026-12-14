import Mathlib
import Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer.Blocks
import Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer.Path

namespace Sesame7.Bass
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Matrix

variable {N D : ℕ}

def NB (A : Fin D → M N) : Matrix (Fin D × Fin N) (Fin D × Fin N) ℂ :=
  fun a b => if a.1 ≠ b.1 then A b.1 a.2 b.2 else 0
def pack (z : Fin D → V N) (a : Fin D × Fin N) : ℂ := z a.1 a.2

lemma applyNB (A : Fin D → M N) (z : Fin D → V N)
    (i : Fin D) (j : Fin N) :
    (NB A *ᵥ pack z) (i,j) = (∑ d, A d *ᵥ z d) j - (A i *ᵥ z i) j := by
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type, Finset.sum_apply]
  let f := fun d => (A d *ᵥ z d) j
  have e : f i = ∑ d, if i = d then f d else 0 := by simp
  change _ = (∑ d, f d) - f i
  rw [e, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : i = d
  · subst d
    simp [row,NB]
  · simp [row,NB,pack,h,f,mulVec_apply,dotProduct]

lemma unitP {A : Fin D → M N} {u : ℝ} (hs : ∀ d, half (A d) u)
    (hnb : ∀ z, (u:ℂ) • (NB A *ᵥ z) = z → z = 0) :
    IsUnit (P A u) := by
  apply unit_of_null
  intro x hx
  let z := fun i => (H (A i) u)⁻¹ *ᵥ x
  have he (i) : (u:ℂ) • (A i *ᵥ z i) = L (A i) u *ᵥ x := (L_eq (hs i) x).symm
  rw [P,sub_mulVec,one_mulVec,sum_mulVec,sub_eq_zero] at hx
  have sm : (u:ℂ) • (∑ i, A i *ᵥ z i) = x := by
    rw [Finset.smul_sum]
    exact (sum_congr rfl fun i _ => he i).trans hx.symm
  have ne : (u:ℂ) • (NB A *ᵥ pack z) = pack z := by
    funext ⟨i,j⟩
    have hj : (u:ℂ) • ((∑ d, A d *ᵥ z d) - A i *ᵥ z i) = z i := by
      rw [smul_sub,sm,he,L,sub_mulVec,one_mulVec,sub_sub_cancel]
    rw [Pi.smul_apply,applyNB]
    exact congrFun hj j
  have hz := hnb _ ne
  have van (i : Fin D) : z i = 0 := funext fun j => congrFun hz (i,j)
  rw [← sm]
  simp [van]

lemma positive {m : ℝ} {A : Fin D → M N} (hm : 0 < m)
    (hh : ∀ i, (A i).IsHermitian)
    (ha : ∀ i x, q (A i *ᵥ x) ≤ m^2 * q x)
    (hnb : ∀ (t : ℝ) (z : Fin D × Fin N → ℂ),
      |t| ≤ 1 / (2*m) → (t:ℂ) • (NB A *ᵥ z) = z → z = 0)
    (u : ℝ) (hu : |u| ≤ 1/(2*m)) :
    (P A u).PosSemidef := by
  have h0 : |(0:ℝ)| ≤ 1/(2*m) := by rw [abs_zero]; positivity
  let T := Set.Icc (-(1/(2*m))) (1/(2*m))
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine along (fun t : T => P A t.val) (continuousP hm ha) (fun _ => hermitianP hh _)
    ?_ ⟨0,abs_le.mp h0⟩ (base A) ⟨u,abs_le.mp hu⟩
  intro t
  have b := abs_le.mpr t.property
  exact unitP (fun d => half_of_bound hm b (ha d)) (fun z => hnb _ z b)

end
end Sesame7.Bass
