import Mathlib

namespace Mw

theorem roots (P : Polynomial ℤ) (d N : ℕ) (r : ℝ)
    (hm : P.Monic) (hd : P.natDegree = d) (he : P.eval 1 = N)
    (hr : ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = r) :
    (N : ℝ) ≤ (1+r)^d ∧ ∃ α : Fin d → ℂ, (∀ j, ‖α j‖ = r) ∧
      (N : ℂ) = ∏ j, (1 - α j) := by
  let Q := P.map (algebraMap ℤ ℂ)
  have hQ : Q.Monic := hm.map _
  have hs : Q.Splits := IsAlgClosed.splits Q
  let L := Q.roots.toList
  have hL : d = L.length := by
    rw [show L = Q.roots.toList from rfl, Multiset.length_toList,
      ← hs.natDegree_eq_card_roots]
    exact hd.symm.trans (hm.natDegree_map _).symm
  rw [hL]
  let α : Fin L.length → ℂ := fun j => L[j.val]
  have ha (j : Fin L.length) : ‖α j‖ = r := by
    apply hr
    rw [← Polynomial.eval_map_algebraMap]
    have hj : α j ∈ Q.roots := Multiset.mem_toList.mp (List.getElem_mem j.isLt)
    exact (Polynomial.mem_roots hQ.ne_zero).mp hj
  have hp : (N:ℂ) = ∏ j, (1 - α j) := by
    have hv : Q.eval 1 = (N:ℂ) := by
      have hv' := Polynomial.eval_map_apply (p := P) (f := algebraMap ℤ ℂ) 1
      simpa only [map_one, he, map_natCast] using hv'
    rw [← hv, hs.eval_eq_prod_roots_of_monic hQ, ← Multiset.prod_map_toList]
    exact (Fin.prod_univ_fun_getElem L (fun x => (1:ℂ) - x)).symm
  refine ⟨?_, α, ha, hp⟩
  calc
    (N:ℝ) = ‖(N:ℂ)‖ := (Complex.norm_natCast N).symm
    _ = ∏ j, ‖1 - α j‖ := by rw [hp, norm_prod]
    _ ≤ ∏ _j : Fin L.length, (1+r) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      simpa only [norm_one, ha] using norm_sub_le (1:ℂ) (α j)
    _ = (1+r)^L.length := by simp

end Mw
