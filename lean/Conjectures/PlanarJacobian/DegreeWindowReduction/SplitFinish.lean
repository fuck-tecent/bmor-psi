import Conjectures.PlanarJacobian.DegreeWindowReduction.SplitGap
import Conjectures.PlanarJacobian.DegreeWindowReduction.SplitTransfer
import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstTouch
import Conjectures.PlanarJacobian.DegreeWindowReduction.ShiftBounds

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] {P Q : L k} {f : k[X]} {x y c β : k}

theorem Line.order_mem {N r : ℤ} (h : Line N P (-r) f) (hf : f ≠ 0) (β : k) :
    (N*(f.rootMultiplicity β:ℤ)+r,f.rootMultiplicity β) ∈
      (shiftMap N β P).coeff.support := by
  have row := (shiftMap_spec β P).row h
  have nz : f.comp (X+C β) ≠ 0 := by rwa [Ne, comp_X_add_C_eq_zero_iff]
  have ord : (f.comp (X+C β)).rootMultiplicity 0 = f.rootMultiplicity β := by
    simpa using rootMultiplicity_comp_C_mul_X_add_C f 1 β 0 isUnit_one
  have mem := row_ord_mem nz
  rw [ord,mem_support_iff] at mem
  apply Finsupp.mem_support_iff.mpr
  rw [← sub_neg_eq_add, row]
  exact mem

theorem simple_of_cap {N : ℤ} (cap : capped 2 (-7) 0 (shiftMap N β P)) :
    SimpleRows N P β := by
  intro r _ p line nz
  have h := cap _ (line.order_mem nz β)
  dsimp only [wt] at h
  linear_combination h

variable [IsAlgClosed k]

theorem split_rows (hp : RowAt 1 (-3) P 8 f) (hc : c ≠ 0)
    (hj : jac P Q = single (0,0) c) (deg : f.natDegree = 16)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (ne : x ≠ y)
    (mult : ∀ z, 8 ∣ f.rootMultiplicity z) : ∃ β, SplitRows P 2 β := by
  have ord (z : k) (hz : f.IsRoot z) : f.rootMultiplicity z = 8 := by
    have lo := (rootMultiplicity_pos hp.nz).mpr hz
    have hi := root_lt_of_two hp.nz hx hy ne z
    have := mult z
    omega
  obtain ⟨β,hβ,transfer⟩ := negative_next_factor hp hc hj hx hy ne ord
  have corner := AtCorner.shift (x := 32) (b := 8) (n := 3) hp (by decide) (ord β hβ)
  obtain ⟨γ,hγ,dist⟩ : ∃ γ, f.IsRoot γ ∧ γ ≠ β := by
    by_cases h : x = β
    · exact ⟨y,hy,by rw [← h]; exact ne.symm⟩
    exact ⟨x,hx,h⟩
  have shape := split_factors (split_roots (ord β hβ).ge (ord γ hγ).ge dist.symm deg)
  refine ⟨β,?_,f.leadingCoeff,γ,leadingCoeff_ne_zero.mpr hp.nz,dist,?_⟩
  · rcases corner.touch (R := 1) (T := -4) (by decide) (by decide) with
        done | ⟨r,s,pos,late,angle,cap,degree,low⟩
    · intro w _ p line nz
      have mem := line.order_mem nz β
      have l := done _ mem
      have h := corner.cap _ mem
      dsimp only [wt] at l h
      omega
    · let p := (r*32+s*8).toNat
      have pw : r*32+s*((8:ℕ):ℤ) = (p:ℤ) := by unfold p; omega
      have pp : 0 < p := by omega
      have eq : 8*(4*r+s) = p := by omega
      rw [pw] at cap degree low
      have row : RowAt r s (shiftMap 3 β P) p (topRow r s p (shiftMap 3 β P)) :=
        ⟨cap,rfl,ne_zero_of_natDegree_gt (by rw [degree]; decide : 0 <
          (topRow r s p (shiftMap 3 β P)).natDegree)⟩
      have jacShift : jac (shiftMap 3 β P) (shiftMap 3 β Q) = single (0,0) c := by
        rw [shiftMap_jac,hj,shiftMap_constant]
      exact (split_forbidden hc jacShift pos late pp eq row degree low
        (transfer r s p _ pos late pp eq row degree)).elim
  · intro j
    have eq : wt 1 (-3) (3*(j:ℤ)- -(4*((2:ℕ):ℤ)),j) = ((8:ℕ):ℤ) := by
      dsimp only [wt]
      omega
    rw [← topRow_coeff (by decide : (1:ℤ) ≠ 0) eq, hp.row]
    exact congrArg (fun g : k[X] => g.coeff j) shape

end DegreeWindow
