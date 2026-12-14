import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSite

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {r t n : ℤ} {P Q : L k} {d : ℕ} {α : k} {f : k[X]}

private theorem translate_below {x : ℤ} {i j : ℕ} (lt : r*n < t) (le : j ≤ i)
    (hi : wt r t (x+ -n*((i:ℤ)-j),i) ≤ d) :
    wt r t (x,j) ≤ d ∧ (wt r t (x,j)=d → j=i) := by
  have e : wt r t (x+ -n*((i:ℤ)-j),i) =
      wt r t (x,j)+(t-r*n)*((i:ℤ)-j) := by unfold wt; ring
  rw [e] at hi
  rcases le.eq_or_lt with h | h
  · subst j
    simpa using hi
  · have := mul_pos (sub_pos.mpr lt) (show 0 < (i:ℤ)-j by omega)
    omega

private theorem RowAt.translate_coeff (row : RowAt r t P d f)
    (lt : r*n < t) (tr : Shift (-n) α P Q) {x : ℤ} {j : ℕ} (hw : wt r t (x,j)=d) :
    Q.coeff (x,j) = P.coeff (x,j) := by
  have max (i : ℕ) (hi : (x+ -n*((i:ℤ)-j),i) ∈ P.coeff.support) : i ≤ j := by
    by_contra! bad
    exact bad.ne ((translate_below lt bad.le (row.cap _ hi)).2 hw)
  by_cases hz : P.coeff (x,j) = 0
  · rw [hz]
    by_contra hn
    obtain ⟨i,le,mem⟩ := tr.source (Finsupp.mem_support_iff.mpr hn)
    obtain rfl := le_antisymm le (max _ mem)
    simp [Finsupp.mem_support_iff,hz] at mem
  let w := -n*(j:ℤ)-x
  have eq : -n*(j:ℤ)-w = x := by unfold w; ring
  rw [← eq] at hz ⊢
  apply tr.high hz
  intro i hi
  apply max
  rw [show x+ -n*((i:ℤ)-j) = -n*i-w by unfold w; ring]
  exact hi

/-- A translation strictly below the current supporting direction
preserves the entire row, including its root multiplicities. -/
theorem RowAt.translate_below (row : RowAt r t P d f)
    (hr : r ≠ 0) (lt : r*n < t) (tr : Shift (-n) α P Q) :
    RowAt r t Q d f := by
  refine ⟨?_,?_,row.nz⟩
  · rintro ⟨x,j⟩ hj
    obtain ⟨i,le,hi⟩ := tr.source hj
    exact (DegreeWindow.translate_below lt le (row.cap _ hi)).1
  · rw [← row.row]
    ext j
    by_cases h : ∃ x : ℤ, r*x+t*j=d
    · obtain ⟨x,hx⟩ := h
      have hw : wt r t (x,j) = d := hx
      rw [topRow_coeff hr hw, topRow_coeff hr hw]
      exact row.translate_coeff lt tr hw
    · have z (F : L k) : (topRow r t d F).coeff j = 0 := by
        by_contra hn
        exact h (topRow_grid _ _ _ F j (mem_support_iff.mpr hn))
      rw [z,z]

namespace Chain
variable {s : State}

theorem Site.translate (h : Site s P Q)
    (below : (n+1)*s.y < s.ell*((s.y:ℤ)-s.x)) (α : k) :
    Site s (shiftMap (-n) α P) (shiftMap (-n) α Q) := by
  obtain ⟨c,hc,hj⟩ := h.pair
  obtain ⟨r,t,p,T,B,E,hr,hp,tot,point,dir,pRow,qRow,b,e,o⟩ := h.prior
  have lt : r*n < t := by
    have z := mul_lt_mul_of_pos_left below hr
    rw [← mul_assoc r (s.ell:ℤ), ← dir, ← mul_assoc] at z
    have w := lt_of_mul_lt_mul_right z (show 0 ≤ (s.y:ℤ) by omega)
    rw [mul_add, mul_one] at w
    omega
  refine ⟨h.ell,h.height,h.above,h.slope,⟨c,hc,?_⟩,r,t,p,T,B,E,hr,hp,tot,point,dir,
    pRow.translate_below hr.ne' lt (shiftMap_spec α P),
    qRow.translate_below hr.ne' lt (shiftMap_spec α Q),b,e,o⟩
  rw [shiftMap_jac, hj, shiftMap_constant]

end Chain
end DegreeWindow
