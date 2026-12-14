import Conjectures.PlanarJacobian.DegreeWindowReduction.Endpoints
import Conjectures.PlanarJacobian.DegreeWindowReduction.Regions
import Conjectures.PlanarJacobian.DegreeWindowReduction.Transfer

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k]

/-- Support data immediately after the shear of order four.
The pole at (-1,0) of the second polynomial is allowed. -/
structure LastFace (F : L k) (d : ℕ) (split : Bool) : Prop where
  lower : limit F d
  upper : ∀ e ∈ F.coeff.support, -e.1 + 4 * (e.2 : ℤ) ≤ 4 * d
  side : ∀ e ∈ F.coeff.support, if split then
    e.1 ≤ 4 * (e.2 : ℤ) ∧ e.1 - 3 * (e.2 : ℤ) ≤ 4 * d
    else 2 * e.1 ≤ 7 * (e.2 : ℤ)
  start : F.coeff (24 * d, 7 * d) ≠ 0
  finish : F.coeff (28 * d, 8 * d) ≠ 0
  extra : split = true → F.coeff (16 * d, 4 * d) ≠ 0

def setOrigin (F : L k) : L k :=
  F + single (0,0) (1 - F.coeff (0,0))

theorem origin_zero (F : L k) : (setOrigin F).coeff (0,0) ≠ 0 := by
  simp [setOrigin]

theorem origin_other (F : L k) (e : Index) (h : e ≠ (0,0)) :
    (setOrigin F).coeff e = F.coeff e := by
  simp [setOrigin, Finsupp.single_apply, Ne.symm h]

theorem origin_bracket (F G : L k) :
    jac (setOrigin F) (setOrigin G) = jac F G := by
  simp only [jac, setOrigin, dx_add, dy_add, dx_single, dy_single]
  simp

theorem origin_support {F : L k} {e : Index} (he : e ∈ (setOrigin F).coeff.support) :
    e = (0,0) ∨ e ∈ F.coeff.support := by
  by_cases h : e = (0,0)
  · exact Or.inl h
  · exact Or.inr (Finsupp.mem_support_iff.mpr
      ((origin_other F e h) ▸ Finsupp.mem_support_iff.mp he : F.coeff e ≠ 0))

theorem shear_support {F G : L k} {a : k} {e : Index}
    (he : e ∈ (G + a • F).coeff.support) : e ∈ G.coeff.support ∨ e ∈ F.coeff.support := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp he
  simp [Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp h.2]

theorem shear_vertex {F G : L k} {a : k} {e : Index}
    (hne : G.coeff e ≠ 0) (hout : e ∉ F.coeff.support) :
    (G + a • F).coeff e ≠ 0 := by
  simpa [Finsupp.notMem_support_iff.mp hout] using hne

theorem preserve_second {F G : L k} {split : Bool}
    (p : LastFace F 2 split) (q : LastFace G 3 split) (a : k)
    (hl : limit (G + a • F) 3) : LastFace (G + a • F) 3 split where
  lower := hl
  upper := by
    intro e he
    rcases shear_support he with h | h
    · exact q.upper _ h
    · exact (p.upper _ h).trans (by decide)
  side := by
    intro e he
    rcases shear_support he with h | h
    · exact q.side _ h
    · have h' := p.side _ h
      cases split <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h' ⊢ <;> omega
  start := by
    apply shear_vertex q.start
    intro h
    have := p.upper _ h
    norm_num at this
  finish := by
    apply shear_vertex q.finish
    intro h
    have := p.upper _ h
    norm_num at this
  extra := by
    intro hs
    apply shear_vertex (q.extra hs)
    intro h
    have := p.side _ h
    norm_num [hs] at this

private theorem chart_left {F : L k} {split : Bool} (p : LastFace F 2 split)
    (hp : F.coeff (-1,0) ≠ 0) :
    Chart (setOrigin F) (if split then pLong else pShort) := by
  constructor
  · intro e he
    rcases origin_support he with rfl | h
    · exact subset_convexHull ℚ _ ⟨(0,0), by cases split <;> decide, rfl⟩
    · have side := p.side _ h
      cases split
      · exact regionP₂ (p.lower _ h) (p.upper _ h) (by simpa using side)
      · simp only [ite_true] at side
        exact regionP₁ (p.lower _ h) (p.upper _ h) side.1 side.2
  · intro e he
    have start : F.coeff (48,14) ≠ 0 := p.start
    have finish : F.coeff (56,16) ≠ 0 := p.finish
    cases split
    · simp only [Bool.false_eq_true, ite_false, pShort, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact origin_zero F
      all_goals rw [origin_other _ _ (by decide)]; assumption
    · have extra : F.coeff (32,8) ≠ 0 := p.extra rfl
      simp only [ite_true, pLong, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact origin_zero F
      all_goals rw [origin_other _ _ (by decide)]; assumption

private theorem chart_right {G : L k} {split : Bool} (q : LastFace G 3 split)
    (hq : G.coeff (2,1) ≠ 0)
    (bound : ∀ e ∈ G.coeff.support, 2 * (e.2 : ℤ) ≤ e.1) :
    Chart (setOrigin G) (if split then qLong else qShort) := by
  constructor
  · intro e he
    rcases origin_support he with rfl | h
    · exact subset_convexHull ℚ _ ⟨(0,0), by cases split <;> decide, rfl⟩
    · have side := q.side _ h
      cases split
      · exact regionQ₂ (bound _ h) (q.lower _ h) (q.upper _ h) (by simpa using side)
      · simp only [ite_true] at side
        exact regionQ₁ (bound _ h) (q.lower _ h) (q.upper _ h) side.1 side.2
  · intro e he
    have start : G.coeff (72,21) ≠ 0 := q.start
    have finish : G.coeff (84,24) ≠ 0 := q.finish
    cases split
    · simp only [Bool.false_eq_true, ite_false, qShort, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact origin_zero G
      all_goals rw [origin_other _ _ (by decide)]; assumption
    · have extra : G.coeff (48,12) ≠ 0 := q.extra rfl
      simp only [ite_true, qLong, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact origin_zero G
      all_goals rw [origin_other _ _ (by decide)]; assumption

theorem cover {F G : L k} {split : Bool} {c : k} (hc : c ≠ 0)
    (hj : jac F G = single (0,0) c) (p : LastFace F 2 split) (q : LastFace G 3 split) :
    Output k := by
  have hn : (jac F G).coeff (0,0) ≠ 0 := by simp [hj, hc]
  have hp := (forced_endpoints p.lower q.lower hn).1
  obtain ⟨a, hdet, hq, he⟩ := shear_at_pole p.lower q.lower hn
  have q' := preserve_second p q a (fun e h => (he e h).2)
  have left := chart_left p hp
  have right := chart_right q' hq (fun e h => (he e h).1)
  apply from_chart_pair
  refine ⟨setOrigin F, setOrigin (G + a • F), c, hc, ?_, ?_⟩
  · rw [origin_bracket, hdet, hj]
  · cases split
    · exact Or.inr ⟨left, right⟩
    · exact Or.inl ⟨left, right⟩

end DegreeWindow
