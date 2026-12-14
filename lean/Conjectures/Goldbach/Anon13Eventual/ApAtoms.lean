import Conjectures.Goldbach.Anon13Eventual.ApQuantDefs
import Conjectures.Goldbach.Anon13Eventual.ApCond
import Conjectures.Goldbach.Anon13Eventual.ApComplex
import Conjectures.Goldbach.Anon13Eventual.ApGet

namespace AP.Q

open Primrec

theorem pr_same : Primrec₂ same := by
  refine Primrec₂.mk ?_
  exact pr_andC.comp
    (pr_atom.comp (pr_madd.comp (fst.comp fst) (pr_mneg.comp (fst.comp snd))) (const 0))
    (pr_atom.comp (pr_madd.comp (snd.comp fst) (pr_mneg.comp (snd.comp snd))) (const 0))

theorem pr_unitC : Primrec unitC :=
  pr_atom.comp (pr_madd.comp pr_norm2 (const (mc (-1)))) (const 0)

theorem pr_lessC : Primrec₂ lessC :=
  pr_atom.comp (pr_madd.comp (pr_mmul.comp snd snd) (pr_mneg.comp (pr_norm2.comp fst)))
    (const 1)

theorem pr_nonneg : Primrec nonneg :=
  pr_notC.comp (pr_atom.comp fst (const (-1)))

theorem pr_posC : Primrec posC :=
  pr_atom.comp Primrec.id (const 1)

theorem pr_injC : Primrec₂ injC := by
  refine Primrec₂.mk ?_
  unfold injC
  refine pr_allC.comp (list_map (list_range.comp fst) (Primrec₂.mk ?_))
  refine pr_allC.comp (list_map (list_range.comp snd) (Primrec₂.mk ?_))
  have hv : Primrec (fun x : ((ℕ × Vec) × ℕ) × ℕ => x.1.1.2) := snd.comp (fst.comp fst)
  exact pr_notC.comp (pr_same.comp (pr_getC.comp hv (snd.comp fst)) (pr_getC.comp hv snd))

private theorem sign_positive (x : ℝ) : sg x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sg, h.ne, h.not_gt]
  · simp [h, sg_zero]
  · simp [sg, h.ne', h]

private theorem sign_nonneg (x : ℝ) : ¬ sg x = -1 ↔ 0 ≤ x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sg, h.ne, h.not_gt, h.not_ge]
  · simp [h, sg_zero]
  · simp [sg, h.ne', h, h.le]

theorem sat_same (e : Env) (p q : CP) : Sat e (same p q) ↔ ce e p = ce e q := by
  simp only [same, sat_andC, sat_atom, sg_eq_zero, ev_madd, ev_mneg,
    ← sub_eq_add_neg, sub_eq_zero, Complex.ext_iff, ce]

theorem sat_unitC (e : Env) (p : CP) : Sat e (unitC p) ↔ ‖ce e p‖ = 1 := by
  rw [unitC, sat_atom, sg_eq_zero, ev_madd, ev_norm2, ev_mc, Int.cast_neg, Int.cast_one,
    ← sub_eq_add_neg, sub_eq_zero]
  simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg (ce e p)) (zero_le_one' ℝ))

theorem sat_lessC (e : Env) (p : CP) (r : MP) (hr : 0 < ev e r) :
    Sat e (lessC p r) ↔ ‖ce e p‖ < ev e r := by
  rw [lessC, sat_atom, sign_positive, ev_madd, ev_mmul, ev_mneg, ev_norm2, ← sq,
    ← sub_eq_add_neg, sub_pos, sq_lt_sq₀ (norm_nonneg _) hr.le]

theorem sat_nonneg (e : Env) (p : CP) : Sat e (nonneg p) ↔ 0 ≤ (ce e p).re := by
  rw [nonneg, sat_notC, sat_atom, sign_nonneg]
  rfl

theorem sat_posC (e : Env) (r : MP) : Sat e (posC r) ↔ 0 < ev e r := by
  rw [posC, sat_atom, sign_positive]

theorem sat_injC (e : Env) (k : ℕ) (v : Vec) :
    Sat e (injC k v) ↔ Function.Injective (arr e k v) := by
  simp only [injC, sat_allC, List.forall_mem_map, List.mem_range, sat_notC, sat_same]
  constructor
  · intro h i j he
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact (h _ j.isLt _ hij he.symm).elim
    · exact Fin.ext hij
    · exact (h _ i.isLt _ hij he).elim
  · intro h i hi j hj he
    have hij := h (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj.trans hi⟩) he
    exact hj.ne' (Fin.val_eq_of_eq hij)

end AP.Q
