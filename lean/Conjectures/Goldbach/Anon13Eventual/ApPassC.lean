import Conjectures.Goldbach.Anon13Eventual.ApPredDefs
import Conjectures.Goldbach.Anon13Eventual.ApAtoms
import Conjectures.Goldbach.Anon13Eventual.ApRange
import Conjectures.Goldbach.Anon13Eventual.ApVec
import Conjectures.Goldbach.Anon13Eventual.ApRel

/-! Tests on finite initial segments and witnesses to a negative value on the phase torus. -/
namespace AP.Q
open Primrec

theorem pr_passC : Primrec₂ passC := by
  unfold passC
  refine Primrec₂.mk (pr_allN (Primrec.succ.comp (snd.comp fst)) (Primrec₂.mk ?_))
  exact pr_nonneg.comp (pr_psum.comp (pair (fst.comp (fst.comp fst)) snd) (snd.comp fst))

theorem sat_passC (e : Env) (m M : ℕ) (a w : Vec) :
    Sat e (passC (m,M) (a,w)) ↔ Pass (arr e m a) (arr e m w) M := by
  simp only [passC, sat_allN, sat_nonneg, ce_psum, Nat.lt_succ_iff, Pass]

theorem pr_failsC : Primrec₂ failsC := by
  unfold failsC
  refine Primrec₂.mk ?_
  have hm : Primrec (fun p : (ℕ × ℕ) × Vec × Vec × Vec => p.1.1) := fst.comp fst
  have ha : Primrec (fun p : (ℕ × ℕ) × Vec × Vec × Vec => p.2.1) := fst.comp snd
  have hu : Primrec (fun p : (ℕ × ℕ) × Vec × Vec × Vec => p.2.2.2) := snd.comp (snd.comp snd)
  refine pr_andC.comp (pr_allN hm (Primrec₂.mk ?_))
    (pr_andC.comp (pr_relC.comp fst (snd.comp snd))
      (pr_notC.comp (pr_nonneg.comp (pr_csum.comp
        (list_map (list_range.comp hm) (Primrec₂.mk ?_))))))
  · exact pr_unitC.comp (pr_getC.comp (hu.comp fst) snd)
  · exact pr_cmul.comp (pr_getC.comp (ha.comp fst) snd) (pr_getC.comp (hu.comp fst) snd)

private theorem ce_dot (e : Env) (m : ℕ) (a u : Vec) :
    ce e (csum ((List.range m).map fun i => cmul (getC a i) (getC u i))) =
      ∑ i, arr e m a i * arr e m u i := by
  simp only [ce_csum, List.map_map, Function.comp_def, ce_cmul]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  rfl

theorem sat_failsC
    (e : Env) (m M : ℕ) (a w u : Vec) :
    Sat e (failsC (m,M) (a,w,u)) ↔ (∀ i, ‖arr e m u i‖ = 1) ∧
      closeRel (arr e m w) (arr e m u) M ∧ ¬ 0 ≤ (∑ i, arr e m a i * arr e m u i).re := by
  simp only [failsC, sat_andC, sat_allFin, sat_unitC, sat_relC, sat_notC, sat_nonneg, ce_dot]
  rfl

end AP.Q
