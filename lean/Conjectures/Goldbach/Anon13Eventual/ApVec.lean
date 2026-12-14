import Conjectures.Goldbach.Anon13Eventual.ApGet
import Conjectures.Goldbach.Anon13Eventual.ApDefs
import Conjectures.Goldbach.Anon13Eventual.ApComplex

namespace AP.Q

open Primrec

theorem pr_vars : Primrec₂ vars := by
  unfold vars
  refine Primrec₂.mk (list_map (list_range.comp snd) (Primrec₂.mk ?_))
  exact pr_cv.comp (nat_add.comp (fst.comp fst) snd)

theorem pr_csum : Primrec csum :=
  list_foldr (h := fun (_ : Vec) (t : CP × CP) => cadd t.1 t.2)
    Primrec.id (const (cc 0)) (pr_cadd.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

theorem pr_cprod : Primrec cprod :=
  list_foldr (h := fun (_ : Vec) (t : CP × CP) => cmul t.1 t.2)
    Primrec.id (const (cc 1)) (pr_cmul.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

theorem pr_psum : Primrec₂ psum := by
  unfold psum
  refine Primrec₂.mk (pr_csum.comp (list_map (list_range.comp (fst.comp fst)) (Primrec₂.mk ?_)))
  exact pr_cmul.comp (pr_getC.comp (fst.comp (snd.comp fst)) snd)
    (pr_cpow.comp (pr_getC.comp (snd.comp (snd.comp fst)) snd) (snd.comp (fst.comp fst)))

theorem arr_vars (e : Env) (i n : ℕ) : arr e n (vars i n) = readV e i n := by
  funext j
  unfold arr vars getC readV
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range, ce_cv]

theorem ce_csum (e : Env) (l : Vec) : ce e (csum l) = (l.map (ce e)).sum := by
  induction l with
  | nil => simp [csum, ce_cc]
  | cons p l ih =>
    change ce e (cadd p (csum l)) = _
    rw [ce_cadd, ih, List.map_cons, List.sum_cons]

theorem ce_cprod (e : Env) (l : Vec) : ce e (cprod l) = (l.map (ce e)).prod := by
  induction l with
  | nil => simp [cprod, ce_cc]
  | cons p l ih =>
    change ce e (cmul p (cprod l)) = _
    rw [ce_cmul, ih, List.map_cons, List.prod_cons]

theorem ce_psum (e : Env) (k n : ℕ) (a z : Vec) :
    ce e (psum (k,n) (a,z)) = powerSum (arr e k a) (arr e k z) n := by
  simp only [psum, ce_csum, List.map_map, Function.comp_def, ce_cmul, ce_cpow]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  rfl

end AP.Q
