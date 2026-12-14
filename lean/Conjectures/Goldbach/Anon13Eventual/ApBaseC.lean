import Conjectures.Goldbach.Anon13Eventual.ApAtoms
import Conjectures.Goldbach.Anon13Eventual.ApRange
import Conjectures.Goldbach.Anon13Eventual.ApVec

namespace AP.Q

open Primrec

theorem pr_charC : Primrec₂ charC := by
  unfold charC
  refine Primrec₂.mk (pr_same.comp (pr_cpow.comp snd (list_length.comp fst))
    (pr_csum.comp (list_map (list_range.comp (list_length.comp fst)) (Primrec₂.mk ?_))))
  exact pr_cmul.comp (pr_cc.comp (pr_getZ.comp (fst.comp fst) snd))
    (pr_cpow.comp (snd.comp fst) snd)

theorem pr_baseC : Primrec₂ baseC := by
  have hlen : Primrec (fun x : (List ℤ × List ℤ) × Vec × Vec => x.1.1.length) :=
    list_length.comp (fst.comp fst)
  unfold baseC
  refine Primrec₂.mk (pr_andC.comp
    (pr_andC.comp (pr_injC.comp hlen (snd.comp snd)) (pr_allN hlen (Primrec₂.mk ?_)))
    (pr_allN hlen (Primrec₂.mk ?_)))
  · exact pr_charC.comp (fst.comp (fst.comp fst)) (pr_getC.comp (snd.comp (snd.comp fst)) snd)
  · exact pr_same.comp (pr_psum.comp (pair (hlen.comp fst) snd) (snd.comp fst))
      (pr_cc.comp (pr_getZ.comp (snd.comp (fst.comp fst)) snd))

theorem sat_charC (e : Env) (c : List ℤ) (p : CP) :
    Sat e (charC c p) ↔ Polynomial.aeval (ce e p) (charP c) = 0 := by
  simp only [charC, sat_same, ce_cpow, ce_csum, List.map_map, Function.comp_def,
    ce_cmul, ce_cc]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp [charP, sub_eq_zero]

theorem sat_baseC (e : Env) (c v : List ℤ) (a z : Vec) :
    Sat e (baseC (c,v) (a,z)) ↔ Base c v (arr e c.length a) (arr e c.length z) := by
  rw [baseC, sat_andC, sat_andC, sat_injC, sat_allFin, sat_allN]
  simp only [sat_charC, sat_same, ce_psum, ce_cc]
  rfl

end AP.Q
