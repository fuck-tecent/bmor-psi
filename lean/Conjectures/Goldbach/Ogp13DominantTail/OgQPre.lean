import Conjectures.Goldbach.Ogp13DominantTail.OgQNat
import Conjectures.Goldbach.Anon13Eventual.ApAtoms
import Conjectures.Goldbach.Anon13Eventual.ApVec

namespace OG.Q
open AP.Q Primrec

theorem pr_valC : Primrec₂ valC := by
  unfold valC
  refine Primrec₂.mk (pr_csum.comp (list_map
    (list_range.comp (list_length.comp snd)) (Primrec₂.mk ?_)))
  exact pr_cmul.comp (pr_cc.comp (pr_getZ.comp (snd.comp fst) snd))
    (pr_cpow.comp (fst.comp fst) snd)

theorem pr_rootC : Primrec₂ rootC := by
  have hx : Primrec (fun x : (List ℤ × ℤ × ℤ × ℕ) × MP => x.1) := fst
  have hl := fst.comp (snd.comp hx)
  have hrd := snd.comp (snd.comp hx)
  have htd := pr_mmul.comp snd (pr_mc.comp (pr_zcast.comp (snd.comp hrd)))
  refine Primrec₂.mk ?_
  exact pr_andC.comp (pr_same.comp (pr_valC.comp (pr_co.comp snd) (fst.comp hx)) (const (cc 0)))
    (pr_andC.comp (pr_posC.comp (pr_madd.comp htd (pr_mneg.comp (pr_mc.comp hl))))
      (pr_posC.comp (pr_madd.comp (pr_mc.comp (fst.comp hrd)) (pr_mneg.comp htd))))

theorem pr_preC : Primrec preC := by
  have hx : Primrec (fun x : Input => x.2) := snd
  have hdcv := snd.comp (snd.comp hx)
  have hd := fst.comp hdcv
  have hcc := pr_cc.comp (pr_zcast.comp hd)
  have hc := fst.comp (snd.comp hdcv)
  have hv := snd.comp (snd.comp hdcv)
  have hk := list_length.comp hc
  have hlen := pr_sub.comp (pr_cap.comp (pr_width.comp fst hc)) hk
  have hr := pr_rootC.comp (pair fst (pair (fst.comp hx) (pair (fst.comp (snd.comp hx)) hd)))
    (const (cv 0).1)
  unfold preC
  refine pr_andC.comp hr (pr_andC.comp (pr_allN hk (Primrec₂.mk ?_))
    (pr_allN hlen (Primrec₂.mk ?_)))
  · exact pr_same.comp (pr_cmul.comp (hcc.comp fst) (pr_cv.comp (pr_add.comp (const 1) snd)))
      (pr_valC.comp (const (co (cv 0).1)) ((list_getD []).comp (hv.comp fst) snd))
  · refine pr_same.comp (pr_cmul.comp (hcc.comp fst)
      (pr_cv.comp (pr_add.comp (const 1) (pr_add.comp snd (hk.comp fst)))))
      (pr_csum.comp (list_map (list_range.comp (hk.comp fst)) (Primrec₂.mk ?_)))
    exact pr_cmul.comp
      (pr_valC.comp (const (co (cv 0).1)) ((list_getD []).comp (hc.comp (fst.comp fst)) snd))
      (pr_cv.comp (pr_add.comp (const 1) (pr_add.comp (snd.comp fst) snd)))

private theorem ce_sumRange (e : Env) (k : ℕ) (f : ℕ → CP) :
    ce e (csum ((List.range k).map f)) = ∑ i ∈ Finset.range k, ce e (f i) := by
  rw [ce_csum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

theorem ce_valC (e : Env) (z : CP) (l : List ℤ) : ce e (valC z l) = val (ce e z) l := by
  simp only [valC, ce_sumRange, ce_cmul, ce_cc, ce_cpow, val]

theorem sat_rootC (e : Env) (P : List ℤ) (l r : ℤ) (d : ℕ) (t : MP) :
    Sat e (rootC (P,l,r,d) t) ↔ Root P l r d (ev e t) := by
  simp only [rootC, sat_andC, sat_same, ce_valC, ce_co, ce_cc, sat_posC, ev_madd,
    ev_mneg, ev_mmul, ev_mc, Int.cast_zero, Int.cast_natCast, ← sub_eq_add_neg, sub_pos, Root]

theorem sat_preC (e : Env) (x : Input) :
    Sat e (preC x) ↔ Pre x (readAt e 0).re (readSeq e) := by
  obtain ⟨P,l,r,d,c,v⟩ := x
  simp only [preC, sat_andC, sat_rootC, sat_allN, sat_same, ce_sumRange, ce_cmul, ce_cc,
    ce_cv, ce_valC, ce_co, Int.cast_natCast]
  rw [← ce_re e (cv 0), ce_cv]
  rfl

end OG.Q
