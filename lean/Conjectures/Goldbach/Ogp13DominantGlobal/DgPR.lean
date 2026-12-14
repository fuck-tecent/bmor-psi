import Conjectures.Goldbach.Ogp13DominantGlobal.DgCond

namespace DG
open AP.Q OG OG.Q Primrec

set_option maxHeartbeats 600000 in
theorem pr_tight : Primrec₂ (fun p : Cert => fun x : Size × OG.Q.Dats => tightC p x.1 x.2) := by
  have hp : Primrec (fun x : Cert × Size × OG.Q.Dats => x.1) := fst
  have hs : Primrec (fun x : Cert × Size × OG.Q.Dats => x.2.1) := fst.comp snd
  have ht : Primrec (fun x : Cert × Size × OG.Q.Dats => x.2.2) := snd.comp snd
  have hk := fst.comp hs
  have hm := fst.comp (snd.comp hs)
  have hd := fst.comp (snd.comp (snd.comp hs))
  have ha := fst.comp (fst.comp (snd.comp ht))
  have hw := snd.comp (fst.comp (snd.comp ht))
  have hb := fst.comp (snd.comp (snd.comp ht))
  have hy := snd.comp (snd.comp (snd.comp ht))
  have hc := fst.comp (snd.comp hp)
  have hn := pr_cc.comp (pr_zcast.comp (fst.comp hp))
  have hg := snd.comp (snd.comp hp)
  have hv := pr_cc.comp (pr_zcast.comp hg)
  have ht' := pr_mmul.comp (pr_mc.comp (pr_zcast.comp (pr_sub.comp hg (const 2)))) (fst.comp ht)
  refine Primrec₂.mk (pr_andC.comp (pr_allN hm (Primrec₂.mk ?_)) (pr_allN hd (Primrec₂.mk ?_)))
  · have hai := pr_getC.comp (ha.comp fst) snd
    exact pr_andC.comp (pr_charC.comp (hc.comp fst) (pr_cmul.comp (hn.comp fst) hai)) <|
      pr_andC.comp (pr_charC.comp (hc.comp fst)
        (pr_cmul.comp (hn.comp fst) (pr_getC.comp (hw.comp fst) snd)))
        (pr_notC.comp (pr_lessC.comp (pr_cmul.comp (hv.comp fst) hai) (const (mc 1))))
  · refine pr_andC.comp (pr_lessC.comp (pr_cmul.comp (hv.comp fst) (pr_getC.comp (hy.comp fst) snd))
      (ht'.comp fst)) (pr_allN (hk.comp fst) (Primrec₂.mk ?_))
    exact pr_lessC.comp (pr_getC.comp (hb.comp (fst.comp fst))
        (nat_add.comp (nat_mul.comp (snd.comp fst) (hk.comp (fst.comp fst))) snd))
      (pr_mc.comp (pr_zcast.comp (hg.comp (fst.comp fst))))

end DG
