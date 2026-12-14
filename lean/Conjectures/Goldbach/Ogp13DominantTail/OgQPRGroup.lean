import Conjectures.Goldbach.Ogp13DominantTail.OgQDefs
import Conjectures.Goldbach.Ogp13DominantTail.OgQNat
import Conjectures.Goldbach.Anon13Eventual.ApAtoms
import Conjectures.Goldbach.Anon13Eventual.ApRange
import Conjectures.Goldbach.Anon13Eventual.ApVec
import Conjectures.Goldbach.Anon13Eventual.ApPrimInt

namespace OG.Q

open AP.Q Primrec

theorem pr_polyAt : Primrec₂ polyAt := by
  have hx : Primrec (fun x : (ℕ × ℕ × ℕ) × Vec => x.1) := fst
  have hk := fst.comp hx
  have hi := fst.comp (snd.comp hx)
  have hn := snd.comp (snd.comp hx)
  refine Primrec₂.mk ?_
  unfold polyAt
  refine pr_csum.comp (list_map (list_range.comp hk) (Primrec₂.mk ?_))
  exact pr_cmul.comp
    (pr_getC.comp (snd.comp fst) (nat_add.comp ((nat_mul.comp hi hk).comp fst) snd))
    (pr_cpow.comp (pr_cc.comp (pr_zcast.comp (hn.comp fst))) snd)

theorem pr_expC : Primrec₂ expC := by
  have hx : Primrec (fun x : (ℕ × ℕ × ℕ) × Vec × Vec => x.1) := fst
  have hk := fst.comp hx
  have hd := fst.comp (snd.comp hx)
  have hn := snd.comp (snd.comp hx)
  refine Primrec₂.mk ?_
  unfold expC
  refine pr_csum.comp (list_map (list_range.comp hd) (Primrec₂.mk ?_))
  exact pr_cmul.comp
    (pr_polyAt.comp (pair (hk.comp fst) (pair snd (hn.comp fst))) (fst.comp (snd.comp fst)))
    (pr_cpow.comp (pr_getC.comp (snd.comp (snd.comp fst)) snd) (hn.comp fst))

theorem pr_lowC : Primrec₂ lowC := by
  have hx : Primrec (fun x : (ℕ × ℕ) × MP × Vec × Vec => x.1) := fst
  have hv : Primrec (fun x : (ℕ × ℕ) × MP × Vec × Vec => x.2) := snd
  have hk := fst.comp hx
  have hd := snd.comp hx
  have ht := fst.comp hv
  have hb := fst.comp (snd.comp hv)
  have hy := snd.comp (snd.comp hv)
  refine Primrec₂.mk ?_
  unfold lowC
  refine pr_allN hd (Primrec₂.mk ?_)
  have hyi : Primrec (fun x : ((ℕ × ℕ) × MP × Vec × Vec) × ℕ =>
      getC x.1.2.2.2 x.2) := pr_getC.comp (hy.comp fst) snd
  refine pr_andC.comp (pr_notC.comp (pr_same.comp hyi (const (cc 0))))
    (pr_andC.comp (pr_lessC.comp hyi (ht.comp fst)) (pr_anyN (hk.comp fst) (Primrec₂.mk ?_)))
  exact pr_notC.comp (pr_same.comp (pr_getC.comp (hb.comp (fst.comp fst))
    (nat_add.comp (nat_mul.comp (snd.comp fst) (hk.comp (fst.comp fst))) snd)) (const (cc 0)))

private theorem pr_mainTerms {α : Type} [Primcodable α] {m : α → ℕ} {aw : α → Vec × Vec}
    (hm : Primrec m) (haw : Primrec aw) :
    Primrec (fun x => allN (m x) fun i =>
      andC (notC (same (getC (aw x).1 i) (cc 0))) (unitC (getC (aw x).2 i))) := by
  refine pr_allN hm (Primrec₂.mk ?_)
  exact pr_andC.comp (pr_notC.comp (pr_same.comp
    (pr_getC.comp (fst.comp (haw.comp fst)) snd) (const (cc 0))))
    (pr_unitC.comp (pr_getC.comp (snd.comp (haw.comp fst)) snd))

private theorem pr_groupValues {α : Type} [Primcodable α] {K m d r : α → ℕ}
    {t : α → MP} {aw by' : α → Vec × Vec} (hk : Primrec K) (hm : Primrec m)
    (hd : Primrec d) (hr : Primrec r) (ht : Primrec t) (haw : Primrec aw) (hby : Primrec by') :
    Primrec (fun x => allN (bound (K x)) fun n =>
      same (cv (1 + idx (K x) (r x) n))
        (cadd (cmul (cpow (co (t x)) n) (psum (m x,n) (aw x)))
          (expC (K x,d x,n) (by' x)))) := by
  refine pr_allN (pr_bound.comp hk) (Primrec₂.mk ?_)
  exact pr_same.comp
    (pr_cv.comp (nat_add.comp (const 1) (pr_idx.comp (pair (hk.comp fst)
      (pair (hr.comp fst) snd)))))
    (pr_cadd.comp (pr_cmul.comp (pr_cpow.comp (pr_co.comp (ht.comp fst)) snd)
      (pr_psum.comp (pair (hm.comp fst) snd) (haw.comp fst)))
      (pr_expC.comp (pair (hk.comp fst) (pair (hd.comp fst) snd)) (hby.comp fst)))

theorem pr_groupC : Primrec₂ groupC := by
  have hs : Primrec (fun x : Size × OG.Q.Dats => x.1) := fst
  have hv : Primrec (fun x : Size × OG.Q.Dats => x.2) := snd
  have hk := fst.comp hs
  have hm := fst.comp (snd.comp hs)
  have hd := fst.comp (snd.comp (snd.comp hs))
  have hr := snd.comp (snd.comp (snd.comp hs))
  have ht := fst.comp hv
  have haw := fst.comp (snd.comp hv)
  have hby := snd.comp (snd.comp hv)
  refine Primrec₂.mk ?_
  exact pr_andC.comp (pr_posC.comp ht) <|
    pr_andC.comp (pr_orC.comp (pr_testLE.comp (const 1) hm) (pr_testLE.comp hd (const 0))) <|
    pr_andC.comp (pr_injC.comp hm (snd.comp haw)) <|
    pr_andC.comp (pr_injC.comp hd (snd.comp hby)) <|
    pr_andC.comp (pr_mainTerms hm haw) <|
    pr_andC.comp (pr_lowC.comp (pair hk hd) (pair ht hby))
      (pr_groupValues hk hm hd hr ht haw hby)

end OG.Q
