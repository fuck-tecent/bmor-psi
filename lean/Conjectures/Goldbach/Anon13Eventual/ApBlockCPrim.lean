import Conjectures.Goldbach.Anon13Eventual.ApPredDefs
import Conjectures.Goldbach.Anon13Eventual.ApAtoms
import Conjectures.Goldbach.Anon13Eventual.ApRange
import Conjectures.Goldbach.Anon13Eventual.ApVec

/-! The primitive recursive test for a block of an arithmetic subsequence. -/

namespace AP.Q
open Primrec

private theorem pr_baseHit {α : Type} [Primcodable α] {k : α → ℕ} {v : α → Vec}
    {p : α → CP} (hk : Primrec k) (hv : Primrec v) (hp : Primrec p) :
    Primrec (fun x => anyN (k x) fun j =>
      same (p x) (cpow (getC (v x) j) (period (k x)))) :=
  pr_anyN hk (pr_same.comp₂ (hp.comp₂ .left)
    (pr_cpow.comp₂ (pr_getC.comp₂ (hv.comp₂ .left) .right)
      ((pr_period.comp hk).comp₂ .left)))

private theorem pr_mainBlock {α : Type} [Primcodable α] {k m : α → ℕ} {v : α → Vec}
    {t : α → MP} {aw : α → Vec × Vec}
    (hk : Primrec k) (hm : Primrec m) (hv : Primrec v) (ht : Primrec t) (haw : Primrec aw) :
    Primrec (fun x => allN (m x) fun i =>
      andC (notC (same (getC (aw x).1 i) (cc 0))) <| andC (unitC (getC (aw x).2 i)) <|
        anyN (k x) fun j =>
          same (cmul (co (t x)) (getC (aw x).2 i)) (cpow (getC (v x) j) (period (k x)))) := by
  refine pr_allN hm (Primrec₂.mk ?_)
  have hav : Primrec (fun x : α × ℕ => aw x.1) := haw.comp fst
  have ha := pr_getC.comp (fst.comp hav) snd
  have hw := pr_getC.comp (snd.comp hav) snd
  exact pr_andC.comp (pr_notC.comp (pr_same.comp ha (const (cc 0))))
    (pr_andC.comp (pr_unitC.comp hw)
      (pr_baseHit (hk.comp fst) (hv.comp fst) (pr_cmul.comp (pr_co.comp (ht.comp fst)) hw)))

private theorem pr_tailBlock {α : Type} [Primcodable α] {k d : α → ℕ} {v y : α → Vec}
    {t : α → MP} (hk : Primrec k) (hd : Primrec d) (hv : Primrec v) (ht : Primrec t)
    (hy : Primrec y) :
    Primrec (fun x => allN (d x) fun i => andC (lessC (getC (y x) i) (t x)) <|
      anyN (k x) fun j => same (getC (y x) i) (cpow (getC (v x) j) (period (k x)))) := by
  refine pr_allN hd (Primrec₂.mk ?_)
  have hyi : Primrec (fun a : α × ℕ => getC (y a.1) a.2) := pr_getC.comp (hy.comp fst) snd
  exact pr_andC.comp (pr_lessC.comp hyi (ht.comp fst)) (pr_baseHit (hk.comp fst) (hv.comp fst) hyi)

private theorem pr_valuesBlock {α : Type} [Primcodable α] {k m d r : α → ℕ}
    {az aw bt : α → Vec × Vec} {t : α → MP} (hk : Primrec k) (hm : Primrec m)
    (hd : Primrec d) (hr : Primrec r) (haz : Primrec az) (ht : Primrec t)
    (haw : Primrec aw) (hbt : Primrec bt) :
    Primrec (fun x => allN (k x + m x + d x) fun n =>
      same (psum (k x, 1 + r x + period (k x)*n) (az x))
        (cadd (cmul (cpow (co (t x)) n) (psum (m x,n) (aw x))) (psum (d x,n) (bt x)))) := by
  refine pr_allN (nat_add.comp (nat_add.comp hk hm) hd) (Primrec₂.mk ?_)
  have hidx : Primrec (fun a : α × ℕ => 1 + r a.1 + period (k a.1) * a.2) :=
    nat_add.comp (nat_add.comp (const 1) (hr.comp fst))
      (nat_mul.comp (pr_period.comp (hk.comp fst)) snd)
  exact pr_same.comp (pr_psum.comp (pair (hk.comp fst) hidx) (haz.comp fst))
    (pr_cadd.comp (pr_cmul.comp (pr_cpow.comp (pr_co.comp (ht.comp fst)) snd)
      (pr_psum.comp (pair (hm.comp fst) snd) (haw.comp fst)))
      (pr_psum.comp (pair (hd.comp fst) snd) (hbt.comp fst)))

theorem pr_blockC : Primrec₂ blockC := by
  have hs : Primrec (fun x : Size × Dats => x.1) := fst
  have hd : Primrec (fun x : Size × Dats => x.2) := snd
  have hk := fst.comp hs
  have hm := fst.comp (snd.comp hs)
  have hn := fst.comp (snd.comp (snd.comp hs))
  have hr := snd.comp (snd.comp (snd.comp hs))
  have haz := fst.comp hd
  have ht := fst.comp (snd.comp hd)
  have haw := fst.comp (snd.comp (snd.comp hd))
  have hby := snd.comp (snd.comp (snd.comp hd))
  refine Primrec₂.mk ?_
  exact pr_andC.comp (pr_posC.comp ht) <|
    pr_andC.comp (pr_orC.comp (pr_testLE.comp (const 1) hm) (pr_testLE.comp hn (const 0))) <|
    pr_andC.comp (pr_injC.comp hm (snd.comp haw)) <|
    pr_andC.comp (pr_injC.comp hn (snd.comp hby)) <|
    pr_andC.comp (pr_mainBlock hk hm (snd.comp haz) ht haw) <|
    pr_andC.comp (pr_tailBlock hk hn (snd.comp haz) ht (snd.comp hby))
      (pr_valuesBlock hk hm hn hr haz ht haw hby)

end AP.Q
