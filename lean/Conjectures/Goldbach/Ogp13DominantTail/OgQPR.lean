import Conjectures.Goldbach.Ogp13DominantTail.OgQPRGroup
import Conjectures.Goldbach.Ogp13DominantTail.OgQPre
import Conjectures.Goldbach.Anon13Eventual.ApGatePR

/-! The compositions adapt AP.Q.pr_gateC and AP.Q.pr_choiceC, with a separate range of d*K
slots for the polynomial coefficients and a third mode for a bare witness. -/

namespace OG.Q

open AP.Q Primrec

theorem pr_gateC : Primrec₂ OG.Q.gateC := by
  have hs : Primrec (fun x : ℕ × Size × ℕ => x.2.1) := fst.comp snd
  have hk := fst.comp hs
  have hm := fst.comp (snd.comp hs)
  have hd := fst.comp (snd.comp (snd.comp hs))
  have hdk := nat_mul.comp hd hk
  have hz := nat_add.comp (const 1) (pr_cap.comp hk)
  have hi := Primrec.succ.comp hz
  have hw := nat_add.comp hi hm
  have hb := nat_add.comp hw hm
  have hy := nat_add.comp hb hdk
  have hj := nat_add.comp hy hd
  have ht := fst.comp (pr_cv.comp hz)
  have haw := pair (pr_vars.comp hi hm) (pr_vars.comp hw hm)
  have hby := pair (pr_vars.comp hb hdk) (pr_vars.comp hy hd)
  refine Primrec₂.mk ?_
  exact pr_someV.comp (pair hz (const 1)) <|
    pr_someV.comp (pair hi hm) <| pr_someV.comp (pair hw hm) <|
    pr_someV.comp (pair hb hdk) <| pr_someV.comp (pair hy hd) <|
    pr_andC.comp (pr_groupC.comp hs (pair ht (pair haw hby)))
      (Primrec.ite (Primrec.eq.comp fst (const 0)) pr_topC
        (pr_testC.comp (Primrec.eq.comp fst (const 1)).decide
          (pair hi (pair hj (pair hm (snd.comp snd))))))

theorem pr_chooseC : Primrec₂ chooseC := by
  have hk : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := fst.comp snd
  refine Primrec₂.mk ?_
  unfold chooseC
  refine pr_anyN (Primrec.succ.comp hk) (Primrec₂.mk ?_)
  refine pr_anyN (Primrec.succ.comp (hk.comp fst)) (Primrec₂.mk ?_)
  have hx : Primrec (fun x : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => x.1.1) := fst.comp fst
  have hMr := snd.comp (snd.comp hx)
  exact OG.Q.pr_gateC.comp (fst.comp hx)
    (pair (pair (hk.comp hx) (pair (snd.comp fst) (pair snd (snd.comp hMr)))) (fst.comp hMr))

theorem pr_matchC : Primrec₂ matchC := by
  have hk : Primrec (fun x : ℕ × ℕ × ℕ => x.2.1) := fst.comp snd
  have hf : Primrec₂ (fun (x : ℕ × ℕ × ℕ) (r : ℕ) =>
      chooseC x.1 (x.2.1, x.2.2, r)) :=
    Primrec₂.mk (pr_chooseC.comp (fst.comp fst)
      (pair (hk.comp fst) (pair (snd.comp (snd.comp fst)) snd)))
  refine Primrec₂.mk ?_
  exact Primrec.ite (Primrec.eq.comp fst (const 2))
    (pr_anyN (pr_period.comp hk) hf) (pr_allN (pr_period.comp hk) hf)

theorem pr_hasC : Primrec₂ hasC := by
  have hx : Primrec (fun x : ℕ × Input × ℕ => x.2.1) := fst.comp snd
  have hc := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hx))))
  have hk := pr_width.comp (fst.comp hx) hc
  refine Primrec₂.mk ?_
  exact pr_someV.comp (const (0,1)) <| pr_someV.comp (pair (const 1) (pr_cap.comp hk)) <|
    pr_andC.comp (pr_preC.comp hx) (pr_matchC.comp fst (pair hk (snd.comp snd)))

end OG.Q
