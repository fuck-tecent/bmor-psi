import Conjectures.Goldbach.Anon13Eventual.ApGateDefs
import Conjectures.Goldbach.Anon13Eventual.ApElim
import Conjectures.Goldbach.Anon13Eventual.ApBaseC
import Conjectures.Goldbach.Anon13Eventual.ApBlockCPrim
import Conjectures.Goldbach.Anon13Eventual.ApPassC

namespace AP.Q

open Primrec

theorem pr_testC : Primrec₂ testC := by
  have hx : Primrec (fun x : Bool × Size => x.2) := snd
  have hi := fst.comp hx
  have hj := fst.comp (snd.comp hx)
  have hmM := snd.comp (snd.comp hx)
  have hm := fst.comp hmM
  have ha := pr_vars.comp hi hm
  have hw := pr_vars.comp (nat_add.comp hi hm) hm
  refine Primrec₂.mk ?_
  exact Primrec.ite (Primrec.eq.comp fst (const true))
    (pr_notC.comp (pr_someV.comp (pair hj hm)
      (pr_failsC.comp hmM (pair ha (pair hw (pr_vars.comp hj hm))))))
    (pr_notC.comp (pr_passC.comp hmM (pair ha hw)))

theorem pr_gateC : Primrec₂ gateC := by
  have hs : Primrec (fun x : Bool × Size × ℕ => x.2.1) := fst.comp snd
  have hk := fst.comp hs
  have hm := fst.comp (snd.comp hs)
  have hd := fst.comp (snd.comp (snd.comp hs))
  have hz := nat_add.comp hk hk
  have hi := Primrec.succ.comp hz
  have hw := nat_add.comp hi hm
  have hb := nat_add.comp hw hm
  have hy := nat_add.comp hb hd
  have hj := nat_add.comp hy hd
  have hAZ := pair (pr_vars.comp (const 0) hk) (pr_vars.comp hk hk)
  have ht := fst.comp (pr_cv.comp hz)
  have haw := pair (pr_vars.comp hi hm) (pr_vars.comp hw hm)
  have hby := pair (pr_vars.comp hb hd) (pr_vars.comp hy hd)
  refine Primrec₂.mk ?_
  exact pr_someV.comp (pair hz (const 1)) <|
    pr_someV.comp (pair hi hm) <| pr_someV.comp (pair hw hm) <|
    pr_someV.comp (pair hb hd) <| pr_someV.comp (pair hy hd) <|
    pr_andC.comp (pr_blockC.comp hs (pair hAZ (pair ht (pair haw hby))))
      (pr_testC.comp fst (pair hi (pair hj (pair hm (snd.comp snd)))))

theorem pr_choiceC : Primrec₂ choiceC := by
  have hk : Primrec (fun x : Bool × ℕ × ℕ × ℕ => x.2.1) := fst.comp snd
  refine Primrec₂.mk ?_
  unfold choiceC
  refine pr_anyN (Primrec.succ.comp hk) (Primrec₂.mk ?_)
  refine pr_anyN (Primrec.succ.comp (hk.comp fst)) (Primrec₂.mk ?_)
  have hx : Primrec (fun x : ((Bool × ℕ × ℕ × ℕ) × ℕ) × ℕ => x.1.1) := fst.comp fst
  have hMr := snd.comp (snd.comp hx)
  exact pr_gateC.comp (fst.comp hx)
    (pair (pair (hk.comp hx) (pair (snd.comp fst) (pair snd (snd.comp hMr)))) (fst.comp hMr))

theorem pr_validC : Primrec validC := by
  have hk : Primrec (fun x : List ℤ × List ℤ => x.1.length) := list_length.comp fst
  exact pr_someV.comp (pair (const 0) hk) <| pr_someV.comp (pair hk hk) <|
    pr_baseC.comp Primrec.id (pair (pr_vars.comp (const 0) hk) (pr_vars.comp hk hk))

theorem pr_classifyC : Primrec₂ classifyC := by
  have hx : Primrec (fun x : Bool × (List ℤ × List ℤ) × ℕ => x.2.1) := fst.comp snd
  have hk := list_length.comp (fst.comp hx)
  have hf (b : Bool) : Primrec₂ (fun (x : Bool × (List ℤ × List ℤ) × ℕ) (r : ℕ) =>
      choiceC b (x.2.1.1.length, x.2.2, r)) :=
    Primrec₂.mk (pr_choiceC.comp (const b)
      (pair (hk.comp fst) (pair (snd.comp (snd.comp fst)) snd)))
  refine Primrec₂.mk ?_
  exact pr_someV.comp (pair (const 0) hk) <| pr_someV.comp (pair hk hk) <|
    pr_andC.comp (pr_baseC.comp hx (pair (pr_vars.comp (const 0) hk) (pr_vars.comp hk hk)))
      (Primrec.ite (Primrec.eq.comp fst (const true))
        (pr_allN (pr_period.comp hk) (hf true)) (pr_anyN (pr_period.comp hk) (hf false)))

end AP.Q
