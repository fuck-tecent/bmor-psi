import Conjectures.Goldbach.Ogp13DominantGlobal.DgGate

namespace DG
open OG OG.Q AP.Q Primrec

theorem pr_both : Primrec₂ bothC := by
  refine Primrec₂.mk ?_
  exact pr_andC.comp (pr_groupC.comp (fst.comp snd) (snd.comp snd))
    (Primrec.ite (Primrec.eq.comp (fst.comp fst) (const 0)) pr_topC (pr_tight.comp fst snd))

theorem pr_open : Primrec₂ openC := by
  have hs : Primrec (fun x : Cert × Size => x.2) := snd
  have hk := fst.comp hs
  have hm := fst.comp (snd.comp hs)
  have hd := fst.comp (snd.comp (snd.comp hs))
  have hdk := nat_mul.comp hd hk
  have hz := nat_add.comp (const 1) (pr_cap.comp hk)
  have hi := Primrec.succ.comp hz
  have hw := nat_add.comp hi hm
  have hb := nat_add.comp hw hm
  have hy := nat_add.comp hb hdk
  have ht := fst.comp (pr_cv.comp hz)
  have haw := pair (pr_vars.comp hi hm) (pr_vars.comp hw hm)
  have hby := pair (pr_vars.comp hb hdk) (pr_vars.comp hy hd)
  refine Primrec₂.mk ?_
  exact pr_someV.comp (pair hz (const 1)) <|
    pr_someV.comp (pair hi hm) <| pr_someV.comp (pair hw hm) <|
    pr_someV.comp (pair hb hdk) <| pr_someV.comp (pair hy hd) <|
    pr_both.comp fst (pair hs (pair ht (pair haw hby)))

theorem pr_box : Primrec₂ boxC := by
  have hk : Primrec (fun x : Cert × ℕ × ℕ => x.2.1) := fst.comp snd
  refine Primrec₂.mk ?_
  unfold boxC
  refine pr_anyN (Primrec.succ.comp hk) (Primrec₂.mk ?_)
  refine pr_anyN (Primrec.succ.comp (hk.comp fst)) (Primrec₂.mk ?_)
  have hx : Primrec (fun x : ((Cert × ℕ × ℕ) × ℕ) × ℕ => x.1.1) := fst.comp fst
  exact pr_open.comp (fst.comp hx)
    (pair (hk.comp hx) (pair (snd.comp fst) (pair snd (snd.comp (snd.comp hx)))))

def Kval (x : Input) := width x.1 x.2.2.2.2.1

theorem pr_K : Primrec Kval :=
  pr_width.comp fst (fst.comp (snd.comp (snd.comp (snd.comp snd))))

theorem pr_query : Primrec₂ queryC := by
  have hx : Primrec (fun x : (Input × ℕ) × Cert => x.1.1) := fst.comp fst
  have hk := pr_K.comp hx
  refine Primrec₂.mk ?_
  exact pr_someV.comp (const (0,1)) <| pr_someV.comp (pair (const 1) (pr_cap.comp hk)) <|
    pr_andC.comp (pr_preC.comp hx) (pr_box.comp snd (pair hk (snd.comp fst)))

end DG
