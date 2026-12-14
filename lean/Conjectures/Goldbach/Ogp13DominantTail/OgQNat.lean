import Conjectures.Goldbach.Ogp13DominantTail.OgQDefs
import Conjectures.Goldbach.Anon13Eventual.ApRange

namespace OG.Q
open AP.Q Primrec

theorem pr_width : Primrec₂ width := by
  refine Primrec₂.mk ?_
  exact pr_mul.comp (Primrec.succ.comp (list_length.comp fst)) (list_length.comp snd)

theorem pr_bound : Primrec bound :=
  pr_mul.comp (pr_add.comp (pr_add.comp Primrec.id Primrec.id) Primrec.id) Primrec.id

theorem pr_cap : Primrec cap :=
  pr_add.comp (pr_add.comp Primrec.id pr_period) (pr_mul.comp pr_period pr_bound)

theorem pr_idx : Primrec (fun x : ℕ × ℕ × ℕ => idx x.1 x.2.1 x.2.2) :=
  pr_add.comp (pr_add.comp fst (fst.comp snd)) (pr_mul.comp (pr_period.comp fst) (snd.comp snd))

end OG.Q
