import Conjectures.Goldbach.Anon13Eventual.ApCDefs
import Conjectures.Goldbach.Anon13Eventual.ApMP

namespace AP.Q

open Primrec

theorem pr_cc : Primrec cc :=
  pair pr_mc (const (mc 0))

theorem pr_co : Primrec co :=
  pair Primrec.id (const (mc 0))

theorem pr_cv : Primrec cv :=
  pair (pr_mv.comp (nat_mul.comp (const 2) Primrec.id))
    (pr_mv.comp (Primrec.succ.comp (nat_mul.comp (const 2) Primrec.id)))

theorem pr_cadd : Primrec₂ cadd := by
  refine Primrec₂.mk ?_
  exact pair (pr_madd.comp (fst.comp fst) (fst.comp snd))
    (pr_madd.comp (snd.comp fst) (snd.comp snd))

theorem pr_cneg : Primrec cneg :=
  pair (pr_mneg.comp fst) (pr_mneg.comp snd)

theorem pr_cmul : Primrec₂ cmul := by
  refine Primrec₂.mk ?_
  exact pair
    (pr_madd.comp (pr_mmul.comp (fst.comp fst) (fst.comp snd))
      (pr_mneg.comp (pr_mmul.comp (snd.comp fst) (snd.comp snd))))
    (pr_madd.comp (pr_mmul.comp (fst.comp fst) (snd.comp snd))
      (pr_mmul.comp (snd.comp fst) (fst.comp snd)))

theorem pr_cpow : Primrec₂ cpow :=
  nat_rec (const (cc 1)) (pr_cmul.comp₂ (snd.comp₂ .right) .left)

theorem pr_norm2 : Primrec norm2 :=
  pr_madd.comp (pr_mmul.comp fst fst) (pr_mmul.comp snd snd)

theorem ce_re (e : Env) (p : CP) : (ce e p).re = ev e p.1 := rfl

theorem ce_im (e : Env) (p : CP) : (ce e p).im = ev e p.2 := rfl

theorem ce_cc (e : Env) (z : ℤ) : ce e (cc z) = (z : ℂ) := by
  apply Complex.ext <;> simp [ce, cc, ev_mc]

theorem ce_co (e : Env) (p : MP) : ce e (co p) = (ev e p : ℂ) := by
  apply Complex.ext <;> simp [ce, co, ev_mc]

theorem ce_cv (e : Env) (i : ℕ) : ce e (cv i) = readAt e i := by
  simp [ce, cv, ev_mv, readAt]

theorem ce_cadd (e : Env) (p q : CP) : ce e (cadd p q) = ce e p + ce e q := by
  apply Complex.ext <;> simp [ce, cadd, ev_madd]

theorem ce_cneg (e : Env) (p : CP) : ce e (cneg p) = -ce e p := by
  apply Complex.ext <;> simp [ce, cneg, ev_mneg]

theorem ce_cmul (e : Env) (p q : CP) : ce e (cmul p q) = ce e p * ce e q := by
  apply Complex.ext <;> simp [ce, cmul, ev_madd, ev_mneg, ev_mmul, sub_eq_add_neg]

theorem ce_cpow (e : Env) (p : CP) (n : ℕ) : ce e (cpow p n) = ce e p ^ n := by
  induction n with
  | zero =>
    change ce e (cc 1) = _
    rw [ce_cc, Int.cast_one, pow_zero]
  | succ n ih =>
    change ce e (cmul (cpow p n) p) = _
    rw [ce_cmul, ih, pow_succ]

theorem ev_norm2 (e : Env) (p : CP) : ev e (norm2 p) = ‖ce e p‖ ^ 2 := by
  rw [norm2, ev_madd, ev_mmul, ev_mmul, Complex.sq_norm, Complex.normSq_apply]
  rfl

end AP.Q
