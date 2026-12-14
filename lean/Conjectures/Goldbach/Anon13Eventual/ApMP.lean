import Conjectures.Goldbach.Anon13Eventual.ApMDefs
import Conjectures.Goldbach.Anon13Eventual.ApPrimInt

namespace AP.Q

open Primrec

theorem pr_mneg : Primrec mneg := by
  unfold mneg
  refine list_map Primrec.id (Primrec₂.mk ?_)
  exact pair (pr_zneg.comp (fst.comp snd)) (snd.comp snd)

theorem pr_madd : Primrec₂ madd := list_append

theorem pr_mmul : Primrec₂ mmul := by
  unfold mmul
  refine Primrec₂.mk (list_flatMap fst (Primrec₂.mk ?_))
  refine list_map (snd.comp fst) (Primrec₂.mk ?_)
  exact pair (pr_zmul.comp (fst.comp (snd.comp fst)) (fst.comp snd))
    (list_append.comp (snd.comp (snd.comp fst)) (snd.comp snd))

theorem pr_mc : Primrec mc :=
  list_cons.comp (pair Primrec.id (const ([] : List ℕ))) (const [])

theorem pr_mv : Primrec mv :=
  list_cons.comp (pair (const (1 : ℤ)) (list_cons.comp Primrec.id (const []))) (const [])

theorem pr_mpow : Primrec₂ mpow :=
  nat_rec (const oneM) (pr_mmul.comp₂ (snd.comp₂ .right) .left)

theorem ev_one (e : Env) : ev e oneM = 1 := by
  simp [ev, oneM]

theorem ev_mc (e : Env) (z : ℤ) : ev e (mc z) = z := by
  simp [ev, mc]

theorem ev_mv (e : Env) (i : ℕ) : ev e (mv i) = e i := by
  simp [ev, mv]

theorem ev_madd (e : Env) (p q : MP) : ev e (madd p q) = ev e p + ev e q := by
  simp [ev, madd]

theorem ev_mneg (e : Env) (p : MP) : ev e (mneg p) = -ev e p := by
  induction p with
  | nil => simp [ev, mneg]
  | cons t p ih =>
    change ev e ((-t.1, t.2) :: mneg p) = -ev e (t :: p)
    unfold ev at ih ⊢
    simp only [List.map_cons, List.sum_cons, Int.cast_neg, ih, neg_mul, neg_add]

private theorem ev_mul_row (e : Env) (s : ℤ × List ℕ) (q : MP) :
    ev e (q.map fun t => (s.1 * t.1, s.2 ++ t.2)) =
      ((s.1 : ℝ) * (s.2.map e).prod) * ev e q := by
  induction q with
  | nil => simp [ev]
  | cons t q ih =>
    unfold ev at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.map_append, List.prod_append,
      Int.cast_mul, ih, mul_add]
    ring

theorem ev_mmul (e : Env) (p q : MP) : ev e (mmul p q) = ev e p * ev e q := by
  induction p with
  | nil => simp [ev, mmul]
  | cons s p ih =>
    change ev e (madd (q.map fun t => (s.1 * t.1, s.2 ++ t.2)) (mmul p q)) = _
    rw [ev_madd, ev_mul_row, ih, ← add_mul]
    rfl

theorem ev_mpow (e : Env) (p : MP) (n : ℕ) : ev e (mpow p n) = ev e p ^ n := by
  induction n with
  | zero => exact (ev_one e).trans (pow_zero _).symm
  | succ n ih =>
    change ev e (mmul (mpow p n) p) = _
    rw [ev_mmul, ih, pow_succ]

end AP.Q
