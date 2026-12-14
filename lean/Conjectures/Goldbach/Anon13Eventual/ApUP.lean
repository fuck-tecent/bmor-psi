import Conjectures.Goldbach.Anon13Eventual.ApUDefs
import Conjectures.Goldbach.Anon13Eventual.ApMP
import Conjectures.Goldbach.Anon13Eventual.ApPrimInt

/-! Primitive recursive operations on sparse univariate polynomials. -/

namespace AP.Q
open Polynomial Primrec

theorem pr_uadd : Primrec₂ uadd := list_append

theorem pr_umul : Primrec₂ umul := by
  unfold umul
  refine Primrec₂.mk (list_flatMap fst (Primrec₂.mk ?_))
  refine list_map (snd.comp fst) (Primrec₂.mk ?_)
  exact pair (pr_mmul.comp (fst.comp (snd.comp fst)) (fst.comp snd))
    (nat_add.comp (snd.comp (snd.comp fst)) (snd.comp snd))

theorem pr_uneg : Primrec uneg :=
  list_map Primrec.id (Primrec₂.mk (pair (pr_mneg.comp (fst.comp snd)) (snd.comp snd)))

theorem pr_uder : Primrec uder := by
  unfold uder
  refine list_map Primrec.id (Primrec₂.mk ?_)
  exact pair (pr_mmul.comp (fst.comp snd) (pr_mc.comp (pr_zcast.comp (snd.comp snd))))
    (nat_sub.comp (snd.comp snd) (const 1))

theorem pr_uc : Primrec uc :=
  list_cons.comp (pair Primrec.id (const 0)) (const [])

theorem pr_ux : Primrec ux :=
  list_cons.comp (pair (const oneM) Primrec.id) (const [])

private theorem term (e : Env) (t : MP × ℕ) (p : UP) :
    uv e (t :: p) = C (ev e t.1) * X ^ t.2 + uv e p := by simp [uv]

theorem uv_uadd (e : Env) (p q : UP) : uv e (uadd p q) = uv e p + uv e q := by
  simp [uv, uadd]

private theorem times_term (e : Env) (t : MP × ℕ) (q : UP) :
    uv e (q.map fun s => (mmul t.1 s.1, t.2 + s.2)) =
      C (ev e t.1) * X ^ t.2 * uv e q := by
  induction q with
  | nil => simp [uv]
  | cons s q ih =>
    rw [List.map_cons, term, ih, term, mul_add]
    simp only [ev_mmul, map_mul, pow_add]
    ring

theorem uv_umul (e : Env) (p q : UP) : uv e (umul p q) = uv e p * uv e q := by
  induction p with
  | nil => simp [umul, uv]
  | cons t p ih =>
    change uv e (uadd (q.map fun s => (mmul t.1 s.1, t.2 + s.2)) (umul p q)) = _
    rw [uv_uadd, times_term, ih, term, add_mul]

theorem uv_uneg (e : Env) (p : UP) : uv e (uneg p) = -uv e p := by
  induction p with
  | nil => simp [uv, uneg]
  | cons t p ih =>
    change uv e ((mneg t.1, t.2) :: uneg p) = _
    rw [term, ih, term]
    simp only [ev_mneg, map_neg, neg_mul, neg_add]

theorem uv_uder (e : Env) (p : UP) : uv e (uder p) = derivative (uv e p) := by
  induction p with
  | nil => simp [uv, uder]
  | cons t p ih =>
    change uv e ((mmul t.1 (mc t.2), t.2 - 1) :: uder p) = _
    rw [term, ih, term, map_add, derivative_C_mul_X_pow]
    simp [ev_mmul, ev_mc]

theorem uv_uc (e : Env) (a : MP) : uv e (uc a) = C (ev e a) := by
  simp [uv, uc]

theorem uv_ux (e : Env) (n : ℕ) : uv e (ux n) = X ^ n := by
  simp [uv, ux, ev_one]

theorem uv_one (e : Env) : uv e oneU = 1 := by
  simp [uv, oneU, ev_one]

end AP.Q
