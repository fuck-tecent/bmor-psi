import Conjectures.Goldbach.Anon13Eventual.ApQDefs

/-! Collect every term of the requested degree, including repeated exponents.
The largest stored exponent bounds the degree after any specialization. -/
namespace AP.Q
open Polynomial Primrec

def ucoef (p : UP) (n : ℕ) : MP :=
  p.flatMap fun t => if n = t.2 then t.1 else []

def ubound (p : UP) : ℕ :=
  p.foldr (fun t k => max t.2 k) 0

theorem pr_ucoef : Primrec₂ ucoef := by
  refine Primrec₂.mk ?_
  unfold ucoef
  refine list_flatMap fst (Primrec₂.mk ?_)
  exact Primrec.ite (Primrec.eq.comp (snd.comp fst) (snd.comp snd))
    (fst.comp snd) (const [])

theorem pr_ubound : Primrec ubound :=
  list_foldr (h := fun (_ : UP) (t : (MP × ℕ) × ℕ) => max t.1.2 t.2) Primrec.id (const 0)
    (Primrec₂.mk (nat_max.comp (snd.comp (fst.comp snd)) (snd.comp snd)))

private theorem eval_append (e : Env) (p q : MP) :
    ev e (p ++ q) = ev e p + ev e q := by
  simp [ev]

theorem ev_ucoef (e : Env) (p : UP) (n : ℕ) :
    ev e (ucoef p n) = (uv e p).coeff n := by
  unfold ucoef uv
  induction p with
  | nil => simp [ev]
  | cons t p ih =>
    rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons, coeff_add,
      coeff_C_mul_X_pow]
    split
    · rfl
    · simp [ev]

theorem uv_bound (e : Env) (p : UP) : (uv e p).natDegree ≤ ubound p := by
  unfold uv ubound
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons]
    exact natDegree_add_le_of_le (natDegree_C_mul_X_pow_le _ _) ih

end AP.Q
