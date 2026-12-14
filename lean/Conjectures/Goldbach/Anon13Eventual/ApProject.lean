import Conjectures.Goldbach.Anon13Eventual.ApQDefs

/-! Isolate a chosen variable in a conjunction of polynomial sign conditions. -/

namespace AP.Q

open Primrec Polynomial

private def projectMP (i : ℕ) (p : MP) : UP :=
  p.map fun t => ([(t.1, t.2.filter (fun j => j ≠ i))], t.2.count i)

def project (i : ℕ) (c : Clause) : Tests :=
  c.map fun t => (projectMP i t.1, t.2)

private theorem pr_count_index : Primrec₂ (fun (l : List ℕ) (i : ℕ) => l.count i) := by
  have h : Primrec₂ (fun (l : List ℕ) (i : ℕ) =>
      (l.filter (fun j => j = i)).length) := list_length.comp₂ Primrec.eq.listFilter
  refine h.of_eq fun l i => ?_
  have he : (fun j : ℕ => decide (j = i)) = fun j => j == i := by
    funext j
    rw [Bool.eq_iff_iff]
    simp
  rw [List.count_eq_length_filter, he]

private theorem pr_projectMP : Primrec₂ projectMP := by
  unfold projectMP
  refine Primrec₂.mk (list_map snd (Primrec₂.mk ?_))
  exact pair (list_cons.comp (pair (fst.comp snd)
    (Primrec.eq.not.listFilter.comp (snd.comp snd) (fst.comp fst))) (const []))
    (pr_count_index.comp (snd.comp snd) (fst.comp fst))

theorem pr_project : Primrec₂ project := by
  unfold project
  refine Primrec₂.mk (list_map snd (Primrec₂.mk ?_))
  exact pair (pr_projectMP.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)

private theorem update_prod (e : Env) (i : ℕ) (x : ℝ) (l : List ℕ) :
    (l.map (Function.update e i x)).prod =
      ((l.filter (fun j => j ≠ i)).map e).prod * x ^ l.count i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      simp [ih, pow_succ]
      ring
    · simp [h, ih, Function.update_of_ne, mul_assoc]

private theorem eval_projectMP (e : Env) (i : ℕ) (p : MP) (x : ℝ) :
    (uv e (projectMP i p)).eval x = ev (Function.update e i x) p := by
  induction p with
  | nil => simp [uv, projectMP, ev]
  | cons t p ih =>
    unfold uv projectMP ev at ih ⊢
    simp only [List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      List.map_nil, List.sum_nil, add_zero, ih, update_prod, mul_assoc]

theorem fits_project (e : Env) (i : ℕ) (c : Clause) (x : ℝ) :
    Fits e (project i c) x ↔ Holds (Function.update e i x) c := by
  simp only [Fits, project, Holds, List.forall_mem_map, eval_projectMP]

end AP.Q
