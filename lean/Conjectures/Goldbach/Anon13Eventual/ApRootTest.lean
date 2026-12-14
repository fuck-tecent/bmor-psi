import Conjectures.Goldbach.Anon13Eventual.ApRootTestDefs
import Conjectures.Goldbach.Anon13Eventual.ApQuery

/-! Detect prescribed signs at a real root by summing signed queries. -/

namespace AP.Q
open Primrec Polynomial RootTest

private theorem pr_factor : Primrec RootTest.factor := by
  have hs : Primrec (fun v : UP × ℤ => umul v.1 v.1) := pr_umul.comp fst fst
  unfold RootTest.factor
  refine Primrec.ite (Primrec.eq.comp snd (const 0)) ?_ ?_
  · exact list_cons.comp (const (2, oneU)) (list_cons.comp (pair (const (-2)) hs) (const []))
  refine Primrec.ite (Primrec.eq.comp snd (const 1)) ?_ ?_
  · exact list_cons.comp (pair (const 1) hs) (list_cons.comp (pair (const 1) fst) (const []))
  refine Primrec.ite (Primrec.eq.comp snd (const (-1))) ?_ (const [])
  exact list_cons.comp (pair (const 1) hs) (list_cons.comp (pair (const (-1)) fst) (const []))

private theorem pr_times : Primrec₂ times := by
  unfold times
  refine Primrec₂.mk (list_flatMap fst (Primrec₂.mk ?_))
  refine list_map (snd.comp fst) (Primrec₂.mk ?_)
  exact pair (pr_zmul.comp (fst.comp (snd.comp fst)) (fst.comp snd))
    (pr_umul.comp (snd.comp (snd.comp fst)) (snd.comp snd))

private theorem pr_expand : Primrec RootTest.expand :=
  list_foldr Primrec.id (const [(1, oneU)]) ((pr_times.comp (pr_factor.comp fst) snd).comp₂ .right)

private theorem pr_queries : Primrec₂ queries := by
  unfold queries
  refine Primrec₂.mk ?_
  refine list_foldr (h := fun a : UP × Terms => fun v : (ℤ × UP) × Path ℤ =>
    bindP (tqP a.1 v.1.2) fun z => bindP v.2 fun w => pureP (v.1.1 * z + w))
    snd (const (pureP (0 : ℤ))) (Primrec₂.mk ?_)
  refine pr_bindP (pr_tqP.comp (fst.comp fst) (snd.comp (fst.comp snd))) (Primrec₂.mk ?_)
  refine pr_bindP (snd.comp (snd.comp fst)) (Primrec₂.mk ?_)
  exact pr_pureP.comp (pr_zadd.comp
    (pr_zmul.comp (fst.comp (fst.comp (snd.comp (fst.comp fst)))) (snd.comp fst)) snd)

theorem pr_witnessP : Primrec₂ witnessP := by
  unfold witnessP
  refine Primrec₂.mk ?_
  refine pr_bindP (pr_queries.comp fst (pr_expand.comp snd)) (Primrec₂.mk ?_)
  exact pr_pureP.comp (pr_zlt.decide.comp (const 0) snd)

private noncomputable def score (e : Env) (x : ℝ) (vs : Terms) : ℤ :=
  (vs.map fun v => v.1 * sg ((uv e v.2).eval x)).sum

private theorem score_row (e : Env) (x : ℝ) (v : ℤ × UP) (ws : Terms) :
    score e x (ws.map fun w => (v.1 * w.1, umul v.2 w.2)) =
      v.1 * sg ((uv e v.2).eval x) * score e x ws := by
  induction ws with
  | nil => simp [score]
  | cons w ws ih =>
    unfold score at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, uv_umul, eval_mul, sg_mul, mul_add]
    ring

private theorem score_times (e : Env) (x : ℝ) (vs ws : Terms) :
    score e x (times vs ws) = score e x vs * score e x ws := by
  induction vs with
  | nil => simp [times, score]
  | cons v vs ih =>
    have ha (l r : Terms) : score e x (l ++ r) = score e x l + score e x r := by
      simp [score]
    change score e x ((ws.map fun w => (v.1 * w.1, umul v.2 w.2)) ++ times vs ws) = _
    rw [ha, score_row, ih, ← add_mul]
    rfl

private theorem score_factor (e : Env) (x : ℝ) (t : UP × ℤ) :
    score e x (RootTest.factor t) =
      if sg ((uv e t.1).eval x) = t.2 then 2 else 0 := by
  rcases sg_cases ((uv e t.1).eval x) with h | h | h <;>
    simp only [RootTest.factor, score] <;> split_ifs <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uv_umul, uv_one,
      eval_one, eval_mul, sg_mul, sg_one, h] <;> omega

open scoped Classical in
private theorem score_expand (e : Env) (x : ℝ) (ts : Tests) :
    score e x (RootTest.expand ts) = if Fits e ts x then 2 ^ ts.length else 0 := by
  induction ts with
  | nil => simp [Fits, RootTest.expand, score, uv_one, sg_one]
  | cons t ts ih =>
    have hf : Fits e (t :: ts) x ↔ sg ((uv e t.1).eval x) = t.2 ∧ Fits e ts x := by
      simp [Fits]
    change score e x (times (RootTest.factor t) (RootTest.expand ts)) = _
    rw [score_times, score_factor, ih, List.length_cons, pow_succ']
    by_cases h : sg ((uv e t.1).eval x) = t.2 <;> by_cases h' : Fits e ts x <;>
      simp [hf, h, h']

private theorem exact_queries (e : Env) (p : UP) (vs : Terms) :
    Exact e (queries p vs) (2 * ∑ x ∈ (uv e p).roots.toFinset, score e x vs) := by
  induction vs with
  | nil =>
    simp only [score, List.map_nil, List.sum_nil, Finset.sum_const_zero, mul_zero]
    exact exact_pureP e 0
  | cons v vs ih =>
    have h : (2 * ∑ x ∈ (uv e p).roots.toFinset, score e x (v :: vs)) =
        v.1 * tq (uv e p) (uv e v.2) + 2 * ∑ x ∈ (uv e p).roots.toFinset, score e x vs := by
      simp only [score, List.map_cons, List.sum_cons, Finset.sum_add_distrib, tq,
        ← Finset.mul_sum]
      ring
    rw [h]
    unfold queries
    rw [List.foldr_cons]
    exact (exact_tqP e p v.2).bind (ih.bind (exact_pureP e _))

theorem out_witnessP (e : Env) (p : UP) (ts : Tests) :
    Out e (witnessP p ts) true ↔ ∃ x ∈ (uv e p).roots.toFinset, Fits e ts x := by
  classical
  have hw : Exact e (witnessP p ts)
      (decide (0 < 2 * ∑ x ∈ (uv e p).roots.toFinset, score e x (RootTest.expand ts))) :=
    (exact_queries e p (RootTest.expand ts)).bind (exact_pureP e _)
  rw [hw true, eq_comm, decide_eq_true_eq]
  constructor
  · intro hp
    by_contra! h
    have hz : ∀ x ∈ (uv e p).roots.toFinset, score e x (RootTest.expand ts) = 0 := by
      intro x hx
      rw [score_expand, ite_eq_right (h x hx)]
    rw [Finset.sum_eq_zero hz, mul_zero] at hp
    exact lt_irrefl _ hp
  · rintro ⟨x, hx, hf⟩
    apply mul_pos (by norm_num)
    refine Finset.sum_pos' (fun y _ => ?_) ⟨x, hx, ?_⟩
    · rw [score_expand]
      split <;> positivity
    · rw [score_expand, ite_eq_left hf]
      positivity

end AP.Q
