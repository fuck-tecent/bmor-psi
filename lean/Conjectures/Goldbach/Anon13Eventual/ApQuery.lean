import Conjectures.Goldbach.Anon13Eventual.ApQueryDefs
import Conjectures.Goldbach.Anon13Eventual.ApRem
import Conjectures.Goldbach.Anon13Eventual.ApIndex

namespace AP.Q

open Primrec Polynomial

private theorem pr_queryDiff : Primrec queryDiff := by
  unfold queryDiff
  refine pr_bindP (pr_infP.comp Primrec.id (const true)) (Primrec₂.mk ?_)
  refine pr_bindP (pr_infP.comp fst (const false)) (Primrec₂.mk ?_)
  exact pr_pureP.comp (pr_zsub.comp (snd.comp fst) snd)

private theorem pr_queryMove : Primrec₂ queryMove := by
  refine Primrec₂.mk ?_
  unfold queryMove
  refine Primrec.ite (Primrec.eq.comp (snd.comp snd) (const 0)) (pr_pureP.comp fst) ?_
  refine pr_bindP (pr_queryDiff.comp
    (pr_umul.comp (fst.comp fst) (fst.comp (snd.comp fst)))) (Primrec₂.mk ?_)
  have hx : Primrec (fun v : (QueryState × (ℕ × ℤ)) × ℤ => v.1.1) := fst.comp fst
  have hq := fst.comp (snd.comp hx)
  have hs := fst.comp (snd.comp (snd.comp hx))
  have ht := snd.comp (snd.comp (snd.comp hx))
  exact pr_pureP.comp (pair hq
    (pair (pr_urem.comp (fst.comp hx) (pair hq (fst.comp (snd.comp fst))))
      (pair (pr_zadd.comp hs (pr_zmul.comp ht snd)) (pr_zneg.comp ht))))

private theorem pr_queryStep : Primrec queryStep :=
  pr_bindP (pr_leadP.comp (fst.comp snd)) pr_queryMove

private theorem pr_queryPush : Primrec queryPush :=
  pr_bindP Primrec.id (pr_queryStep.comp₂ .right)

theorem pr_ciP : Primrec₂ ciP := by
  refine Primrec₂.mk ?_
  have h : Primrec (fun x : UP × UP =>
      queryPush^[ubound x.2 + 1] (pureP (x.1,x.2,0,1))) :=
    nat_iterate (h := fun _ => queryPush) (succ.comp (pr_ubound.comp snd))
      (pr_pureP.comp (pair fst (pair snd (const ((0,1) : ℤ × ℤ)))))
      (pr_queryPush.comp₂ .right)
  exact pr_bindP h (Primrec₂.mk (pr_pureP.comp (fst.comp (snd.comp (snd.comp snd)))))

theorem pr_tqP : Primrec₂ tqP :=
  pr_ciP.comp₂ .left (pr_umul.comp₂ (pr_uder.comp₂ .left) .right)

private theorem exact_queryDiff (e : Env) (p q : UP) :
    Exact e (queryDiff (umul p q)) (ci (uv e p) (uv e q) + ci (uv e q) (uv e p)) := by
  rw [ci_swap, ← uv_umul]
  exact (exact_infP e _ true).bind ((exact_infP e _ false).bind (exact_pureP e _))

/-- After n more steps the signed affine expression is independent of the
remaining quotient whenever its numerator has degree less than n. -/
private theorem query_finish (e : Env) (n : ℕ) {v : Path QueryState} {p q : UP} {s t : ℤ}
    (hv : Exact e v (p,q,s,t)) (hn : uv e q ≠ 0 → (uv e q).natDegree < n) :
    Exact e (bindP (queryPush^[n] v) fun x => pureP x.2.2.1) (s + t * ci (uv e p) (uv e q)) := by
  induction n generalizing v p q s t with
  | zero =>
    have hq : uv e q = 0 := by
      by_contra h
      exact Nat.not_lt_zero _ (hn h)
    rw [hq, ci_zero_right, mul_zero, add_zero]
    exact hv.bind (exact_pureP e _)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hq : uv e q = 0
    · have hv' : Exact e (queryPush v) (p,q,s,t) := by
        refine hv.bind ((exact_leadP e q).bind ?_)
        simp only [queryMove, hq, leadingCoeff_zero, sg_zero, ite_true]
        exact exact_pureP e _
      exact ih hv' fun h => (h hq).elim
    let r := urem p (q, (uv e q).natDegree)
    let j := ci (uv e p) (uv e q) + ci (uv e q) (uv e p)
    have hv' : Exact e (queryPush v) (q,r,s + t * j,-t) := by
      refine hv.bind ((exact_leadP e q).bind ?_)
      have hsg : sg (uv e q).leadingCoeff ≠ 0 :=
        (sg_eq_zero _).not.mpr (leadingCoeff_ne_zero.mpr hq)
      simp only [queryMove, hsg, ite_false]
      exact (exact_queryDiff e p q).bind (exact_pureP e _)
    obtain ⟨hd, c, g, hc, hr⟩ := uv_urem e p q hq
    have hr' : uv e r ≠ 0 → (uv e r).natDegree < n := fun h =>
      (hd.resolve_left h).trans_le (Nat.le_of_lt_succ (hn hq))
    have hci : ci (uv e q) (uv e r) = ci (uv e q) (uv e p) := by
      unfold r
      rw [hr, ci_add, ci_scale _ _ _ hc]
    have hres := ih hv' hr'
    rw [hci, show s + t * j + -t * ci (uv e q) (uv e p) =
      s + t * ci (uv e p) (uv e q) by dsimp only [j]; ring] at hres
    exact hres

theorem exact_ciP (e : Env) (p q : UP) : Exact e (ciP p q) (ci (uv e p) (uv e q)) := by
  have h := query_finish e (ubound q + 1) (exact_pureP e ((p,q,0,1) : QueryState))
    (fun _ => Nat.lt_succ_of_le (uv_bound e q))
  rw [one_mul, zero_add] at h
  exact h

theorem exact_tqP (e : Env) (p q : UP) : Exact e (tqP p q) (tq (uv e p) (uv e q)) := by
  rw [← ci_tq, ← uv_uder, ← uv_umul]
  exact exact_ciP e _ _

end AP.Q
