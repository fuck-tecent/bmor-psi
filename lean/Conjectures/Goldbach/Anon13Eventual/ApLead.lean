import Conjectures.Goldbach.Anon13Eventual.ApCoeff
import Conjectures.Goldbach.Anon13Eventual.ApPath
import Conjectures.Goldbach.Anon13Eventual.ApSign
import Conjectures.Goldbach.Anon13Eventual.ApPrimInt

namespace AP.Q
open Primrec Polynomial

/- Each coefficient test keeps the lower-degree path only on its zero branch.
The two other branches finish with the current degree and its sign. -/
private def advance (p : UP) (r : Path (ℕ × ℤ) × ℕ) : Path (ℕ × ℤ) :=
  bindP (readP (ucoef p r.2)) fun s =>
    if s = 0 then r.1 else pureP (r.2, s)

private def stage (p : UP) (n : ℕ) : Path (ℕ × ℤ) :=
  (List.range n).foldl (fun r i => advance p (r,i)) (pureP (0,0))

def leadP (p : UP) : Path (ℕ × ℤ) := stage p (ubound p + 1)

def infP (p : UP) (b : Bool) : Path ℤ :=
  bindP (leadP p) fun r => pureP (if b then r.2 else (-1)^r.1 * r.2)

private theorem pr_advance : Primrec₂ advance := by
  refine Primrec₂.mk ?_
  unfold advance
  refine pr_bindP (pr_readP.comp (pr_ucoef.comp fst (snd.comp snd))) (Primrec₂.mk ?_)
  exact Primrec.ite (Primrec.eq.comp snd (const 0))
    (fst.comp (snd.comp fst)) (pr_pureP.comp (pair (snd.comp (snd.comp fst)) snd))

theorem pr_leadP : Primrec leadP :=
  list_foldl (list_range.comp (Primrec.succ.comp pr_ubound)) (const (pureP (0,0))) pr_advance

private theorem pr_signPower : Primrec (fun n : ℕ => (-1 : ℤ)^n) := by
  have h : Primrec₂ (fun (_ : ℕ) (z : ℤ) => z * (-1)) :=
    pr_zmul.comp₂ .right (.const (-1))
  refine (nat_rec₁ 1 h).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun z : ℤ => z * (-1)) ih).trans (pow_succ _ _).symm

theorem pr_infP : Primrec₂ infP := by
  refine Primrec₂.mk ?_
  unfold infP
  refine pr_bindP (pr_leadP.comp fst) (Primrec₂.mk ?_)
  exact pr_pureP.comp (Primrec.ite (Primrec.eq.comp (snd.comp fst) (const true))
    (snd.comp snd) (pr_zmul.comp (pr_signPower.comp (fst.comp snd)) (snd.comp snd)))

private theorem exact_stage (e : Env) (p : UP) (n : ℕ) (hn : (uv e p).natDegree < n) :
    Exact e (stage p n) ((uv e p).natDegree, sg (uv e p).leadingCoeff) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stage, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, advance]
    refine (exact_readP e _).bind ?_
    dsimp only
    rw [ev_ucoef]
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with hd | hd
    · rw [← hd, coeff_natDegree]
      split
      · rename_i hs
        have hz := leadingCoeff_eq_zero.mp ((sg_eq_zero _).mp hs)
        rw [hz, natDegree_zero, leadingCoeff_zero, sg_zero]
        exact exact_pureP e (0,0)
      · exact exact_pureP e _
    · rw [coeff_eq_zero_of_natDegree_lt hd, sg_zero, ite_eq_left rfl]
      exact ih hd

theorem exact_leadP (e : Env) (p : UP) :
    Exact e (leadP p) ((uv e p).natDegree, sg (uv e p).leadingCoeff) :=
  exact_stage e p _ (Nat.lt_succ_of_le (uv_bound e p))

theorem exact_infP (e : Env) (p : UP) (b : Bool) :
    Exact e (infP p b) (infSign (uv e p) b) :=
  (exact_leadP e p).bind (exact_pureP e _)

end AP.Q
