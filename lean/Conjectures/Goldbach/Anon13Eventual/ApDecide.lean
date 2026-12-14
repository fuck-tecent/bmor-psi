import Conjectures.Goldbach.Anon13Eventual.ApPrimInt

namespace AP.Q
open Primrec

/- At the origin only terms with an empty variable list survive. -/
private def atZero (p : MP) : ℤ :=
  p.foldr (fun t r => if t.2 = [] then t.1 + r else r) 0

private def signZero (p : MP) : ℤ :=
  if atZero p = 0 then 0 else if 0 < atZero p then 1 else -1

def checkC (p : Cond) : Bool :=
  p.any fun c => c.all fun t => decide (signZero t.1 = t.2)

private theorem pr_atZero : Primrec atZero := by
  refine list_foldr Primrec.id (const (0 : ℤ))
    (h := fun (_ : MP) (x : (ℤ × List ℕ) × ℤ) => if x.1.2 = [] then x.1.1 + x.2 else x.2)
    (Primrec₂.mk ?_)
  exact Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd)) (const []))
    (pr_zadd.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)

private theorem pr_signZero : Primrec signZero :=
  Primrec.ite (Primrec.eq.comp pr_atZero (const 0)) (const 0)
    (Primrec.ite (pr_zlt.comp (const 0) pr_atZero) (const 1) (const (-1)))

theorem pr_checkC : Primrec checkC := by
  unfold checkC
  refine list_any Primrec.id (Primrec₂.mk ?_)
  refine list_all snd (Primrec₂.mk ?_)
  exact (Primrec.eq.comp (pr_signZero.comp (fst.comp snd)) (snd.comp snd)).decide

private theorem atZero_eq (p : MP) : (atZero p : ℝ) = ev (fun _ => 0) p := by
  induction p with
  | nil => simp [atZero, ev]
  | cons t p ih =>
    rcases t with ⟨z, l⟩
    unfold atZero ev at ih ⊢
    cases l <;> simp [ih]

private theorem signZero_eq (p : MP) : signZero p = sg (ev (fun _ => 0) p) := by
  rw [← atZero_eq]
  simp [signZero, sg]

theorem checkC_iff (p : Cond) : checkC p = true ↔ Sat (fun _ => 0) p := by
  simp only [checkC, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, signZero_eq,
    Sat, Holds]

end AP.Q
