import Conjectures.Goldbach.Anon13Eventual.ApEventual
import Conjectures.Goldbach.Anon13Eventual.ApSearch
import Conjectures.Goldbach.Anon13Eventual.ApDecide
import Conjectures.Goldbach.Anon13Eventual.ApGatePR
import Conjectures.Goldbach.Anon13Eventual.ApClassify

namespace AP
open Filter Q Primrec

private abbrev Input := List ℤ × List ℤ

private def yes (p : Input) (n : ℕ) := checkC (classifyC true (p,n))
private def finished (p : Input) (n : ℕ) :=
  checkC (orC (notC (validC p)) (orC (classifyC true (p,n)) (classifyC false (p,n))))

private theorem yes_rec : Primrec₂ yes :=
  pr_checkC.comp (pr_classifyC.comp (const true) Primrec.id)

private theorem finished_rec : Primrec₂ finished :=
  pr_checkC.comp (pr_orC.comp (pr_notC.comp (pr_validC.comp fst))
    (pr_orC.comp (pr_classifyC.comp (const true) Primrec.id)
      (pr_classifyC.comp (const false) Primrec.id)))

private theorem yes_iff (c v : List ℤ) (n : ℕ) :
    yes (c,v) n = true ↔ Accept c v n := by
  rw [yes, checkC_iff, sat_yesC]

private theorem finished_iff (c v : List ℤ) (n : ℕ) :
    finished (c,v) n = true ↔ (¬ ∃ A Z : Fin c.length → ℂ, Base c v A Z) ∨
      Accept c v n ∨ Reject c v n := by
  rw [finished, checkC_iff, sat_orC, sat_notC, sat_validC, sat_orC, sat_yesC, sat_noC]

/-- Increasing bounds enumerate positive relation certificates and negative witnesses.
A failed root-system test terminates the search even off the promised domain. -/
theorem algorithm :
    ∃ alg : List ℤ × List ℤ → Bool, Computable alg ∧
    ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length →
    Rec c v u → Squarefree (charP c) →
    (alg (c,v) = true ↔ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n) := by
  have ht : ∀ p : Input, ∃ n, finished p n = true := by
    rintro ⟨c,v⟩
    simp only [finished_iff]
    exact total c v
  obtain ⟨alg,hrec,h⟩ := search yes finished yes_rec finished_rec ht
  refine ⟨alg,hrec,?_⟩
  intro c v u hc _ hu hs
  obtain ⟨n,hn,ha⟩ := h (c,v)
  rw [ha, yes_iff, ← eventually_atTop]
  refine ⟨accept_sound hu,?_⟩
  intro he
  rcases (finished_iff c v n).1 hn with hbad | hy | hn
  · exact (hbad (base_exists c v hc hs)).elim
  · exact hy
  · exact (reject_sound hu hn he).elim

end AP
