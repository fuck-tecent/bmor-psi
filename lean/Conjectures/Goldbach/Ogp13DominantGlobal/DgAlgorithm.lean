import Conjectures.Goldbach.Ogp13DominantTail.OgTotal
import Conjectures.Goldbach.Ogp13DominantGlobal.DgCorrect
import Conjectures.Goldbach.Ogp13DominantTail.OgQPR
import Conjectures.Goldbach.Ogp13DominantTail.OgQHas
import Conjectures.Goldbach.Anon13Eventual.ApSearch
import Conjectures.Goldbach.Anon13Eventual.ApDecide

/- Adapted from Ogp13DominantTail.OgAlgorithm (Apache-2.0).
Use the uniform effective estimate also for the qualitative bound. -/
namespace OG.Effective
open Filter AP.Q Primrec

private def yes (p : Input) (n : ℕ) := checkC (Q.hasC 1 (p,n))
private def finished (p : Input) (n : ℕ) :=
  checkC (orC (notC (Q.hasC 0 (p,0))) (orC (Q.hasC 1 (p,n)) (Q.hasC 2 (p,n))))

private theorem yes_rec : Primrec₂ yes :=
  pr_checkC.comp (Q.pr_hasC.comp (const 1) Primrec.id)

private theorem finished_rec : Primrec₂ finished :=
  pr_checkC.comp (pr_orC.comp (pr_notC.comp (Q.pr_hasC.comp (const 0) (Primrec.fst.pair (const 0))))
    (pr_orC.comp (Q.pr_hasC.comp (const 1) Primrec.id) (Q.pr_hasC.comp (const 2) Primrec.id)))

private theorem yes_iff (p : Input) (M : ℕ) : yes p M = true ↔ Has 1 M p := by
  rw [yes,checkC_iff,Q.sat_hasC]

private theorem finished_iff (p : Input) (M : ℕ) :
    finished p M = true ↔ (¬ Has 0 0 p) ∨ Has 1 M p ∨ Has 2 M p := by
  rw [finished,checkC_iff,sat_orC,sat_notC,Q.sat_hasC,sat_orC,Q.sat_hasC,Q.sat_hasC]

/-- The finite real sentences determine an increasing search for either outcome.
Failure to find a valid presentation at all is decidable and also ends the search. -/
theorem algorithm (hpow : APos.PowerEstimate) :
    ∃ alg : Input → Bool, Computable alg ∧
    ∀ (P : List ℤ) (l r : ℤ) (d : ℕ) (c v : Data) (α : ℝ) (u : ℕ → ℝ),
      Irreducible (poly P) → Root P l r d α → (∀ x, Root P l r d x → x = α) →
      0 < d → 0 < c.length → v.length = c.length →
      Rec α d c v u → Promise u →
      (alg (P,l,r,d,c,v) = true ↔ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n) := by
  have ht : ∀ p : Input, ∃ n, finished p n = true := by
    intro p
    simp only [finished_iff]
    exact total p
  obtain ⟨alg,hrec,h⟩ := AP.search yes finished yes_rec finished_rec ht
  refine ⟨alg,hrec,?_⟩
  intro P l r d c v α u hp ha huniq hd hk _ hu hpr
  obtain ⟨n,hn,hres⟩ := h (P,l,r,d,c,v)
  rw [hres, yes_iff, ← eventually_atTop]
  refine ⟨yes_sound hpow hp ha huniq hd hk hu,?_⟩
  intro he
  rcases (finished_iff _ n).1 hn with hbad | hy | hn
  · exact (hbad (has_valid hp ha hd hk hu hpr)).elim
  · exact hy
  · exact (no_sound hpow hp ha huniq hd hk hu hn he).elim

end OG.Effective
