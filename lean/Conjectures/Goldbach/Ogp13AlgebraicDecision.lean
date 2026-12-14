import Mathlib
import Conjectures.Goldbach.Ogp13AlgebraicDecision.OdSolve

/- Decide the existence of a zero by testing the two lists for emptiness.
   Algebraic Skolem reduction. We clear denominators at every
   transition, then take the squared norm of the integer coordinates
   in the power basis. A tensor square yields a known order.
   A finite-window search recovers computable recurrence data.
   Integer zero sets use the effective Skolem–Mahler–Lech argument
   of Anon., OurGoldbachProofs/general-skolem-decidability, cb108ea1b.
   SzPeriod and SzLists adapt the reductions by lifesize. -/

theorem Conjectures.Goldbach.Ogp13AlgebraicDecision : (by
  classical
  exact
    let val := fun (α : ℂ) (u : List ℤ) => ∑ i ∈ Finset.range u.length, ((List.getD u i 0 : ℤ) : ℂ)*α^i
    let poly := fun (u : List ℤ) => ∑ i ∈ Finset.range u.length, Polynomial.C ((List.getD u i 0 : ℤ) : ℚ)*Polynomial.X^i
    ∃ alg : List ℤ × ℕ × List (List ℤ) × List (List ℤ) → Bool, Computable alg ∧
    ∀ (P : List ℤ) (d : ℕ) (c v : List (List ℤ)) (α : ℂ) (u : ℕ → ℂ),
    Irreducible (poly P) → val α P = 0 → 0 < d → 0 < c.length → v.length = c.length →
    (∀ i < c.length, (d : ℂ)*u i = val α (List.getD v i [])) →
    (∀ n, (d : ℂ)*u (n+c.length) = ∑ i ∈ Finset.range c.length, val α (List.getD c i []) * u (n+i)) →
    (alg (P,d,c,v) = true ↔ ∃ n, u n = 0)) := by
  classical
  obtain ⟨alg,halg,hs⟩ := Od13.solve
  let check : List ℕ × List (ℕ × ℕ) → Bool :=
    fun z => if z = ([],[]) then false else true
  have hp : Primrec check :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const ([],[])))
      (Primrec.const false) (Primrec.const true)
  refine ⟨fun x => check (alg x), hp.to_comp.comp halg, ?_⟩
  intro P d c v α u hir hz0 hd hc hv hi hu
  obtain ⟨_,hz⟩ := hs P d c v α u hir hz0 hd hc hv hi hu
  let z := alg (P,d,c,v)
  change check z = true ↔ _
  have hzero : check z = true ↔ z ≠ ([],[]) := by simp [check]
  rw [hzero]
  constructor
  · intro hne
    by_cases hf : z.1 = []
    · have hg : z.2 ≠ [] := fun h => hne (Prod.ext hf h)
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hg
      refine ⟨p.1,(hz _).mpr (.inr ⟨p,hp,0,?_⟩)⟩
      simp
    · obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ hf
      exact ⟨n,(hz _).mpr (.inl hn)⟩
  · rintro ⟨n,hn⟩ he
    have ht := (hz n).mp hn
    change n ∈ z.1 ∨ ∃ p ∈ z.2, ∃ j : ℕ, n = p.1 + p.2*j at ht
    simp [he] at ht
