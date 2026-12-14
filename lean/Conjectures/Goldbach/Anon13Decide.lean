import Mathlib
import Conjectures.Goldbach.Anon13Decide.Active
import Conjectures.Goldbach.Anon13Decide.Lists
import Conjectures.Goldbach.Anon13Decide.Radical

theorem Conjectures.Goldbach.Anon13Decide : (by
  classical
  exact
    let R := fun (c v : List ℤ) (u : ℕ → ℤ) =>
    (∀ i < c.length, u i = List.getD v i 0) ∧
    (∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, (List.getD c i 0) * u (n+i))
    ∃ alg : List ℤ × List ℤ → Bool, Computable alg ∧
    ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length → R c v u →
    (alg (c,v) = true ↔ ∃ n, u n = 0)) := by
  obtain ⟨f, hf, h⟩ := SkolemLists.of_active
    (SkBound.active SkBound.uniformRadical)
  let detect := fun p : List ℕ × List (ℕ × ℕ) => if p = ([],[]) then false else true
  have hd : Primrec detect :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const ([],[])))
      (Primrec.const false) (Primrec.const true)
  refine ⟨fun p => detect (f p), hd.to_comp.comp hf, ?_⟩
  intro c v u hc hv hu
  have hz := (h c v u hc hv hu).2
  dsimp only [detect]
  split
  next he =>
    simp only [he] at hz
    simp [hz]
  next he =>
    refine iff_of_true rfl ?_
    by_cases ha : (f (c,v)).1 = []
    · have hb : (f (c,v)).2 ≠ [] := fun hb => he (Prod.ext ha hb)
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hb
      exact ⟨p.1, (hz _).2 (.inr ⟨p,hp,0,by simp⟩)⟩
    · obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ ha
      exact ⟨n, (hz _).2 (.inl hn)⟩
