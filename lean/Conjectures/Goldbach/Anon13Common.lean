import Mathlib
import Conjectures.Goldbach.Anon13Common.SmSearch

/- Anon., Effective Skolem–Mahler–Lech, sections 2 through 6.
   The two reductions of lifesize are adapted in SzPeriod and SzLists.
   SzActive supplies the missing uniform bound, including the conversion
   from subsequence indices to indices of the original recurrence.
   SmSearch combines the two certified periods by multiplication. -/

theorem Conjectures.Goldbach.Anon13Common : (by
  classical
  exact
    let R := fun (c v : List ℤ) (u : ℕ → ℤ) =>
    (∀ i < c.length, u i = List.getD v i 0) ∧
    (∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, (List.getD c i 0) * u (n+i))
    ∃ alg : (List ℤ × List ℤ) × (List ℤ × List ℤ) → Bool, Computable alg ∧
    ∀ (c v d w : List ℤ) (u z : ℕ → ℤ), 0 < c.length → v.length = c.length → R c v u →
    0 < d.length → w.length = d.length → R d w z →
    (alg ((c,v),(d,w)) = true ↔ ∃ n, u n = 0 ∧ z n = 0)) := by
  classical
  obtain ⟨C,hc,h⟩ := SkolemPeriod.from_active Sz13.active
  refine ⟨fun x => Sm13.scan (x, Sm13.cap C x),
    Sm13.scan_pr.to_comp.comp (Computable.id.pair (Sm13.cap_comp hc)), ?_⟩
  intro c v d w u z hk hv hu hl hw hz
  have h₁ := Sm13.uniform C h c v u hk hv hu.1 hu.2
  have h₂ := Sm13.uniform C h d w z hl hw hz.1 hz.2
  rw [Sm13.scan_spec]
  dsimp only [Sm13.cap]
  rw [SkolemLists.term_eq c v u hk hv hu.1 hu.2,
      SkolemLists.term_eq d w z hl hw hz.1 hz.2]
  exact Sm13.cut u z _ _ _ _ (Nat.factorial_pos _) (Nat.factorial_pos _) h₁ h₂
