import Conjectures.Erdos.Oai14Catalan.Four

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem Conjectures.Erdos.Oai14Catalan : (by
  classical
  exact
    ∀ (x y u v : ℚ) (i j : ℕ), x ≠ 0 → y ≠ 0 → |u| = 1 → |v| = 1 →
    2 ≤ i → 2 ≤ j → (i,j) ≠ (2,2) → u*x^i + v*y^j = 1 →
    (i = 2 ∧ j = 3 ∧ u*x^i = 9 ∧ v*y^j = -8) ∨ (j = 2 ∧ i = 3 ∧ v*y^j = 9 ∧ u*x^i = -8)) := by
  classical
  have global : Global Shape.Local :=
    global_of_spectral @Spectral.inequality localBridge
  apply CatalanAssembly.classify
  · exact Conjectures.Erdos.Oai14Beal
  · exact CatalanCubes.classify
  · exact CatalanFour.no_four
  · intro x y u v p hx hy hu hv hp h5 he
    obtain ⟨w,s,t,hw,hs,ht,hwt,hst,hsig⟩ :=
      CatalanReduction.clear_prime hx hy hu hv hp h5 he
    rcases hsig with e | e | e
    · exact CatalanOdd.real_plus global hw hs ht hwt hst hp h5 (Or.inl e)
    · exact CatalanOdd.real_plus global hw hs ht hwt hst hp h5 (Or.inr e)
    · exact CatalanOdd.gauss global hw hs ht hwt hst hp h5 e
