import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JFinish

theorem Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, 2 ≤ x₀ ∧
    ∀ (x : ℕ) (s d : ℝ), x₀ ≤ x → 1 ≤ s → 0 ≤ d → d ≤ 1663/10000 →
      let N := 2*x
      let L := Real.log (x : ℝ)
      let t := fun v : ℝ => Real.log v / L
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let X := fun r : ℕ => (x : ℝ)/r
      let u := fun r => t (X r)
      let P := fun r : ℕ => (Finset.Icc (2 : ℕ) x).filter
        (fun p : ℕ => p.Prime ∧ X r/2 < (p : ℝ) ∧ (p : ℝ) ≤ X r)
      let m := fun r => ((P r).card : ℝ)
      let F := fun r => ∑ p ∈ P r, a (p*r)
      let B := fun r => (∑ p ∈ P r, ∑ q ∈ (P r).erase p, a (p*r)*a (q*r))/m r
      let D := fun v : ℝ => 1-Real.exp (-s*v)
      let W := fun r : ℕ => D (u r) * ∏ l ∈ r.primeFactors, D (t l)
      let R := (Finset.Icc 1 x).filter (fun r => 0 < u r ∧ u r ≤ d)
      (∑ r ∈ R, W r * (F r+B r)) ≤ C*s^2*d*((x : ℝ)/(2*L))) := by
  classical
  obtain ⟨C,hc,hm⟩ := JT.compare
  have hr := JT.cR_pos
  refine ⟨32*JT.cR*(1+C),by positivity,16,by decide,?_⟩
  intro x s d hx hs hd0 hd
  exact JT.total (x:=x) (by exact_mod_cast hx) hs hd0 hd hc hm
