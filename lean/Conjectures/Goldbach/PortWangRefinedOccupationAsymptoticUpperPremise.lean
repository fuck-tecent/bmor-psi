import Mathlib
import Main
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.StarComplete
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.Result
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise.BrickFinish

/-! Upper bounds on all occupation classes. A common odd stopping rule
keeps the modulus factors inside the dispersion range. The terms it
discards are charged using exact integer sums.

Uses and adapts work of logtrusoul and other contributors in
PortWangSieveSbbSameBandPairLowerPremise, RoughSemiprimeJointTenth and
WeakChenLi2026S2SieveLower, Goldbach-Proofs,
a36f7497e246372e0ed98906f9b0f1eef76e8cfe, Apache-2.0. -/

theorem Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
      if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
      else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
      else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
      else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
      else 4
    let occupation : ℕ → ℕ → List ℕ := fun N m =>
      let c := m.primeFactorsList.map (factorClass N)
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
    let applies : ℕ → ℕ → Prop := fun N p =>
      let m := N - p
      p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
        ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)
    let normalized : (ℕ × List ℕ) → ℕ → ℝ := fun c N =>
      ((Finset.range N).filter (fun p =>
        applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = c)).card / H N
    let compositions : ℕ → ℕ → List (List ℕ) := fun total width =>
      (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
        (fun t => if t = 0 then [[]] else [])
        (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
        width) total
    let cases : List (ℕ × List ℕ) :=
      (List.range 9).flatMap (fun k => (compositions (k + 3) 5).map (k + 3, ·))
    let endpoints : Array ℕ := #[2880, 4960, 6250, 7424, 9280, 32000]
    let mass : ℕ → List ℕ → ℝ := fun rank v =>
      let d := rank - 1
      let slots := ([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i)
      let slot : Fin (d + 1) → ℕ := fun i => slots[i.val]?.getD 0
      let band : ℕ → Set ℝ := fun g =>
        Set.Ico ((endpoints[g]?.getD 0 : ℝ) / 32000) ((endpoints[g + 1]?.getD 0 : ℝ) / 32000)
      let region : Set (Fin d → ℝ) :=
        {t | (∀ i : Fin d, t i ∈ band (slot i.castSucc)) ∧
          1 - (∑ i, t i) ∈ band (slot (Fin.last d))}
      ∫ t in region, (∏ i, 1 / t i) * (1 / (1 - ∑ i, t i))
    show Prop from
      ∀ c ∈ cases, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        normalized c N ≤
          (678273257 / 100000000 : ℝ) * mass c.1 c.2 / ((c.2.map Nat.factorial).prod : ℝ) + ε) := by

  exact OC.result (OC.brick_ready (OC.High.ready OC.Star.feasible))
