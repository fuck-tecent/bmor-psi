import Conjectures.TuranHypergraphs.TetrahedronWaveThreeEndpoint.Frontier
import Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination
import Conjectures.TuranHypergraphs.KostochkaLinearNonuniqueness
import Conjectures.TuranHypergraphs.FonDerFlaassNineSixteenthsBound
import Conjectures.TuranHypergraphs.BlowupDensityLifting
import Conjectures.TuranHypergraphs.TetrahedronWaveThreeEndpoint.Bound

theorem Conjectures.TuranHypergraphs.TetrahedronWaveThreeEndpoint : (by
  classical
  exact
    (∀ n : ℕ, 3 ≤ n →
      ∃ Fs : Fin (n / 2 + 1) → Finset (Finset (Fin (3 * n))),
        (∀ k : Fin (n / 2 + 1),
          (∀ e ∈ Fs k, e.card = 3) ∧
          (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ Fs k) ∧
          2 * (Fs k).card = n ^ 2 * (5 * n - 3)) ∧
        (∀ k1 k2 : Fin (n / 2 + 1), k1 ≠ k2 →
          ¬ ∃ σ : Equiv.Perm (Fin (3 * n)), Fs k2 = (Fs k1).image (fun e => e.image σ))) ∧
    (∀ (n : ℕ) (F : Finset (Finset (Fin (3 * n)))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      n ^ 2 * (5 * n - 3) < 2 * F.card →
      4 ≤ n ∧
      14 * F.card ≤ 9 * (3 * n).choose 3 ∧
      (34 ≤ 3 * n → 8 * F.card ≤ 5 * (3 * n).choose 3) ∧
      (170 ≤ 3 * n → 5 * F.card ≤ 3 * (3 * n).choose 3)) ∧
    (∀ (p q : ℕ), 0 < q → 9 * p * q + q ^ 2 < 18 * p ^ 2 →
      ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
        (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
        6 * q * F.card ≤ p * N ^ 3) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      3750 * F.card ≤ 371 * N ^ 3) ∧
    (∀ (n : ℕ) (Γ : Fin (3 * n) → Fin (3 * n) → Prop) (V0 V1 V2 : Finset (Fin (3 * n))),
      (∀ u, ¬ Γ u u) → (∀ u v, Γ u v → ¬ Γ v u) →
      V0.card = n → V1.card = n → V2.card = n →
      Disjoint V0 V1 → Disjoint V1 V2 → Disjoint V2 V0 →
      V0 ∪ V1 ∪ V2 = Finset.univ →
      (∀ u v : Fin (3 * n),
        ((Γ u v ∨ Γ v u) ↔ ¬ ((u ∈ V0 ∧ v ∈ V0) ∨ (u ∈ V1 ∧ v ∈ V1) ∨ (u ∈ V2 ∧ v ∈ V2)))) →
      let FDF : Finset (Finset (Fin (3 * n))) :=
        ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      2 * FDF.card ≤ n ^ 2 * (5 * n - 3)) ∧
    (∀ (N : ℕ) (Γ : Fin N → Fin N → Prop),
      (∀ u, ¬ Γ u u) → (∀ u v, Γ u v → ¬ Γ v u) →
      let FDF : Finset (Finset (Fin N)) :=
        ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      let arcs : ℕ :=
        (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p => Γ p.1 p.2)).card
      32 * FDF.card + 16 * arcs ≤ 3 * N ^ 3)) := by
  classical
  have hcl := ChungLuBoundAux.cl_finite_and_density_bound
  have hlift := Conjectures.TuranHypergraphs.BlowupDensityLifting.2
  have hcubic : ∀ (p q : ℕ), 0 < q → 9 * p * q + q ^ 2 < 18 * p ^ 2 →
      ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
        (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
        6 * q * F.card ≤ p * N ^ 3 := by
    intro p q hq hpq N F hF3 hK4
    obtain ⟨N0, hN0⟩ := hcl.2.2.2 p q hq hpq
    exact hlift 4 p q N0 (by decide) hq hN0 N F hF3 hK4
  refine ⟨Conjectures.TuranHypergraphs.KostochkaLinearNonuniqueness, ?_, hcubic, ?_, ?_, ?_⟩
  · intro n F hF3 hK4 hgt
    have htfe := TetW3Frontier.frontier_needed n F hF3 hK4 hgt
    refine ⟨htfe.1, htfe.2, ?_, ?_⟩
    · intro h34; exact hcl.2.1 (3 * n) F h34 hF3 hK4
    · intro h170; exact hcl.2.2.1 (3 * n) F h170 hF3 hK4
  · intro N F hF3 hK4
    exact hcubic 371 625 (by decide) (by decide) N F hF3 hK4
  · intro n Γ V0 V1 V2 hirr hasym h0 h1 h2 h01 h12 h20 hcov htri
    exact (Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination.2
      n Γ V0 V1 V2 hirr hasym h0 h1 h2 h01 h12 h20 hcov htri).2.1
  · exact Conjectures.TuranHypergraphs.FonDerFlaassNineSixteenthsBound.1
