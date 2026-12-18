import Mathlib
import Conjectures.TuranHypergraphs.EvenFiveCliqueEndpoint
import Conjectures.TuranHypergraphs.FiveCliqueSharperDensityBound
import Conjectures.TuranHypergraphs.GridGraphOddSharpCovers
import Conjectures.TuranHypergraphs.ProjectivePlaneNonrepresentability
import Conjectures.TuranHypergraphs.ExtremalCoversFourThreeFree
import Conjectures.TuranHypergraphs.FiveCliqueCodegreeLowerBound
import Conjectures.TuranHypergraphs.OrderNineSteinerUniqueness
import Conjectures.TuranHypergraphs.BlowupDensityLifting

theorem Conjectures.TuranHypergraphs.FiveCliqueWaveThreeEndpoint : (by
  classical
  exact
    (∀ (n : ℕ) (F : Finset (Finset (Fin (2 * n)))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (2 * n)), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      n ^ 2 * (n - 1) < F.card →
      5 ≤ n ∧
      (45 ≤ 2 * n → 6 * F.card ≤ 5 * (2 * n).choose 3) ∧
      (77 ≤ 2 * n → 100 * F.card ≤ 83 * (2 * n).choose 3)) ∧
    (∀ (p q : ℕ), 0 < q → 35 * p * q + 12 * q ^ 2 < 60 * p ^ 2 →
      ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
        (∀ e ∈ F, e.card = 3) →
        (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
        6 * q * F.card ≤ p * N ^ 3) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      600 * F.card ≤ 83 * N ^ 3) ∧
    (∀ r : ℕ, 1 ≤ r →
      ∃ C : Finset (Finset (Fin (8 * r + 1))),
        C ⊆ (Finset.univ : Finset (Fin (8 * r + 1))).powersetCard 3 ∧
        (∀ S ∈ (Finset.univ : Finset (Fin (8 * r + 1))).powersetCard 5, ∃ e ∈ C, e ⊆ S) ∧
        6 * C.card = (8 * r + 1) * (4 * r) * (4 * r - 2) ∧
        C.card < (4 * r + 1).choose 3 + (4 * r).choose 3) ∧
    (∃ C : Finset (Finset (Fin 13)),
      C ⊆ (Finset.univ : Finset (Fin 13)).powersetCard 3 ∧
      (∀ S ∈ (Finset.univ : Finset (Fin 13)).powersetCard 5, ∃ e ∈ C, e ⊆ S) ∧
      C.card = 52 ∧
      (∀ G : Fin 13 → Fin 13 → Prop, (∀ x, ¬ G x x) → (∀ x y, G x y → G y x) →
        C ≠ ((Finset.univ : Finset (Fin 13)).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v)))) ∧
    (∀ (N : ℕ) (G : Fin N → Fin N → Prop), (∀ x, ¬ G x x) → (∀ x y, G x y → G y x) →
      let Mono : Finset (Finset (Fin N)) :=
        ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))
      ∀ Q ∈ (Finset.univ : Finset (Fin N)).powersetCard 4, (Q.powersetCard 3 ∩ Mono).card ≠ 3) ∧
    (∀ (N d : ℕ) (F : Finset (Finset (Fin N))), 77 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
      (∀ u v : Fin N, u ≠ v →
        d ≤ ((Finset.univ : Finset (Fin N)).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin N)) ∈ F)).card) →
      100 * d ≤ 83 * (N - 2)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ F : Finset (Finset (Fin (3 * m))),
        (∀ e ∈ F, e.card = 3) ∧
        (∀ S : Finset (Fin (3 * m)), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) ∧
        ∀ u v : Fin (3 * m), u ≠ v →
          2 * m - 2 ≤ ((Finset.univ : Finset (Fin (3 * m))).filter (fun w =>
            w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin (3 * m))) ∈ F)).card) ∧
    (∀ C : Finset (Finset (Fin 9)),
      C ⊆ (Finset.univ : Finset (Fin 9)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      C.card = 12 →
      (∀ v : Fin 9, (C.filter (fun e => v ∈ e)).card = 4) ∧
      (∀ u v : Fin 9, u ≠ v → (C.filter (fun e => u ∈ e ∧ v ∈ e)).card = 1))) := by
  classical
  have hSharp := Conjectures.TuranHypergraphs.FiveCliqueSharperDensityBound
  have hBlow := Conjectures.TuranHypergraphs.BlowupDensityLifting
  have hCodeg := Conjectures.TuranHypergraphs.FiveCliqueCodegreeLowerBound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n F h3 hK5 hbig
    have hEven := Conjectures.TuranHypergraphs.EvenFiveCliqueEndpoint n
    dsimp only at hEven
    refine ⟨(hEven.2.2.2 F ⟨h3, hK5⟩ hbig).1, ?_, ?_⟩
    · intro h45
      exact hSharp.2.1 (2 * n) F h45 h3 hK5
    · intro h77
      exact hSharp.2.2.1 (2 * n) F h77 h3 hK5
  · intro p q hq hquad N F h3 hK5
    obtain ⟨N0, hN0⟩ := hSharp.2.2.2 p q hq hquad
    exact hBlow.2 5 p q N0 (by omega) hq hN0 N F h3 hK5
  · intro N F h3 hK5
    exact hBlow.2 5 83 100 77 (by omega) (by omega)
      (fun M hM H hH3 hHK5 => hSharp.2.2.1 M H hM hH3 hHK5) N F h3 hK5
  · intro r hr
    obtain ⟨C, h1, h2, h3, h4, _⟩ := Conjectures.TuranHypergraphs.GridGraphOddSharpCovers.2 r hr
    exact ⟨C, h1, h2, h3, h4⟩
  · obtain ⟨C, h1, h2, h3, _, h5⟩ := Conjectures.TuranHypergraphs.ProjectivePlaneNonrepresentability
    exact ⟨C, h1, h2, h3, h5⟩
  · exact Conjectures.TuranHypergraphs.ExtremalCoversFourThreeFree.2.2
  · intro N d F h77 h3 hK5 hmin
    have h83 := hSharp.2.2.1 N F h77 h3 hK5
    have hAvg := hCodeg.1 N d 83 100 F (by omega) h3
    dsimp only at hAvg
    exact (hAvg.2 hmin).2 h83
  · exact hCodeg.2
  · exact Conjectures.TuranHypergraphs.OrderNineSteinerUniqueness
