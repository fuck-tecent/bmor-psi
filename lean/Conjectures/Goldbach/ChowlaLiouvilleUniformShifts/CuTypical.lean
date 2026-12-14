import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTypicalCore
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuMinor
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuLongMajor
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuShortMajor


open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

theorem major_arc_chowla_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A0 C_beta A_maj : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hCb : 0 ≤ C_beta) (hAmaj : 1 ≤ A_maj) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ X →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_maj + 5) ≤ ((M * N : ℕ) : ℝ) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (∀ i : Fin k, ∃ j₀, P.pool i = ChowlaPoolTypeI.poolH ε H j₀) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖majSum P h M N ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 16))⌋₊ j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  obtain ⟨H₁, h₁, hl⟩ := major_arc_long hGRH hε0 hε1 hA0 hCb hAmaj hk
  obtain ⟨H₂, _, hs⟩ := major_arc_short hGRH hε0 hε1 hA0 hCb hAmaj hk
  refine ⟨max H₁ H₂, le_trans h₁ (le_max_left _ _), ?_⟩
  intro H X h M N P β j hH hd hh hu hx hxlo hm hn hmn hlo hmlo hnlo hp hv hv₀ hr hb hc
  rcases le_total (M * N) h with he | he
  · exact hl H X h M N P β j ((le_max_left _ _).trans hH) hd hh hu hx hxlo hm hn
      hmn hlo he hmlo hnlo hv hv₀ hr hb hc
  · exact hs H X h M N P β j ((le_max_right _ _).trans hH) hd hh hu hx hxlo hm hn
      hmn hlo he hmlo hnlo hp hv hv₀ hr hb hc

theorem typical :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
        let L := Real.log (H : ℝ)
        let typ := fun n : ℕ => 3 * k ≤ ((range (ChowlaPoolTypeI.poolB ε H)).filter
          (fun j => ChowlaPoolTypeI.hitH ε H j n)).card
        ∀ (X h : ℕ), h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
          (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        ∀ b : Bool,
          |∑ n ∈ (Ioo 0 X).filter (fun n =>
            n.Coprime h ∧ typ (n - h) ∧ (b = true → ¬ typ n)),
            (liouville n : ℝ) * (liouville (n - h) : ℝ)| ≤
            4 * (X : ℝ) / L ^ (max A 10 + 4) :=
  typical_core CU.major_arc_chowla_bound CU.minor_arc_chowla_bound

end CU
