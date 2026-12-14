import Conjectures.Goldbach.BwFourShiftFixedBox.Transfer

namespace FourBox

def ShortPrime : Prop := (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let D : ℤ → ℝ := fun d =>
      if d = 0 then 0
      else ∏ l ∈ d.natAbs.primeFactors.filter (fun l => 2 < l), (1 + 1 / ((l : ℝ) - 2))
    ∀ C : ℝ, 4 ≤ C → ∃ B C₁ X₀ : ℝ, 0 < B ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      ∀ X H : ℝ, X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
      ∀ i₁ i₂ j₁ j₂ : ℕ, 2 ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ Nat.floor (C * X) →
        2 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ Nat.floor (C * X) →
        ((i₂ - i₁ + 1 : ℕ) : ℝ) ≤ C * H → ((j₂ - j₁ + 1 : ℕ) : ℝ) ≤ C * H →
        let I := Finset.Icc i₁ i₂
        let J := Finset.Icc j₁ j₂
        let U : ℝ := H / Real.sqrt X
        let Q : ℕ := Nat.floor (H ^ ((1 : ℝ) / 4))
        let P_sum : Finset ℕ → ℝ → ℂ := fun S α =>
          ∑ p ∈ S.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)
        let V_sum : Finset ℕ → ℝ → ℂ := fun S α => ∑ m ∈ S, e ((m : ℝ) * α)
        let B₀ : ℝ → ℂ := fun α => ((H : ℂ)⁻¹) * (P_sum I α * P_sum J α -
          ∑ q ∈ Finset.Icc 1 Q, (((ArithmeticFunction.moebius q : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) ^ 2)) : ℂ) *
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              V_sum I (α - (a : ℝ) / (q : ℝ)) * V_sum J (α - (a : ℝ) / (q : ℝ)))
        let A_set : Finset ℕ → ℝ → ℝ := fun S α => (H⁻¹) * (‖P_sum S α‖ ^ 2 +
          ∑ q ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius q : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) ^ 2)) *
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖V_sum S (α - (a : ℝ) / (q : ℝ))‖ ^ 2)
        let A₀ : ℝ → ℝ := fun α => (A_set I α + A_set J α) / 2
        (∀ α : ℝ, ‖B₀ α‖ ≤ C₁ * (Real.log X) ^ B * H / U) ∧
        (∀ α : ℝ, ‖B₀ α‖ ≤ A₀ α) ∧
        (‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun α => (A₀ α : ℂ))‖ ≤ C₁ * Real.log X) ∧
        (∀ d : ℤ, d ≠ 0 → ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun α => (A₀ α : ℂ) * e (-(d : ℝ) * α))‖ ≤ C₁ * D d))

set_option maxHeartbeats 2000000 in
theorem reduction (hshort : ShortPrime) : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    ∀ b : ℕ, 2 ≤ b → ∀ C : ℝ, (b : ℝ) ^ 2 ≤ C → ∃ C₁ c X₀ : ℝ, 0 < C₁ ∧ 0 < c ∧ 16 ≤ X₀ ∧
      ∀ (X H : ℝ) (n t : ℕ) (m₀ : ℤ) (u : ℕ → ℤ) (i₁ i₂ j₁ j₂ : ℕ),
        X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
        H / C ≤ (b : ℝ) ^ n → (b : ℝ) ^ n ≤ C * H →
        t ≤ n → 4 ≤ min t (n - t) →
        (∀ j ∈ Finset.Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1) →
        2 ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ Nat.floor (C * X) →
        2 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ Nat.floor (C * X) →
        ((i₂ - i₁ + 1 : ℕ) : ℝ) ≤ C * H → ((j₂ - j₁ + 1 : ℕ) : ℝ) ≤ C * H →
        let I := Finset.Icc i₁ i₂
        let J := Finset.Icc j₁ j₂
        let Q : ℕ := Nat.floor (H ^ ((1 : ℝ) / 4))
        let P_sum : Finset ℕ → ℝ → ℂ := fun S α =>
          ∑ p ∈ S.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)
        let V_sum : Finset ℕ → ℝ → ℂ := fun S α => ∑ m ∈ S, e ((m : ℝ) * α)
        let B₀ : ℝ → ℂ := fun α => ((H : ℂ)⁻¹) * (P_sum I α * P_sum J α -
          ∑ q ∈ Finset.Icc 1 Q, (((ArithmeticFunction.moebius q : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) ^ 2)) : ℂ) *
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              V_sum I (α - (a : ℝ) / (q : ℝ)) * V_sum J (α - (a : ℝ) / (q : ℝ)))
        let Δ : ℝ := Real.log (H / Real.sqrt X) / Real.log X
        let ω : ℝ := if Δ = 0 then 0 else Δ / Real.log (2 / Δ)
        (((Nat.choose n t : ℝ)⁻¹) * ∑ A ∈ (Finset.Icc 1 n).powersetCard t,
          ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
            (fun α => B₀ α * e (-(((m₀ + ∑ j ∈ A, u j * (b : ℤ) ^ j : ℤ) : ℝ) * α)))‖ ^ 2) ≤
          C₁ * Real.exp (-c * (min t (n - t) : ℝ) * ω)) := by
  classical
  intro grh e b hb C hC
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  obtain ⟨B,P,X₀,hB,hP,hX₀,hh⟩ := hshort grh C (by nlinarith)
  obtain ⟨K,c,hK,hc,ht⟩ := transfer hb hC hB hP
  refine ⟨K,c,max X₀ (C^4),hK,hc,hX₀.trans (le_max_left _ _),?_⟩
  intro X H n t m u i₁ i₂ j₁ j₂ hX hH hHX hlo hhi htn hr hu hi hi' hi'' hj hj' hj'' hI hJ
  intro I J Q ps vs f Δ ω
  have hx := (le_max_left _ _).trans hX
  have hx' := (le_max_right _ _).trans hX
  let As := fun (S : Finset ℕ) (α : ℝ) => H⁻¹ * (‖ps S α‖ ^ 2 +
          ∑ q ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius q : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) ^ 2)) *
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖vs S (α - (a : ℝ) / (q : ℝ))‖ ^ 2)
  let A := fun α => (As I α + As J α) / 2
  have hps (S) : Continuous (ps S) := by unfold ps e; fun_prop
  have hvs (S) : Continuous (vs S) := by unfold vs e; fun_prop
  have hAs (S) : Continuous (As S) := by unfold As; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨hs,ha,h0,hd⟩ := hh X H hx hH hHX i₁ i₂ j₁ j₂ hi hi' hi'' hj hj' hj'' hI hJ
  rw [← Nat.cast_sub htn,← Nat.cast_min]
  apply ht X H n t m u (hX₀.trans hx) hx' hH hHX hlo hhi htn hr hu A f hA hf hs ha h0
  intro d hd'
  unfold cf
  simp only [neg_mul] at hd
  exact hd d hd'
end FourBox
