import Mathlib
import Conjectures.Goldbach.BwShortPrimeGrhApprox.Approx
import Conjectures.Goldbach.BwShortPrimeGrhApprox.Arcs
import Conjectures.Goldbach.BwShortPrimeGrhApprox.Energy
import Conjectures.Goldbach.BwShortPrimeGrhApprox.Envelope
import Conjectures.Goldbach.BwShortPrimeGrhApprox.TwistsFourier

open BWA BW Finset


set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.BwShortPrimeGrhApprox : (by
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
          (fun α => (A₀ α : ℂ) * e (-(d : ℝ) * α))‖ ≤ C₁ * D d)) := by
  intro gr e₀ D₀ C hc
  obtain ⟨K,hK,ha⟩ := getApprox gr C hc
  obtain ⟨L,Y,hL,hY,hu⟩ := arcs C K hc hK ha
  obtain ⟨F,Z,hF,hZ,hv⟩ := energyOfBounds C hc (energyBounds C hc)
  refine ⟨6,L+F,max Y Z,by norm_num,by positivity,hY.trans (le_max_left ..),?_⟩
  intro X H hx hs hb i j k l hi hij hj hk hkl hl hI hJ I J U Q₀ P₀ V₀ B₀ A₁ A₀
  obtain ⟨hy,hz⟩ := max_le_iff.mp hx
  have hx0 : 0 < X := by linarith
  have hh : 0 < H := (Real.sqrt_pos.2 hx0).trans_le hs
  have cp : 0 < C := by linarith
  have oi : OK C X H I := ⟨i,j,rfl,hi,hij,(Nat.le_floor_iff (by positivity)).mp hj,
    by simpa only [I,Nat.card_Icc,show j+1-i=j-i+1 by omega] using hI⟩
  have oj : OK C X H J := ⟨k,l,rfl,hk,hkl,(Nat.le_floor_iff (by positivity)).mp hl,
    by simpa only [J,Nat.card_Icc,show l+1-k=l-k+1 by omega] using hJ⟩
  have beq : B₀ = fun x => (H:ℂ)⁻¹ * (P I x * P J x - M H I J x) := by
    unfold M c
    simp only [div_pow, Complex.ofReal_div, Complex.ofReal_pow]
    rfl
  have aeq : A₀ = fun x => (A H I x + A H J x) / 2 := by
    unfold A c
    simp only [div_pow]
    rfl
  rw [beq,aeq]
  have av (d : ℤ) := average H I J d _ _ (le_refl _) (hv X H hz hs hb I oi d) (hv X H hz hs hb J oj d)
  refine ⟨?_,envelope H hh I J,?_,?_⟩
  · intro x
    have he : Real.log X ^ (6:ℝ) = Real.log X ^ (6:ℕ) := by norm_cast
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,he,inv_mul_le_iff₀ hh]
    apply (hu X H hy hs hb I J oi oj x).trans
    calc
      _ ≤ (L+F) * Real.log X ^ 6 * H * Real.sqrt X := by gcongr; linarith
      _ = _ := by dsimp [U]; field_simp
  · have ha := av 0
    simp only [Int.cast_zero,neg_zero,zero_mul,show e 0 = 1 by simp [e],mul_one,ite_true] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith)))
  · intro d hd
    have ha := av d
    rw [if_neg hd] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans ha) hF))
