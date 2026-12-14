import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Global

open Sphere
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.BwSphereMeanSquare : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let C2 : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
    let sing : ℕ → ℝ := fun m =>
      2 * C2 * ∏ l ∈ m.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
    ∀ b : ℕ, 2 ≤ b → ∀ C : ℝ, (b : ℝ) ^ 2 ≤ C → ∃ C₁ c X₀ : ℝ, 0 < C₁ ∧ 0 < c ∧ 16 ≤ X₀ ∧
      ∀ (X H : ℝ) (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ),
        X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
        H / C ≤ (b : ℝ) ^ h → (b : ℝ) ^ h ≤ X →
        k ≤ h → 1 ≤ min k (h - k) →
        (∀ j ∈ Finset.Icc 1 h, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1) →
        (∀ A ∈ (Finset.Icc 1 h).powersetCard k,
          let M : ℤ := M₀ + ∑ j ∈ A, u j * (b : ℤ) ^ j
          X ≤ (M : ℝ) ∧ (M : ℝ) ≤ C * X ∧ Even M) →
        let R_H : ℕ → ℕ := fun m =>
          ((Finset.Icc 2 m ×ˢ Finset.Icc 2 m).filter
            (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 = m ∧
              |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card
        let J_H : ℕ → ℝ := fun m =>
          MeasureTheory.integral
            (MeasureTheory.volume.restrict {t : ℝ | 2 ≤ t ∧ t ≤ (m : ℝ) - 2 ∧ |2 * t - (m : ℝ)| ≤ H})
            (fun t => 1 / (Real.log t * Real.log ((m : ℝ) - t)))
        let G_H : ℕ → ℝ := fun m => (R_H m : ℝ) / J_H m
        let Δ : ℝ := Real.log (H / Real.sqrt X) / Real.log X
        let ω : ℝ := if Δ = 0 then 0 else Δ / Real.log (2 / Δ)
        (((Nat.choose h k : ℝ)⁻¹) * ∑ A ∈ (Finset.Icc 1 h).powersetCard k,
          let m : ℕ := (M₀ + ∑ j ∈ A, u j * (b : ℤ) ^ j).natAbs
          (G_H m - sing m) ^ 2) ≤ C₁ * Real.exp (-c * (min k (h - k) : ℝ) * ω)) := by
  classical
  intro gr C₂ sing b hb C hc
  obtain ⟨K,d,T,hK,hd,hd',hT,hTc,hL⟩ := local_est gr b hb C hc
  obtain ⟨M,hM,hD⟩ := moment b hb C hc
  obtain ⟨Z,hZ,hp⟩ := point
  have cp : 0 < C := by nlinarith [show 2 ≤ (b:ℝ) by exact_mod_cast hb]
  let B := 300000*C+2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨Real.sqrt ((2*K)*(B^2*M)),d/256,max T Z,by positivity,by positivity,
    by linarith [le_max_left T Z],?_⟩
  intro X H h k m₀ u hx hH hHX hl hu hk hr hdig hv
  intro R_H J_H G_H Δ ω
  obtain ⟨ht,hz⟩ := max_le_iff.mp hx
  have v : Scale b C X H := ⟨hb,hc,hT.trans ht,hTc.trans ht,hH,hHX⟩
  change ∀ A ∈ layer h k, Valid C X (target b m₀ u A) at hv
  obtain ⟨n,hn,hn',hl',hu'⟩ := v.low hl hu
  have hnx : (b:ℝ)^n ≤ X :=
    (pow_le_pow_right₀ (show 1 ≤ (b:ℝ) by linarith [v.b2]) hn).trans hu
  have hs := global_sum v hk hdig hv hn hn' hK hd hd' (hL X H v ht n hl' hu' hnx)
  have hm := hD X H v h k hl hu hr m₀ u hdig hv
  have hpt (A) (hA : A ∈ layer h k) : loss H (target b m₀ u A) ≤ B^2 :=
    loss_point v (hv A hA) (hp b C X H v hz _ ((hv A hA).good v.xp))
  let R := -(d/256)*(radius h k:ℝ)*om X H
  rw [show -(d/128)*(radius h k:ℝ)*om X H = 2*R by unfold R; ring] at hs
  have hupp := restore (V:=2*K) (by positivity) hM hB hpt hs hm
  rw [layer_card] at hupp
  have hj (m : ℕ) : J_H m = J m H := by
    have he : {t : ℝ | 2 ≤ t ∧ t ≤ (m:ℝ)-2 ∧ |2*t-(m:ℝ)| ≤ H} = domain m H :=
      Set.ext fun _ => mem_domain.symm
    unfold J_H
    rw [he]
    rfl
  have hG (A) (hA : A ∈ layer h k) :
      G_H (target b m₀ u A).natAbs = G (target b m₀ u A).natAbs H := by
    unfold G_H G
    rw [hj]
    exact congrArg (fun x => x / J (target b m₀ u A).natAbs H) (count_eq v ((hv A hA).good v.xp))
  rw [← Nat.cast_sub hk,← Nat.cast_min,inv_mul_le_iff₀
    (by exact_mod_cast Nat.choose_pos hk : 0 < (h.choose k:ℝ))]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hupp
  intro A hA
  change (G_H (target b m₀ u A).natAbs - S (target b m₀ u A).natAbs)^2 = _
  rw [hG A hA]
  rfl
