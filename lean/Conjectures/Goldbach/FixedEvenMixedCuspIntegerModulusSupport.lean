import Mathlib
open Finset

theorem Conjectures.Goldbach.FixedEvenMixedCuspIntegerModulusSupport : (by
  classical
  exact ∀ (r u r' b : ℤ), 1 < r → 0 < u → r*r'-u*b = 1 →
    let Rep := fun (c a d : ℤ) =>
      ∃ α β γ δ : ℤ, (r*u) ∣ γ ∧ α*δ-β*γ=1 ∧
        α+β*u=a ∧ γ+δ*u=c ∧ γ*b+δ*r*r'=r*d
    ∀ c : ℤ, 0 < c →
      (∀ a d : ℤ, (Rep c a d ↔ u ∣ c ∧ c ∣ r*a*d-1)) ∧
      ((∃ a d : ℤ, Rep c a d) ↔ u ∣ c ∧ Int.gcd c r = 1)) := by
  intro r u r' b _ _ h
  dsimp only
  intro c _
  suffices he : ∀ a d : ℤ,
      (∃ α β γ δ : ℤ, (r*u) ∣ γ ∧ α*δ-β*γ=1 ∧
        α+β*u=a ∧ γ+δ*u=c ∧ γ*b+δ*r*r'=r*d) ↔ u ∣ c ∧ c ∣ r*a*d-1 by
    refine ⟨he,?_⟩
    constructor
    · rintro ⟨a,d,had⟩
      obtain ⟨hu,k,hk⟩ := (he a d).mp had
      refine ⟨hu,Int.isCoprime_iff_gcd_eq_one.mp ⟨-k,a*d,?_⟩⟩
      linear_combination hk
    · rintro ⟨hu,hg⟩
      obtain ⟨x,y,hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
      refine ⟨y,1,(he _ _).mpr ⟨hu,-x,?_⟩⟩
      linear_combination hxy
  intro a d
  constructor
  · rintro ⟨α,β,γ,δ,hg,hdet,ha,hc,hd⟩
    have hh : δ+b*c = r*d := by linear_combination hd - δ*h - b*hc
    refine ⟨?_,β+a*b,?_⟩
    · rw [← hc]
      exact dvd_add ((dvd_mul_left _ _).trans hg) (dvd_mul_left _ _)
    · rw [show r*a*d = a*(r*d) by ring,← hh,← ha,← hc]
      linear_combination hdet
  · rintro ⟨⟨m,hm⟩,k,hk⟩
    let δ := r*d-b*c
    let β := k-a*b
    refine ⟨a-β*u,β,c-δ*u,δ,?_,?_,by ring,by ring,?_⟩
    · refine ⟨m*r'-d,?_⟩
      unfold δ
      rw [hm]
      linear_combination -u*m*h
    · unfold β δ
      linear_combination hk
    · unfold δ
      linear_combination (r*d-b*c)*h
