import Mathlib

theorem Conjectures.Goldbach.AgfQuatOneThreeMaximalOrderThinRayReversal : (by
  classical
  exact
    let isPosMaxPrime13 : ℤ → ℤ → ℤ → ℤ → Prop := fun y₀ y₁ y₂ y₃ =>
      0 < y₀ ∧ 0 < y₁ ∧ 0 < y₂ ∧ 0 < y₃ ∧
      Even (y₀ - y₂) ∧ Even (y₁ - y₃) ∧
      (4 : ℤ) ∣ (y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) ∧
      ((y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) / 4).natAbs.Prime
    (∃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℤ,
      isPosMaxPrime13 p₀ p₁ p₂ p₃ ∧ isPosMaxPrime13 q₀ q₁ q₂ q₃ ∧
      p₀ + q₀ = 2 ∧ p₁ + q₁ = 2 ∧ p₂ + q₂ = 2 ∧ p₃ + q₃ = 2) ∧
    (∀ k : ℤ, 2 ≤ k →
      ¬ ∃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℤ,
        isPosMaxPrime13 p₀ p₁ p₂ p₃ ∧ isPosMaxPrime13 q₀ q₁ q₂ q₃ ∧
        p₀ + q₀ = 2 ∧ p₁ + q₁ = 2 ∧ p₂ + q₂ = 2 ∧ p₃ + q₃ = 2 * k)) := by
  dsimp only
  constructor
  · refine ⟨1, 1, 1, 1, 1, 1, 1, 1, ?_⟩
    norm_num
  · rintro k hk ⟨a,b,c,d,e,f,g,h,⟨ha,hb,hc,hd,_,hbd,_,hp⟩,
      ⟨he,hf,hg,hh,_,hfh,_,hq⟩,ae,bf,cg,dh⟩
    have aux (x y z t : ℤ) (hx : x = 1) (hy : y = 1) (hz : z = 1) (ht : 0 < t)
        (ho : Even (y-t))
        (hP : ((x ^ 2 + y ^ 2 + 3 * z ^ 2 + 3 * t ^ 2) / 4).natAbs.Prime) : t = 1 := by
      subst x y z
      rw [Int.even_iff] at ho
      by_contra hn
      have hb : 3 ≤ t := by omega
      have big : 8 < 1 ^ 2 + 1 ^ 2 + 3 * 1 ^ 2 + 3 * t ^ 2 := by nlinarith
      have hm : t ^ 2 % 8 = 1 := by
        rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h|h
        · have he : t = 4 * (t / 4) + 1 := by omega
          rw [he, show (4 * (t / 4) + 1) ^ 2 = 8 * (2 * (t / 4) ^ 2 + t / 4) + 1 by ring]
          omega
        · have he : t = 4 * (t / 4) + 3 := by omega
          rw [he, show (4 * (t / 4) + 3) ^ 2 = 8 * (2 * (t / 4) ^ 2 + 3 * (t / 4) + 1) + 1 by ring]
          omega
      have huge : 2 < (1 ^ 2 + 1 ^ 2 + 3 * 1 ^ 2 + 3 * t ^ 2) / 4 := by omega
      have := hP.eq_one_or_self_of_dvd 2 (by omega)
      omega
    have dp := aux a b c d (by omega) (by omega) (by omega) hd hbd hp
    have dq := aux e f g h (by omega) (by omega) (by omega) hh hfh hq
    omega
