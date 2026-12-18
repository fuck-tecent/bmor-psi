import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
open Real MeasureTheory Filter Set
noncomputable section
namespace Shift18

def Projected (G : ℂ → ℂ) (K : ℕ) (c y b : ℝ) : Prop :=
  IntegrableOn (fun σ : ℝ => T (l G K) (σ/Real.log K) (actual G K c y σ)) seg ∧
    b * Real.log K ≤ ‖∫ σ in seg, e (4*σ)* T (l G K) (σ/Real.log K) (actual G K c y σ)‖

def Projection (G : ℂ → ℂ) : Prop :=
  ∀ u : ℝ, wave (fun _ => 1) 0 (-2*u) ≠ 0 →
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ d : ℝ, 0 < d → ∀ᶠ K : ℕ in atTop,
      ∀ c y : ℝ, base K+20 ≤ c → c ≤ base K+(K:ℝ)/10 → d*K ≤ y → y ≤ K →
      Real.log K/3 ≤ Real.log K-b y → Real.log K ≤ l G K → l G K ≤ 3*Real.log K →
      |l G K - 4*(Real.log K-b y)+2*u| ≤ b₀ → stripe G K y ≤ (Real.log K)^4 →
      Projected G K c y b₀

def Scout : Prop :=
  ∀ (d : ℝ) (n : ℕ), 0 < d → d ≤ 1/100 →
    ∃ m : ℕ, n ≤ m ∧ ∀ᶠ N:ℕ in atTop, ∀ s : ℝ, pressure N s 0 ≤ q N^104 →
      (∀ i ∈ Finset.Icc (n+1) m, ∀ j ∈ Finset.Icc (3:ℕ) 4, ∀ k ∈ Finset.Icc (4:ℕ) 30,
        (∫ x in Icc (s-1) (s+q N+1),
          ‖wave (rho N) x ((k:ℝ)*scaleFreq (scale N (i*d)) (i*d) j)‖) ≤ 2/q N^160) →
      ∃ i ∈ Finset.Icc (n+1) m, ∃ y ∈ Icc s (s+q N),
        1/q N^50 ≤ M (rho N) y ∧ ∀ j ∈ Finset.Icc (2:ℕ) 4,
          ‖wave (rho N) y (scaleFreq (scale N (i*d)) (i*d) j)‖ ≤ 89/100*M (rho N) y

def Transfer : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ᶠ N:ℕ in atTop, ∀ (K:ℕ) (s : ℝ),
    N ≤ K → (K:ℝ) ≤ B*N → (N:ℝ) ≤ s → s ≤ 3/2*(N:ℝ) → pressure N s 0 ≤ q N^104 →
    (∀ ω:ℝ, (∫ x in Icc (s-1) (s+q N+1), ‖wave (rho K) x ω‖) ≤ 1/q N^160 →
      (∫ x in Icc (s-1) (s+q N+1), ‖wave (rho N) x ω‖) ≤ 2/q N^160)

def Qualify (G : ℂ → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ B d : ℝ, 1 ≤ B → 0 < d → ∀ᶠ N:ℕ in atTop,
    ∀ (K:ℕ) (s t y c u : ℝ), N ≤ K → (K:ℝ) ≤ B*N → (N:ℝ) ≤ s → s ≤ 3/2*(N:ℝ) →
    pressure N s 0 ≤ q N^104 → stripe G K s ≤ q N^10 → t ∈ Icc s (s+q N) →
    1/q N^50 ≤ M (rho N) t → (∀ m ∈ Finset.Icc (2:ℕ) 4,
        ‖wave (rho N) t (scaleFreq K u m)‖ ≤ 89/100*M (rho N) t) →
    |y-t| ≤ 1/q N^90 → d*K ≤ y → y ≤ K →
    (∀ m ∈ Finset.Icc (2:ℕ) 4, |code G K c y m-scaleFreq K u m| ≤ ε) →
    okay G K c y

end Shift18
