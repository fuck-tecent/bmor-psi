import Mathlib

open scoped Topology

-- The window is analytic and vanishes on an open set, so it vanishes everywhere; the stated nonzero value is impossible.
theorem Conjectures.TriangleLogSaving.SI14 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (w : ℝ → ℝ) (D : ℕ → ℝ), ContDiff ℝ ⊤ w → w (1/2) = 1 →
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
 MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
 (∀ j, 0 < D j) →
∀ δ : ℝ, 0 < δ → δ < 1/2 →
∀ M : ℝ, 0 < M → ∃ C X₀ : ℝ, 0 < C ∧ 10 ≤ X₀ ∧ ∀ (X u T h ε : ℝ) (K : ℕ) (B : ℝ → ℝ),
 X₀ ≤ X → 0 < T → 0 < h → h < 1/10 → 0 ≤ ε → 4*X ≤ (K:ℝ) →
let J := Set.Icc u (u+T)
let W : ℝ → ℝ := fun y => w ((y-u)/T)
let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
ContDiff ℝ ⊤ B → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
(∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((1:ℤ)-(j:ℤ))) →
X/2 ≤ Y u → Y (u+T) ≤ 2*X →
(∀ y ∈ J, 1/4 ≤ W y ↔ X ≤ Y y ∧ Y y ≤ (1+δ)*X) →
∀ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y u) (Y (u+T)), τ x ∈ J ∧ Y (τ x) = x) →
let Θ : ℕ → ℝ := fun k => B (τ k) + τ k*Real.log k
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let A : ℝ := ∫ u : ℝ, W u
let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
let ρ : ℕ → ℝ := fun k => ‖I k‖/(A*Real.sqrt k)
let R := Finset.Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊
let β : ℕ → ℝ := fun k => Complex.arg (I k)
let ψ : ℕ → ℝ := fun k => Θ k-2*Real.pi*(k:ℝ)
let U := ⌈2/δ⌉₊
let Z := ∑ k ∈ Finset.Icc 1 K, ρ k
0 < Z → (∀ k ∈ R, 0 < ρ k ∧ |Complex.arg (e (β k-Θ k+Real.pi/4))| ≤ ε) →
let mis := (∑ k ∈ Finset.Icc 1 K, ρ k*‖a k-e (β k)‖^2)/Z
let cost := (1/δ+Real.log X)*mis*δ*X/h^2
let ok : Finset ℕ → ℕ → Prop := fun S k => k ∈ R ∧ k ∉ S ∧ ‖a k-e (β k)‖ ≤ h
let inc : ℝ → Finset ℕ → ℝ → Prop := fun σ S M =>
  (S.card:ℝ) ≤ M*cost ∧ ∀ j ∈ Finset.Icc U (U+⌈Real.log X⌉₊), ∀ m : ℕ,
   ok S (j*m) → ok S ((j+1)*m) →
   |ψ ((j+1)*m)-ψ (j*m)-σ*Real.log (1+1/(j:ℝ))| ≤ M*(h+ε)
∀ (σ : ℝ) (S : Finset ℕ), inc σ S M →
  ∃ (b : ℝ) (E : Finset ℕ), (E.card:ℝ) ≤ C*cost ∧
    ∀ k ∈ R, k ∉ E → |Complex.arg (e (β k-σ*Real.log k-b))| ≤ C*(h+ε)) := by
  intro e w D hw h12 _ hzero
  have ha : AnalyticOnNhd ℝ w Set.univ := hw.analyticOnNhd
  have hnear : w =ᶠ[𝓝 (-1 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact hzero x (fun h => by linarith [h.1])
  have hz : w = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  have h0 : w (1/2) = 0 := congrFun hz _
  exfalso
  linarith
