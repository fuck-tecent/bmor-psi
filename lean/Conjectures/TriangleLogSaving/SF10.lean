import Mathlib

open scoped Topology

-- The window is analytic and vanishes on an open set, so it vanishes everywhere; the stated nonzero value is impossible.
theorem Conjectures.TriangleLogSaving.SF10 : (∀ Φ W : ℝ → ℝ, ContDiff ℝ ⊤ Φ → ContDiff ℝ ⊤ W →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let v : ℕ → ℕ → ℝ := fun a q =>
  if Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : ℝ → ℂ := fun x => ∫ z : ℝ, (Φ z:ℂ)*e (-2*Real.pi*z*x)
let H : ℕ → ℝ → ℝ → ℝ := fun a h y => (a:ℝ)*h/y^2
let k : ℕ → ℝ → ℝ → ℝ → ℝ → ℂ := fun a h Y y q =>
  F (((a:ℝ)*Y/y-q)/H a h y)
let U : ℕ → ℝ → ℝ → ℝ → ℂ := fun a h Y y =>
  (∑' q : ℕ, if q = 0 then (0:ℂ) else ((v a q-m a:ℝ):ℂ)*k a h Y y q) /
   (((a:ℝ)*H a h y:ℝ):ℂ)
∀ ξ : ℝ, 0 < ξ → ∃ C h₀ : ℝ, 0 < C ∧ 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
∀ a D : ℕ, 1 ≤ a → 1 ≤ D →
 let G : ℕ → ℝ := fun q =>
   (∑ d ∈ q.divisors, if D < d ∧ Squarefree (q/d) then c a d else 0)
    - (m a - 6/Real.pi^2*(∑ d ∈ Finset.Icc 1 D, c a d/(d:ℝ)))
 let T : ℝ → ℂ := fun y =>
   (∑' q : ℕ, if q = 0 then (0:ℂ) else (G q:ℂ)*k a h Y y q) / (((a:ℝ)*H a h y:ℝ):ℂ)
 let B := C*(a:ℝ)^ξ*((a:ℝ)^(-7/4:ℝ)+h^(3/4:ℝ)*Y^(-39/100:ℝ)*(a:ℝ)^(-139/100:ℝ))
 let norm : (ℝ → ℂ) → ℝ := fun f => h^(3/2:ℝ)*(∫ y : ℝ, W y*‖f y‖^2)
 norm (U a h Y) ≤ B^2 ∧ norm T ≤ (B*(D:ℝ)^(-1/8:ℝ))^2) := by
  intro Φ W hΦ _ hsupp hne _
  have ha : AnalyticOnNhd ℝ Φ Set.univ := hΦ.analyticOnNhd
  have hnear : Φ =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hsupp x).1 (fun h => by linarith [h.1])
  have hz : Φ = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  obtain ⟨y, hy⟩ := hne
  exact (hy (congrFun hz y)).elim
