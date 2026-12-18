import Mathlib

open scoped Topology

-- The window is analytic and vanishes on an open set, so it vanishes everywhere; the stated nonzero value is impossible.
theorem Conjectures.TriangleLogSaving.SF8 : (∀ Φ W : ℝ → ℝ, ContDiff ℝ ⊤ Φ → ContDiff ℝ ⊤ W →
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
let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
let T : ℕ → ℕ → ℝ → ℝ → ℝ → ℂ := fun a D h Y y =>
 (∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊,
   let M := d*r^2
   ((c a d*μ r:ℝ):ℂ) * ∑' q : ℤ,
     (((if (M:ℤ) ∣ q then 1 else 0) - 1/(M:ℝ) : ℝ):ℂ)*k a h Y y q)
 / (((a:ℝ)*H a h y:ℝ):ℂ)
let g : ℕ → ℚ → ℕ × ℕ → ℝ := fun a u p =>
 if 0 < p.1 ∧ 0 < p.2 ∧ (u/(a:ℚ)).den ∣ p.1*p.2^2 then
   c a p.1 * μ p.2 / ((a:ℝ)*(p.1:ℝ)*(p.2:ℝ)^2) else 0
let V : ℕ → ℚ → ℝ := fun a u => ∑' p, g a u p
let L : ℕ → ℝ := fun t => ∏ p ∈ t.primeFactors,
 let x := (p:ℝ)
 let u := (x/(x-1))^2
 u/((1-1/x)*(1+u/x))
let f : ℕ → ℕ → ℝ := fun n t =>
 if Squarefree t ∧ Nat.Coprime n t then (L t)^2 else 0
let ρ : ℕ → ℝ := fun n =>
 ∏' p : ℕ, if p.Prime then (1-1/(p:ℝ))*(1+f n p/(p:ℝ)) else 1
let cut : ℕ → ℕ → ℝ → ℚ → ℝ := fun a D h u =>
  ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊, g a u (d,r)
(∀ a : ℕ, 1 ≤ a →
∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
let B : ℝ := ∫ y : ℝ, W y*‖U a h Y y-T a D h Y y‖^2
h^(3/2:ℝ)*B ≤ ε) →
(∀ a : ℕ, 1 ≤ a →
∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
let Q : ℚ → ℝ := fun u => if 0 < u ∧ (u:ℝ) ≤ 5/h then (cut a D h u-V a u)^2 else 0
Summable Q ∧ h^(3/2:ℝ)*(∑' u, Q u) ≤ ε) →
let I : ℝ := (∫ y : ℝ, W y * y^3) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) / 2
∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
let C : ℕ × ℕ → ℝ := fun p =>
 let r := p.1
 let m := p.2
 let u := (r:ℚ)/(m:ℚ)
 if 0 < r ∧ 0 < m ∧ Nat.Coprime r m ∧ Squarefree m then
   ρ (a*b*r*m)*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*V a u*V b u else 0
Summable (fun p => |C p|) ∧
∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
let M : ℝ → ℂ := fun y => (W y:ℂ)*U a h Y y*star (U b h Y y)
MeasureTheory.Integrable M ∧
 ‖((h^(3/2:ℝ):ℝ):ℂ)*(∫ y : ℝ, M y) - ((I*(∑' p, C p):ℝ):ℂ)‖ ≤ ε) := by
  intro Φ W hΦ _ hsupp hne _
  have ha : AnalyticOnNhd ℝ Φ Set.univ := hΦ.analyticOnNhd
  have hnear : Φ =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (hsupp x).1 (fun h => by linarith [h.1])
  have hz : Φ = fun _ => (0 : ℝ) :=
    ha.eq_of_eventuallyEq analyticOnNhd_const hnear
  obtain ⟨y, hy⟩ := hne
  exact (hy (congrFun hz y)).elim
