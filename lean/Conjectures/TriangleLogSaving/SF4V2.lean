import Conjectures.TriangleLogSaving.SF4V2.Assemble

open Conjectures.TriangleLogSaving.SF4V2

theorem Conjectures.TriangleLogSaving.SF4V2 : (∀ Φ W : ℝ → ℝ, (∀ order : ℕ, ContDiff ℝ order Φ) → (∀ order : ℕ, ContDiff ℝ order W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let v : ℕ → ℕ → ℝ := fun a q =>
  if 0 < q ∧ Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : ℝ → ℂ := fun x => ∫ z : ℝ, (Φ z:ℂ)*e (-2*Real.pi*z*x)
let H : ℕ → ℝ → ℝ → ℝ := fun a h y => (a:ℝ)*h/y^2
let k : ℕ → ℝ → ℝ → ℝ → ℝ → ℂ := fun a h Y y q =>
  F (((a:ℝ)*Y/y-q)/H a h y)
(∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => |c a d/(d:ℝ)|) ∧
  ∀ h Y y : ℝ, 0 < h → 0 < Y → y ∈ Set.Icc (1:ℝ) (3/2) →
   Summable (fun q : ℕ => ‖((v a (q+1)-m a:ℝ):ℂ)*k a h Y y (q+1:ℕ)‖)) ∧
(let U : ℕ → ℝ → ℝ → ℝ → ℂ := fun a h Y y =>
  (∑' q : ℕ, if q = 0 then (0:ℂ) else ((v a q-m a:ℝ):ℂ)*k a h Y y q) /
   (((a:ℝ)*H a h y:ℝ):ℂ)
let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
let T : ℕ → ℕ → ℝ → ℝ → ℝ → ℂ := fun a D h Y y =>
 (∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊,
   let M := d*r^2
   ((c a d*μ r:ℝ):ℂ) * ∑' q : ℤ,
     (((if (M:ℤ) ∣ q then 1 else 0) - 1/(M:ℝ) : ℝ):ℂ)*k a h Y y q)
 / (((a:ℝ)*H a h y:ℝ):ℂ)
∀ a : ℕ, 1 ≤ a →
∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
let err : ℝ → ℝ := fun y => W y*‖U a h Y y-T a D h Y y‖^2
MeasureTheory.Integrable err ∧ h^(3/2:ℝ)*(∫ y : ℝ, err y) ≤ ε)) := by
  intro Φ W hΦ hW hsupp _hΦne _hWpos
  have hsuppΦ : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0 := fun x hx => (hsupp x).1 hx
  have hsuppW : ∀ x : ℝ, (x ∉ Set.Ioo (1 : ℝ) (3 / 2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1 :=
    fun x => (hsupp x).2
  refine ⟨?_, ?_⟩
  · intro a ha
    refine ⟨sf4C_div_summable ha, ?_⟩
    intro h Y y hh _hY hy
    exact sf4K_weighted_summable hΦ hsuppΦ ha hh hy
  · intro _U _μ _T a ha ε hε
    exact sf4_main_assemble hΦ hW hsuppΦ hsuppW ha hε
