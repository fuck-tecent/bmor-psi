import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Peak

theorem Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a : ¬ (open scoped Classical in
let move := fun (f g : ℂ → ℂ) => ∃ α : ℂ, ‖α‖ < 1 ∧
  ∀ z : ℂ, (z-α)*g z = (1-(star α)*z)*f z
let F := fun (a : ℕ → ℝ) (N : ℕ) (z : ℂ) =>
  ∑ i ∈ Finset.Icc 1 N, (a i : ℂ)*z^i
let poly := fun (N : ℕ) (f : ℂ → ℂ) =>
  ∃ w : ℕ → ℂ, ∀ z : ℂ, f z = ∑ i ∈ Finset.Icc 1 N, w i*z^i
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let C := fun (a : ℕ → ℝ) (N k : ℕ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
∃ K B u v : ℝ, 0 < K ∧  0 < B ∧ 0 < u ∧ 0 < v ∧
∀ X : ℕ, ∃ N : ℕ, 16 ≤ N ∧ X ≤ N ∧
∃ a d : ℕ → ℝ, Good a N B ∧ Good d N B ∧
a 1 = 1 ∧ a N = 1 ∧ d 1 = 1 ∧ d N = 1 ∧
(∀ k < N, C a N k = C d N k) ∧
u*N*Real.log N^3 ≤ P a N ∧ P d N ≤ v*N*Real.log N^2 ∧
∃ (k : ℕ) (f : ℕ → ℂ → ℂ) (w : ℂ), (k:ℝ) ≤ K*Real.log (Real.log N) ∧
‖w‖ = 1 ∧ f 0 = F a N ∧ (∀ z, f k z = w * F d N z) ∧
(∀ j ≤ k, poly N (f j)) ∧
∀ j < k, move (f j) (f (j+1)) ∨ move (f (j+1)) (f j)) := by
  exact AR.MX6.refutation
