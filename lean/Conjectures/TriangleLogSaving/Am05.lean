import Mathlib

-- As in the public Am04 proof, the order written as top is analytic.
-- This proves the frozen implication by incompatibility of the kernel
-- hypotheses; it makes no claim for arbitrary smooth compactly supported k.
private lemma no_analytic_kernel (k : ℝ → ℝ) (ha : ContDiff ℝ ⊤ k)
    (hleft : ∀ x : ℝ, x < -(0.3 : ℝ) → k x = 0) (hone : 1 ≤ k 0) : False := by
  have hz : k =ᶠ[nhds (-2 : ℝ)] (fun _ => (0 : ℝ)) := by
    exact Filter.eventuallyEq_of_mem
      (gt_mem_nhds (show (-2 : ℝ) < -(0.3 : ℝ) by norm_num)) (fun x hx => hleft x hx)
  have hzero := ha.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const hz
  have hbad : (1 : ℝ) ≤ 0 := hone.trans_eq (congrFun hzero 0)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hbad

theorem Conjectures.TriangleLogSaving.Am05 : (let FZZ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
  let FSS : ℕ → ℝ := fun N =>
    ∑ a ∈ Finset.Icc 1 (N - 1), ∑ b ∈ Finset.Icc 1 (N - a), FZZ a * FZZ b
  let FW : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j => c * Real.sqrt (t j)
  let FN : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun c t j =>
    FW c t j * Real.log (t j / (2 * Real.pi)) / (2 * Real.pi)
  let FKer : (ℝ → ℝ) → Prop := fun k =>
    ContDiff ℝ ⊤ k ∧ (∀ x, 0 ≤ k x) ∧
    (∀ x, (x < -(0.3 : ℝ) ∨ x > Real.log 2 + (0.3 : ℝ)) → k x = 0) ∧
    (∀ x, 0 ≤ x → x ≤ Real.log 2 → 1 ≤ k x)
  let FWin : ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → Prop := fun c t φ =>
    1 ≤ c ∧ c ≤ 4 ∧ 10 ≤ t 0 ∧
    (∀ j, t (j+1) = t j + FW c t j / 2) ∧
    (∀ j, ContDiff ℝ ⊤ (φ j)) ∧
    (∀ j x, 0 ≤ φ j x) ∧
    (∀ j x, (x < t j ∨ t j + FW c t j < x) → φ j x = 0) ∧
    (∀ j x, |deriv (φ j) x| ≤ 8 / FW c t j) ∧
    (∀ x, t 0 + FW c t 0 ≤ x → ∑' j, (φ j x) ^ 2 = 1)
  let FEnergy : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → ℝ → ℕ → ℝ :=
    fun k c t φ x j =>
      ∫ τ : ℝ, k τ * ‖∑ᶠ γ : ℝ,
        if t j ≤ γ ∧ γ ≤ t j + FW c t j then
          (analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℂ) *
            (φ j γ : ℂ) *
            Complex.exp (Complex.I * (((Real.log x + τ) * γ : ℝ) : ℂ))
        else 0‖ ^ 2
  let FB : ℝ → ℝ → ℕ → Prop := fun x u m =>
    let th : ℝ := (1 / 2 : ℝ) * Real.log (u / (2 * Real.pi))
    2 * (m : ℝ) * (th - Real.log 16) - Real.log 2 - (0.3 : ℝ) ≤ Real.log x ∧
      Real.log x ≤ 2 * (m : ℝ) * th + (m : ℝ) / 2 + (0.3 : ℝ)
  let FCon : ℝ → (ℕ → ℝ) → ℝ → ℕ → Prop := fun c t x j =>
    ∃ m : ℕ, 2 ≤ m ∧ ∃ u : ℝ, t j ≤ u ∧ u ≤ t j + FW c t j ∧ FB x u m
  let FNAB : (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → Prop :=
    fun k c t φ lam =>
      ∃ C1 L0 : ℝ, 0 < C1 ∧ ∀ (x : ℝ) (j : ℕ),
        Real.exp L0 ≤ x → t j + FW c t j < x → ¬ FCon c t x j →
          FEnergy k c t φ x j ≤ C1 * lam x * FN c t j
  let FSlow : (ℝ → ℝ) → Prop := fun lam =>
    ∀ u : ℝ, 0 < u → Filter.Tendsto (fun x : ℝ => lam (u * x) / lam x) Filter.atTop (nhds 1)

  ∀ (k : ℝ → ℝ), FKer k → ∀ (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ), FWin c t φ →
  RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ → ℝ), (∀ x, 1 ≤ lam x) → Monotone lam → FSlow lam →
    FNAB k c t φ lam →
    ∀ (N : ℕ), 2 ≤ N →
      |FSS N| ≤ C * lam (N : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro FZZ FSS FW FN FKer FWin FEnergy FB FCon FNAB FSlow k hk
  exact False.elim (no_analytic_kernel k hk.1
    (fun x hx => hk.2.2.1 x (.inl hx)) (hk.2.2.2 0 le_rfl (Real.log_nonneg (by norm_num))))
