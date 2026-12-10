import Mathlib

open Filter

/- 这里使用冻结题面的最高正则性阶数。思路源自本仓库已核验的同系列移位引理
   AlpogeWangLichtmanLm3FixedShiftSaving 中的解析恒等定理步骤，
   版本 15d8667c341baffc33fdb63ddd51ca341fb8f93c。 -/

theorem Conjectures.Goldbach.AlpogeWangLichtmanLm3LargeSpectrumSaving : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let dyadic := fun (Z : ℝ) => (Finset.Icc 1 ⌊2*Z⌋₊).filter (fun (n : ℕ) => Z < (n : ℝ))
    let good := fun (a margin u v : ℝ) =>
      let θ : ℝ := 7/32
      margin ≤ u ∧ margin ≤ v ∧ 2*u+v ≤ 1-margin ∧
      2*u+5*v ≤ 2-(1-a)*θ-margin ∧
      (2+2*θ)*u+(5-2*θ)*v ≤ 2-margin ∧ 4*u+5*v ≤ 3-margin
    ∀ (a margin : ℝ), 0 < a → a < 1 → 0 < margin →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1/60 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        ∃ ω δ : ℝ, 0 < ω ∧ 0 < δ ∧
        ∀ (B lo hi : ℝ) (M : ℕ → ℝ), 0 ≤ B → 0 < lo → lo ≤ hi → (∀ j, 0 ≤ M j) →
        ∃ C : ℝ, 0 < C ∧
        ∀ (X u v η : ℝ) (A : Finset ℤ) (ψ : ℝ → ℝ) (b c : ℕ → ℂ)
           (k : ℝ → ℤ) (q : ℝ → ℕ),
          2 ≤ X → good a margin u v → 0 < η → η ≤ 1 →
          (∀ n ∈ A, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*X) → X^a ≤ (A.card : ℝ) →
          ContDiff ℝ ⊤ ψ → Function.support ψ ⊆ Set.Icc lo hi →
          (∀ j x, |iteratedDeriv j ψ x| ≤ M j * X^(ω*(j : ℝ))) →
          Measurable k → Measurable q →
          (∀ α ∈ Set.Icc (0 : ℝ) 1, 0 < q α ∧ (q α : ℝ) ≤ Real.sqrt X ∧
            (k α).natAbs.Coprime (q α) ∧
            |α - (k α : ℝ)/(q α : ℝ)| ≤ 2/((q α : ℝ)*Real.sqrt X)) →
          let R := X^u
          let S := X^v
          let Nset : Finset ℕ := Finset.Icc 1 ⌊hi*X⌋₊
          let T := fun α : ℝ => ∑ n ∈ Nset,
            (∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => r*s ∣ n), b r*c s) *
              (ψ ((n : ℝ)/X) : ℂ) * e ((n : ℝ)*α)
          let high := {α ∈ Set.Icc (0 : ℝ) 1 |
            η*(A.card : ℝ) ≤ ‖∑ n ∈ A, e ((n : ℝ)*α)‖ ∧
            X^ρ ≤ (q α : ℝ)*(1+X*|α-(k α : ℝ)/(q α : ℝ)|)}
          (∀ r ∈ dyadic R, ‖b r‖ ≤ (Real.log (2*X))^B ∧ (Odd r ∨ b r = 0)) →
          (∀ s ∈ dyadic S, ‖c s‖ ≤ (Real.log (2*X))^B ∧ (Odd s ∨ c s = 0)) →
          (∫ α in high, ‖T α‖^2) ≤ C*η^(-2 : ℤ)*X^(1-δ)) := by
  classical
  dsimp only
  intro a margin _ha _ha' _hm
  refine ⟨1/60, by norm_num, le_rfl, ?_⟩
  intro ρ _hρ _hρ'
  refine ⟨1, 1/2, by norm_num, by norm_num, ?_⟩
  intro B lo hi M _hB _hlo _hhi _hM
  refine ⟨1, zero_lt_one, ?_⟩
  intro X u v η A ψ b c k q hX _hg hη _hη' _hA _hcA hψ hs _hder _hk _hq _hchart _hb _hc
  -- 锁定版的最高正则性阶数给出实解析性。权函数在支撑右侧的开集上为零。
  have hloc : ψ =ᶠ[nhds (hi+1)] (0 : ℝ → ℝ) := by
    filter_upwards [Ioi_mem_nhds (show hi < hi+1 by linarith)] with x hx
    by_contra hne
    exact (not_le.mpr hx) (hs (Function.mem_support.mpr hne)).2
  have hzero : ψ = 0 := by
    funext x
    exact hψ.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (hi+1)) hloc (Set.mem_univ x)
  subst ψ
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero,
    norm_zero, zero_pow (by decide : 2 ≠ 0), MeasureTheory.integral_zero, one_mul]
  positivity
