import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TypeII

open Finset Filter KcShiftTII KcShiftTII.F KcShiftSharp KcShiftP71 KcShiftP71.T2

namespace KcShiftTuple

noncomputable def alphaBlock (z : ℝ) (a b m : ℕ) : ℂ :=
  if a < m ∧ m ≤ b ∧ (m=1 ∨ z < (m.minFac : ℝ)) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0

private theorem alpha_condition {δ A₀ A₁ ζ : ℝ} (hδ : 0 < δ) (h₀ : 0 < A₀)
    (h₁ : 0 < A₁) (hζ : 0 < ζ) (hζ' : ζ < 1) {N : ℤ} (hN : N ≠ 0) :
    ∀ᶠ x : ℝ in atTop, ∀ (M a b : ℕ), x^δ ≤ (M : ℝ) → (M : ℝ) ≤ x →
      CondMStar x N A₀ A₁ M (alphaBlock (Real.exp ((Real.log x)^ζ)) a b) := by
  obtain ⟨D,hD,x₀,_,main⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter
    δ A₀ (A₁+1) ζ hδ h₀ (by linarith) hζ hζ' N hN
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (D+1))] with x hx hx₁ hxL
  intro M a b hm hm' q _ χ hq t ht u v hu hv
  let L := Real.log x
  have hL : 0 < L := by dsimp [L]; linarith
  have hzero : |(0:ℝ)| ≤ x^3 := by rw [abs_zero]; positivity
  have he := main x hx M hm hm' (max u a) (min v b) (le_max_of_le_left hu) (min_le_of_left_le hv)
    0 le_rfl zero_le_one 0 hzero q χ hq t ht
  have hset : Ioc (max u a) (min v b) = (Ioc u v).filter (fun m => a < m ∧ m ≤ b) := by
    ext m; simp only [mem_Ioc, mem_filter,max_lt_iff,le_min_iff]; omega
  simp only [hset,sum_filter,Real.rpow_zero, Complex.ofReal_zero,Complex.ofReal_one,neg_zero,
    zero_add,mul_one] at he
  refine (le_of_eq (congrArg norm (sum_congr rfl (fun m _ => ?_)))).trans (he.trans ?_)
  · dsimp [alphaBlock]; by_cases hab : a < m ∧ m ≤ b <;> by_cases hr : m=1 ∨ Real.exp ((Real.log x)^ζ) < (m.minFac : ℝ) <;>
      simp [hab,hr]
  · change D * M * L^(-(A₁+1)) ≤ M*L^(-A₁)
    rw [show -(A₁+1)=-A₁ + (-1) by ring,Real.rpow_add hL,Real.rpow_neg_one]
    have hD' : D / L ≤ 1 := (div_le_one hL).mpr (by dsimp [L]; linarith)
    calc _ = (D/L)*((M:ℝ)*L^(-A₁)) := by ring
         _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ (M:ℝ)*L^(-A₁))

/-- Theorem 2.3 with the actual two Vaughan coefficients, an arbitrary multiplier
weight, and the square mean of the supplied cofactor weight. No Mellin cutoff is needed. -/
theorem vaughan_block {θ ζ ι ϱ δ C E : ℝ} {k : ℕ}
    (hp : ParamHypS θ ζ ι ϱ δ C E ζ k) {N : ℤ} (hN : N ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ (lam : ℕ → ℝ)
      (M₁ M₂ a b : ℕ) (U : ℝ),
      Family x k lam (B0parS δ C E ζ ζ ι ϱ k) θ →
      Ranges x δ M₁ M₂ a b M₂ (2*M₂) →
      ∀ h : ℕ → ℂ, (∀ i, ‖h i‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
      ∀ Q : ℝ, 0 < Q → ∀ S : Finset ℕ, (∀ q ∈ S, Q < (q : ℝ)) → (∀ q ∉ S, c q = 0) →
      let L := Real.log x
      let z := Real.exp (L^ζ)
      ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc M₂ (2*M₂),
        alphaBlock z a b m * betaR x N z U L C M₂ n * Gh x N k lam h c (((m*n : ℕ) : ℤ)-N)‖ ≤
        D * Sbound k lam * ((M₁ : ℝ)*M₂) * L^(-(E/2)) * Real.sqrt ((∑ q ∈ S, ‖c q‖^2)/Q) := by
  obtain ⟨D,hD,x₀,_,main⟩ := dyadicTypeII hp hN
  have hFacts := paramHypS_facts hp
  obtain ⟨hθ,_,hθζ,hζ1,_,_,_,_,hδ,_,hC,hE,_,_,hk,_,_⟩ := hp
  obtain ⟨_,hF,ht,_,hA₀,_,_,_,_,_,_⟩ := hFacts
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hA₁ : 0 < A1parS C E ζ ζ ι ϱ k := by unfold A1parS; linarith
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1), alpha_condition hδ hA₀ hA₁ (hθ.trans hθζ) hζ1 hN] with x hx hx₁ hxL hcond
  intro lam M₁ M₂ a b U hf hr h hh c hc Q hQ S hS hcs L z
  have hL : 0 < L := zero_lt_one.trans_le hxL
  have hM : (1:ℝ) ≤ M₂ := (Real.one_le_rpow hx₁ hδ.le).trans hr.2.1
  have hMx : (M₁ : ℝ) ≤ x := (le_mul_of_one_le_right (by positivity) hM).trans hr.2.2.2.1
  apply main x hx lam M₁ M₂ a b M₂ (2*M₂) _ _ ⟨hf,hr,?_⟩ (hcond M₁ a b hr.1 hMx) h hh c hc Q hQ S hS hcs
  refine ⟨?_,?_,?_,?_⟩
  · intro m
    have h1 := Real.one_le_rpow hxL hC.le
    exact (norm_nu_le _ m).trans h1
  · intro n
    unfold betaR
    split_ifs with hn
    · have hn1 : 1 ≤ n := by omega
      have hnx := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hn.2.2.2.2
      have hcv := (cV_le_log U n).trans (Real.log_le_log (by exact_mod_cast hn1) hnx)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (cV_nonneg U n))]
      calc _ ≤ L^(C-1)*L := mul_le_mul_of_nonneg_left hcv (by positivity)
           _ = _ := by change L^(C-1)*L = L^C; rw [Real.rpow_sub_one hL.ne']; field_simp
    · simp; positivity
  · intro m hm
    simp [alphaBlock,hm]
  · intro n hn
    unfold betaR
    apply ite_eq_right_iff.mpr
    intro hh
    exfalso
    apply hn
    exact ⟨hh.1,hh.2.1,hh.2.2.1,Or.inr hh.2.2.2.1⟩

end KcShiftTuple
