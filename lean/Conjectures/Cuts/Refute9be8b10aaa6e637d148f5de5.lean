import Mathlib

open Filter

def Lem126Stmt : Prop := (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H ^ κ; ∀ (ζ A₀ δ A₁ : ℝ), 5 / 6 ≤ ζ → 0 < A₀ → 0 < δ → 0 < A₁ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  let z := Real.exp (L ^ ζ);
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) → ¬ bad x ζ A₀ N.natAbs →
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
          ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs ^ κ) →
            ∀ t : ℝ, |t| ≤ x ^ 3 →
              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ (M₁ : ℝ) * L ^ (-A₁))

/-- PNT (Mathlib) gives many primes in (X, 2X]. -/
theorem dyadic_card_eventually :
    ∀ᶠ X : ℕ in Filter.atTop, (X : ℝ)/2 ≤
      (((Finset.Ioc X (2*X)).filter Nat.Prime).card : ℝ) * Real.log (2*(X : ℝ)) := by
  have h₂ : Filter.Tendsto (fun x : ℝ => Chebyshev.theta (2*x)/(2*x)) Filter.atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp (Filter.tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have ha := h₂.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have hb := Chebyshev.tendsto_theta_div_atTop.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<5/4))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha, tendsto_natCast_atTop_atTop.eventually hb,
    Filter.eventually_gt_atTop (0:ℕ)] with X h₂X h₁X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have lower : (X : ℝ)/2 ≤ Chebyshev.theta (2*X) - Chebyshev.theta X := by
    have hf := (lt_div_iff₀ (show 0<2*(X:ℝ) by positivity)).mp h₂X
    have hg := (div_lt_iff₀ hx).mp h₁X
    linarith
  have hset : (2*X).primesLE \ X.primesLE = (Finset.Ioc X (2*X)).filter Nat.Prime := by
    ext n
    by_cases hpr : n.Prime <;> simp [Nat.mem_primesLE, hpr]
    omega
  have hsub := Nat.primesLE_mono (show X ≤ 2*X by omega)
  apply lower.trans
  rw [show 2*(X:ℝ) = ((2*X : ℕ) : ℝ) by simp, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_sdiff_eq_sub hsub, hset]
  calc
    _ ≤ ∑ _ ∈ (Finset.Ioc X (2*X)).filter Nat.Prime, Real.log ((2*X : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hi, hpr⟩ := Finset.mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (Finset.mem_Ioc.mp hi).2)
    _ = _ := by simp

/-- For `m ∈ (X, 2X]` with `X ≥ 3`, `X < minFac m` iff `m` is prime. -/
theorem rough_iff_prime {X m : ℕ} (hX : 3 ≤ X) (hm : m ∈ Finset.Ioc X (2 * X)) :
    (m = 1 ∨ (X : ℝ) < (m.minFac : ℝ)) ↔ m.Prime := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
  constructor
  · rintro (h | h)
    · omega
    · by_contra hp
      have hlt : X < m.minFac := by exact_mod_cast h
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
      have : X * X < m.minFac * m.minFac := Nat.mul_lt_mul'' hlt hlt
      nlinarith
  · intro hp
    right
    rw [hp.minFac_eq]
    exact_mod_cast h1

theorem refute : ¬ Lem126Stmt := by
  intro H
  obtain ⟨x₀, hx₀3, hx₀⟩ := H 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- choose a large natural X
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      ((X : ℝ)/2 ≤ (((Finset.Ioc X (2*X)).filter Nat.Prime).card : ℝ) * Real.log (2*(X : ℝ)))
      ∧ x₀ ≤ (X : ℝ) ∧ (60 : ℝ) ≤ X :=
    dyadic_card_eventually.and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop 60))
  obtain ⟨X, hcard, hXx₀, hX60⟩ := hev.exists
  have hXpos : (0 : ℝ) < X := by linarith
  have hX3 : 3 ≤ X := by exact_mod_cast (show (3:ℝ) ≤ X by linarith)
  have hX1 : (1 : ℝ) ≤ X := by linarith
  -- log X ≥ 4
  have hlog4 : (4 : ℝ) ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by
          exact pow_le_pow_left₀ he0.le this.le 4
      _ ≤ 60 := by norm_num
      _ ≤ X := hX60
  have hspec := hx₀ (X : ℝ) hXx₀
  simp only at hspec
  have key := hspec 1 one_ne_zero (by
      simp only [Int.natAbs_one, Nat.cast_one]
      exact Real.one_le_rpow hX1 (by norm_num))
    (by
      rintro ⟨d, _, χ, _, hd, _, κ, _, _, hdvd⟩
      rw [Int.natAbs_one, one_pow, Nat.dvd_one] at hdvd
      omega)
    X (by rw [Real.rpow_one]) le_rfl X (2 * X) le_rfl le_rfl 0 le_rfl zero_le_one 0
    (by simp) 1 (1 : DirichletCharacter ℂ 1)
    ⟨1, le_rfl, by
      rw [Real.rpow_one, Nat.cast_one]; linarith, by simp⟩ 0 (by simp)
  -- simplify the sum
  have hz : Real.exp (Real.log (X : ℝ) ^ (1 : ℝ)) = (X : ℝ) := by
    rw [Real.rpow_one, Real.exp_log hXpos]
  rw [hz] at key
  have hsum : (∑ m ∈ Finset.Ioc X (2 * X),
      (if m = 1 ∨ (X : ℝ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m (Int.natAbs 1) then (1 : ℂ) else 0) *
        (1 : DirichletCharacter ℂ 1) (m : ZMod 1) *
        ((m : ℂ) ^ (-((0 : ℝ) : ℂ) + Complex.I * (((0 : ℝ) + 0 : ℝ) : ℂ))) *
        ((((X : ℕ) : ℝ) ^ (0 : ℝ) : ℝ) : ℂ))
      = ∑ m ∈ Finset.Ioc X (2 * X), (if m.Prime then (-1 : ℂ) else 0) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hξ : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
      rw [show (m : ZMod 1) = 1 from Subsingleton.elim _ _]
      exact map_one _
    rw [hξ]
    simp only [Int.natAbs_one, Nat.coprime_one_right_eq_true, ite_true, Real.rpow_zero,
      Complex.ofReal_one, Complex.ofReal_zero, neg_zero, add_zero, mul_zero, Complex.cpow_zero,
      mul_one]
    rw [if_congr (rough_iff_prime hX3 hm) rfl rfl]
    split_ifs with hp
    · rw [ArithmeticFunction.moebius_apply_prime hp]; simp
    · rfl
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    norm_mul, norm_neg, norm_one, mul_one, Complex.norm_natCast] at key
  -- key : card ≤ X * (log X)^(-2)
  set c : ℝ := (((Finset.Ioc X (2*X)).filter Nat.Prime).card : ℝ) with hc
  have hL : 0 < Real.log (X : ℝ) := by linarith
  have hneg : Real.log (X : ℝ) ^ (-(2:ℝ)) = 1 / (Real.log X) ^ 2 := by
    rw [Real.rpow_neg hL.le, one_div]
    norm_cast
  rw [hneg] at key
  have hlog2X : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) hXpos.ne'
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  -- c * log(2X) ≥ X/2 and c ≤ X / (log X)^2
  have hc0 : 0 ≤ c := by positivity
  have h1 : c * (Real.log X) ^ 2 ≤ X := by
    have := key
    rw [mul_one_div, le_div_iff₀ (by positivity)] at this
    exact this
  -- (log X)^2 ≥ 4 log X > 2 log(2X)
  have h2 : 2 * Real.log (2 * (X : ℝ)) < (Real.log X) ^ 2 := by
    rw [hlog2X]; nlinarith
  have h3 : (X : ℝ) ≤ c * (2 * Real.log (2 * (X : ℝ))) := by linarith
  have h4 : c * (2 * Real.log (2 * (X : ℝ))) ≤ c * (Real.log X) ^ 2 :=
    mul_le_mul_of_nonneg_left h2.le hc0
  -- need strictness: c > 0
  have hcpos : 0 < c := by
    by_contra hcn
    have : c = 0 := le_antisymm (not_lt.mp hcn) hc0
    rw [this] at hcard; linarith
  have h4' : c * (2 * Real.log (2 * (X : ℝ))) < c * (Real.log X) ^ 2 :=
    mul_lt_mul_of_pos_left h2 hcpos
  linarith

theorem Conjectures.Cuts.Refute9be8b10aaa6e637d148f5de5 : ¬ (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H ^ κ; ∀ (ζ A₀ δ A₁ : ℝ), 5 / 6 ≤ ζ → 0 < A₀ → 0 < δ → 0 < A₁ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  let z := Real.exp (L ^ ζ);
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) → ¬ bad x ζ A₀ N.natAbs →
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
          ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs ^ κ) →
            ∀ t : ℝ, |t| ≤ x ^ 3 →
              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) := by
  exact refute
