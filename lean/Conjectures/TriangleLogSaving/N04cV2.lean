import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.N04cV2.Sec4B
import Conjectures.TriangleLogSaving.N04cV2.Sec5B

open Finset
noncomputable section
open Filter MeasureTheory TriangleLogSavingN04cV2

private lemma tendsto_log_pow_mul_rpow_neg (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-α))
      Filter.atTop (nhds 0) := by
  let c : ℝ := α / (2 * ((k : ℝ) + 1))
  have hc : 0 < c := by positivity
  have hc_pow : (k : ℝ) * c ≤ α / 2 := by
    dsimp only [c]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith only [hα]
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-α) ∧
      (Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-α) ≤ c⁻¹ ^ k * (N : ℝ) ^ (-(α / 2)) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hl_le : Real.log (N : ℝ) ≤ c⁻¹ * (N : ℝ) ^ c := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp c)
      rw [Real.log_rpow hNp] at h1
      calc Real.log (N : ℝ) = c⁻¹ * (c * Real.log (N : ℝ)) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * ((N : ℝ) ^ c - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ c⁻¹ * (N : ℝ) ^ c := mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    have hpow_le : (Real.log (N : ℝ)) ^ k ≤ c⁻¹ ^ k * ((N : ℝ) ^ c) ^ k := by
      calc (Real.log (N : ℝ)) ^ k ≤ (c⁻¹ * (N : ℝ) ^ c) ^ k := pow_le_pow_left₀ hl0 hl_le k
        _ = c⁻¹ ^ k * ((N : ℝ) ^ c) ^ k := mul_pow _ _ _
    have h_rpow : ((N : ℝ) ^ c) ^ k * (N : ℝ) ^ (-α) ≤ (N : ℝ) ^ (-(α / 2)) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ c) k, ← Real.rpow_mul hNp.le, ← Real.rpow_add hNp]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
      linarith only [hc_pow]
    refine ⟨mul_nonneg (pow_nonneg hl0 k) (Real.rpow_nonneg hNp.le _), ?_⟩
    calc (Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-α)
        ≤ (c⁻¹ ^ k * ((N : ℝ) ^ c) ^ k) * (N : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hNp.le _)
      _ = c⁻¹ ^ k * (((N : ℝ) ^ c) ^ k * (N : ℝ) ^ (-α)) := by ring
      _ ≤ c⁻¹ ^ k * (N : ℝ) ^ (-(α / 2)) := mul_le_mul_of_nonneg_left h_rpow (by positivity)
  have h_rpow0 : Filter.Tendsto (fun N : ℕ => c⁻¹ ^ k * (N : ℝ) ^ (-(α / 2))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by positivity : 0 < α / 2)).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rpow0
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

private noncomputable def errNorm (N : ℕ) : ℝ :=
  32 * (N : ℝ) ^ (-1 / 2 : ℝ) + 35 * (N : ℝ) ^ (-1 / 10 : ℝ) +
  1920 * (N : ℝ) ^ (-1 / 4 : ℝ) + 1920 * (Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 10 : ℝ)) +
  14400 * (N : ℝ) ^ (-1 / 2 : ℝ) + 14400 * (Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 5 : ℝ)) +
  700000 * (N : ℝ) ^ (-3 / 40 : ℝ) + 96 * (N : ℝ) ^ (-1 / 10 : ℝ) +
  92 * (N : ℝ) ^ (-3 / 20 : ℝ) + (Real.log (N : ℝ))⁻¹ ^ 2 + (N : ℝ) ^ (-1 / 4 : ℝ)

private lemma errNorm_tendsto : Filter.Tendsto errNorm Filter.atTop (nhds 0) := by
  have hLog_inf : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t_rpow (a b : ℝ) (hα : 0 < a / b) :
      Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-a / b)) Filter.atTop (nhds 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have c_neg (c a b : ℝ) (hα : 0 < a / b) :
      Filter.Tendsto (fun N : ℕ => c * (N : ℝ) ^ (-a / b)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (t_rpow a b hα)
  have c_log (c a b : ℝ) (hα : 0 < a / b) :
      Filter.Tendsto (fun N : ℕ => c * (Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-a / b))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-a / b)) Filter.atTop (nhds 0) := by
      simpa only [neg_div] using tendsto_log_pow_mul_rpow_neg 1 hα
    simpa only [mul_zero] using tendsto_const_nhds.mul h0
  have h_inv_sq : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹ ^ 2) Filter.atTop (nhds 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hLog_inf).pow 2
  have add0 {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds 0))
      (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
      Filter.Tendsto (fun N : ℕ => f N + g N) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hf.add hg
  have s2 := add0 (c_neg 32 1 2 (by norm_num)) (c_neg 35 1 10 (by norm_num))
  have s3 := add0 s2 (c_neg 1920 1 4 (by norm_num))
  have s4 := add0 s3 (c_log 1920 1 10 (by norm_num))
  have s5 := add0 s4 (c_neg 14400 1 2 (by norm_num))
  have s6 := add0 s5 (c_log 14400 1 5 (by norm_num))
  have s7 := add0 s6 (c_neg 700000 3 40 (by norm_num))
  have s8 := add0 s7 (c_neg 96 1 10 (by norm_num))
  have s9 := add0 s8 (c_neg 92 3 20 (by norm_num))
  have s10 := add0 s9 h_inv_sq
  have s11 := add0 s10 (t_rpow 1 4 (by norm_num))
  exact s11

theorem Conjectures.TriangleLogSaving.N04cV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let takeBlock : ℝ → ℕ → ℝ → Finset ℝ → Prop := fun A cap B Γ =>
  full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧ (∑ y ∈ Γ, mult y) ≤ cap ∧
  ∃ d : ℝ, B < d ∧ 0 < mult d ∧ (∀ y : ℝ, B < y → y < d → mult y = 0) ∧
    cap < (∑ y ∈ Γ, mult y) + mult d
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2

let A := (N:ℝ)^(1/4:ℝ)
let x₀ := X*(1-(N:ℝ)^(-1/10:ℝ))
let cap := ⌊Real.sqrt x₀/4⌋₊
∃ (B : ℝ) (Γ : Finset ℝ), takeBlock A cap B Γ ∧
let Z : ℝ → ℂ := fun u => ∑ y ∈ Γ, (mult y:ℂ)*e (y*Real.log u)
let f : ℕ → ℂ := fun a => -Z ((a:ℝ)/X)/(Real.sqrt a:ℂ)
let I := (Finset.Icc 1 N).filter (fun a : ℕ => x₀ ≤ (a:ℝ))
let T : (ℕ → ℕ → ℂ) → ℂ := fun h =>
  ∑ a ∈ I, ∑ b ∈ I, if a+b ≤ N then h a b else 0
let D : ℝ := (N:ℝ)*(Real.log (B/(2*Real.pi))^3-Real.log (A/(2*Real.pi))^3)/(6*Real.pi)
‖T (fun a b => f a*f b) + Complex.I*(D:ℂ)/2‖ ≤ ε*(N:ℝ)*(Real.log N)^3) := by
  intro rh ρ mult full takeBlock e ε hε
  have Zc : znZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  have hLog_inf : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t_rpow (a b : ℝ) (hα : 0 < a / b) :
      Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-a / b)) Filter.atTop (nhds 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have t_log_rpow (a b : ℝ) (hα : 0 < a / b) :
      Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-a / b)) Filter.atTop (nhds 0) := by
    simpa only [neg_div] using tendsto_log_pow_mul_rpow_neg 1 hα
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 100000000 ≤ N := Filter.eventually_ge_atTop 100000000
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, 48 ≤ Real.log (N : ℝ) := hLog_inf.eventually_ge_atTop 48
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 4 : ℝ) < 1 / 1000 :=
    (t_log_rpow 1 4 (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))
  have hev4 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-1 / 4 : ℝ) < 1 / 8 :=
    (t_rpow 1 4 (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hev5 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-1 / 10 : ℝ) < 1 / 4 :=
    (t_rpow 1 10 (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev6 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-9 / 10 : ℝ) < 1 / 2 :=
    (t_rpow 9 10 (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev7 : ∀ᶠ N : ℕ in Filter.atTop, errNorm N < ε :=
    errNorm_tendsto.eventually (gt_mem_nhds hε)
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      100000000 ≤ N ∧ 48 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 4 : ℝ) < 1 / 1000 ∧
      (N : ℝ) ^ (-1 / 4 : ℝ) < 1 / 8 ∧
      (N : ℝ) ^ (-1 / 10 : ℝ) < 1 / 4 ∧
      (N : ℝ) ^ (-9 / 10 : ℝ) < 1 / 2 ∧
      errNorm N < ε :=
    hev1.and (hev2.and (hev3.and (hev4.and (hev5.and (hev6.and hev7)))))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ 100, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨hN_big, hLog48, hAlog_lt, hN14_lt, hη_lt, hN910_lt, hErr_lt⟩ :=
    hN₁ N (le_trans (le_max_left _ _) hN)
  intro X A x₀ cap
  let η : ℝ := (N : ℝ) ^ (-1 / 10 : ℝ)
  have hN16 : 16 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : (0 : ℝ) < N := by positivity
  have hn : (N : ℝ) = 2 * X := by dsimp only [X]; ring
  have hXp : 0 < X := by linarith only [hNp, hn]
  have hx4 : 4 ≤ X := by
    have : (100 : ℝ) ≤ N := by exact_mod_cast (by omega : 100 ≤ N)
    linarith only [this, hn]
  have hη : 0 < η := Real.rpow_pos_of_pos hNp _
  have hη4 : η ≤ 1 / 4 := hη_lt.le
  have hXη : 1 ≤ X * η := by
    have h1 : (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (-9 / 10 : ℝ) = 1 := by
      rw [← Real.rpow_add hNp]; norm_num
    have h2 : 2 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
      nlinarith only [hN910_lt, h1, Real.rpow_pos_of_pos hNp (-9 / 10 : ℝ)]
    have h3 : (N : ℝ) * η = (N : ℝ) ^ (9 / 10 : ℝ) := by
      dsimp only [η]
      calc (N : ℝ) * (N : ℝ) ^ (-1 / 10 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 / 10 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
    have hXη_eq : X * η = (N : ℝ) * η / 2 := by dsimp only [X]; ring
    linarith only [h2, h3, hXη_eq]
  have hNη : 1 / Real.sqrt N ≤ η := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hAsq : A ^ 2 = Real.sqrt N := by
    dsimp only [A]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le]
    norm_num
  have hA0 : 0 < A := Real.rpow_pos_of_pos hNp _
  have hA100 : 100 ≤ A := by
    have h1 : (100000000 : ℝ) ≤ N := by exact_mod_cast hN_big
    calc (100 : ℝ) = ((100 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith only [h1]) (by positivity)
  have hAlog12 : 12 ≤ Real.log A := by
    dsimp only [A]
    rw [Real.log_rpow hNp]
    linarith only [hLog48]
  have hL_cond : 1000 * Real.log N ≤ A := by
    have h1 : Real.log (N : ℝ) * A⁻¹ ≤ 1 / 1000 := by
      dsimp only [A]
      rw [← Real.rpow_neg hNp.le, ← neg_div]
      simpa only [pow_one] using hAlog_lt.le
    have h2 := mul_le_mul_of_nonneg_right h1 hA0.le
    rw [mul_assoc, inv_mul_cancel₀ hA0.ne', mul_one] at h2
    linarith only [h2]
  have h8A : 8 * A ≤ N := by
    have h1 : (N : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 / 8 := hN14_lt.le
    have h2 : 8 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hprod : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add hNp]; norm_num
      nlinarith only [h1, hprod, Real.rpow_pos_of_pos hNp (-1 / 4 : ℝ)]
    have h3 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h4 : A * (N : ℝ) ^ (3 / 4 : ℝ) = N := by
      dsimp only [A]
      rw [← Real.rpow_add hNp]
      norm_num
    nlinarith only [h2, h3, h4, hA0]
  have hA10 : A + 10 ≤ Real.sqrt N / 4 := by
    have h1 : A ≤ Real.sqrt N / 8 := by
      have hinv : Real.sqrt N * (N : ℝ) ^ (-1 / 4 : ℝ) = A := by
        dsimp only [A]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNp]
        norm_num
      nlinarith only [hinv, hN14_lt, Real.sqrt_nonneg (N : ℝ)]
    have hsq80 : 80 ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) hNp.le]
      exact_mod_cast (by omega : 80 ^ 2 ≤ N)
    linarith only [h1, hsq80]
  have hx0_eq : x₀ = X * (1 - η) := rfl
  have hx0_pos : 0 ≤ x₀ := by rw [hx0_eq]; nlinarith only [hXp, hη4]
  have hx0_le : x₀ ≤ N := by rw [hx0_eq]; nlinarith only [hXp, hn, hη]
  have hcap_le : (cap : ℝ) ≤ Real.sqrt N / 4 := by
    calc (cap : ℝ) ≤ Real.sqrt x₀ / 4 := Nat.floor_le (by positivity)
      _ ≤ Real.sqrt N / 4 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hx0_le) (by norm_num)
  have hcap_lt' : A ^ 2 / 8 < (cap : ℝ) + 1 := by
    have hx0_ge : (N : ℝ) / 4 ≤ x₀ := by rw [hx0_eq]; nlinarith only [hXp, hn, hη4]
    have hsq_ge : Real.sqrt N / 2 ≤ Real.sqrt x₀ := by
      rw [show Real.sqrt N / 2 = Real.sqrt ((N : ℝ) / 4) by
        rw [Real.sqrt_div hNp.le]; norm_num]
      exact Real.sqrt_le_sqrt hx0_ge
    have hfloor := Nat.lt_floor_add_one (Real.sqrt x₀ / 4)
    change Real.sqrt x₀ / 4 < (cap : ℝ) + 1 at hfloor
    linarith only [hAsq, hsq_ge, hfloor]
  obtain ⟨B, hOk, hAB⟩ := vCount Zc rh N A cap hA100 hAlog12 hL_cond h8A hAsq hcap_le hcap_lt'
  obtain ⟨Γ, hΓfull, hBmem, hsum_le, d, hBd, hmd, hgap, hcap_lt⟩ := hOk
  have hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y := fun y => by
    have h1 := hΓfull y
    simp only [Set.mem_Ioc, and_assoc] at h1
    exact h1
  have hB : B ≤ Real.sqrt N := ynCap Zc rh Γ (by linarith only [hA100]) hAlog12 hAB.le hΓ
    ((Nat.cast_le.mpr hsum_le).trans hcap_le) hA10
  have hsum_real : (∑ y ∈ Γ, (znM y : ℝ)) ≤ Real.sqrt N / 4 := by
    have h1 : ((∑ y ∈ Γ, znM y : ℕ) : ℝ) ≤ (cap : ℝ) := Nat.cast_le.mpr hsum_le
    rw [Nat.cast_sum] at h1
    exact h1.trans hcap_le
  have hTake : takeBlock A cap B Γ :=
    ⟨hΓfull, hBmem, hsum_le, d, hBd, hmd, hgap, hcap_lt⟩
  refine ⟨B, Γ, hTake, ?_⟩
  intro Z f I T D
  have hsec3 := sec3_discrete_to_continuous Zc rh hN16 hn hx4 hη hη4 hXη hA100 hAB.le hB hΓ hsum_real
  have hsec4 := sec4_smooth_error Zc rh hN16 hn hη hη4 hNη hA100 hAB.le hB hΓ
  have hsec5 := sec5_smooth_eval hN16 hn hη hη4 hNη hA100 hAB.le hB
  dsimp only at hsec5
  have hl1 : 1 ≤ Real.log N := by linarith only [hLog48]
  have hl0 : 0 ≤ Real.log N := by linarith only [hl1]
  have hl_pos : 0 < Real.log N := by linarith only [hl1]
  have hη_sqrt : 1 ≤ η * Real.sqrt N := by
    have h1 : (N : ℝ) ^ (2 / 5 : ℝ) = η * Real.sqrt N := by
      dsimp only [η]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNp]
      norm_num
    rw [← h1]
    exact Real.one_le_rpow hN1 (by norm_num)
  have hAη : 1 ≤ A * η := by
    have h1 : (N : ℝ) ^ (3 / 20 : ℝ) = A * η := by
      dsimp only [A, η]
      rw [← Real.rpow_add hNp]
      norm_num
    rw [← h1]
    exact Real.one_le_rpow hN1 (by norm_num)
  have herr3 : 32 * Real.sqrt N * (Real.log N) ^ 2 + 70 * (X * η) * (Real.log N) ^ 2 ≤
      (32 * (N : ℝ) ^ (-1 / 2 : ℝ) + 35 * (N : ℝ) ^ (-1 / 10 : ℝ)) * (N : ℝ) * (Real.log N) ^ 3 := by
    have hsq_eq : Real.sqrt N = (N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ ((1 : ℝ) + (-1 / 2 : ℝ)) := by norm_num
        _ = (N : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) := by rw [Real.rpow_add hNp, Real.rpow_one]
    have hlog23 : (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by
      calc (Real.log N) ^ 2 = (Real.log N) ^ 2 * 1 := by ring
        _ ≤ (Real.log N) ^ 2 * Real.log N := mul_le_mul_of_nonneg_left hl1 (sq_nonneg _)
        _ = (Real.log N) ^ 3 := by ring
    have heq3 : 32 * Real.sqrt N * (Real.log N) ^ 2 + 70 * (X * η) * (Real.log N) ^ 2 =
        (32 * (N : ℝ) ^ (-1 / 2 : ℝ) + 35 * (N : ℝ) ^ (-1 / 10 : ℝ)) * (N : ℝ) * (Real.log N) ^ 2 := by
      rw [hsq_eq]; dsimp only [X, η]; ring
    rw [heq3]
    exact mul_le_mul_of_nonneg_left hlog23 (by positivity)
  have herr4_CS :
      Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
        Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
          700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3)) ≤
      700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 3 := by
    have hη_sq_sqrt : η ≤ η ^ 2 * Real.sqrt N := by
      calc η = η * 1 := by ring
        _ ≤ η * (η * Real.sqrt N) := mul_le_mul_of_nonneg_left hη_sqrt hη.le
        _ = η ^ 2 * Real.sqrt N := by ring
    have hη_A2 : η / A ^ 2 ≤ η ^ 2 / A := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hA0) hA0]
      calc η * A = (A * η) * 1 := by ring
        _ ≤ (A * η) * (A * η) := mul_le_mul_of_nonneg_left hAη (by positivity)
        _ = η ^ 2 * A ^ 2 := by ring
    have h_A3 : 1 / A ^ 3 ≤ η ^ 2 / A := by
      rw [div_le_div_iff₀ (pow_pos hA0 3) hA0]
      have hAη2 : 1 ≤ (A * η) ^ 2 := one_le_pow₀ hAη
      calc 1 * A ≤ (A * η) ^ 2 * A := mul_le_mul_of_nonneg_right hAη2 hA0.le
        _ = η ^ 2 * A ^ 3 := by ring
    have hCS1 : 7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 ≤
        507200 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
      have h1 : η * (Real.log N) ^ 2 ≤ η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_right hη_sq_sqrt (sq_nonneg _)
      linarith only [h1]
    have hCS2 : (N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
          700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3) ≤
        (N : ℝ) ^ 2 * (770800 * η ^ 2 * (Real.log N) ^ 2 / A) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h1 : 10800 * η * (Real.log N) ^ 2 / A ^ 2 ≤ 10800 * η ^ 2 * (Real.log N) ^ 2 / A := by
        calc 10800 * η * (Real.log N) ^ 2 / A ^ 2 = (10800 * (Real.log N) ^ 2) * (η / A ^ 2) := by ring
          _ ≤ (10800 * (Real.log N) ^ 2) * (η ^ 2 / A) := mul_le_mul_of_nonneg_left hη_A2 (by positivity)
          _ = 10800 * η ^ 2 * (Real.log N) ^ 2 / A := by ring
      have h2 : 60000 * (Real.log N) ^ 2 / A ^ 3 ≤ 60000 * η ^ 2 * (Real.log N) ^ 2 / A := by
        calc 60000 * (Real.log N) ^ 2 / A ^ 3 = (60000 * (Real.log N) ^ 2) * (1 / A ^ 3) := by ring
          _ ≤ (60000 * (Real.log N) ^ 2) * (η ^ 2 / A) := mul_le_mul_of_nonneg_left h_A3 (by positivity)
          _ = 60000 * η ^ 2 * (Real.log N) ^ 2 / A := by ring
      exact (add_le_add (add_le_add h1 le_rfl) h2).trans_eq (by ring)
    have hprod_le : (507200 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
          ((N : ℝ) ^ 2 * (770800 * η ^ 2 * (Real.log N) ^ 2 / A)) ≤
        (700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2) ^ 2 := by
      have hsqrt_A : Real.sqrt N / A = ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
        dsimp only [A]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hNp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le]
        norm_num
      have hpow_eta : η ^ 2 * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (-3 / 40 : ℝ) := by
        dsimp only [η]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le, ← Real.rpow_add hNp]
        norm_num
      have hEq : (507200 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
            ((N : ℝ) ^ 2 * (770800 * η ^ 2 * (Real.log N) ^ 2 / A)) =
          (507200 * 770800 : ℝ) * ((η ^ 2 * (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) * (Real.log N) ^ 2) ^ 2) := by
        calc (507200 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
              ((N : ℝ) ^ 2 * (770800 * η ^ 2 * (Real.log N) ^ 2 / A))
            = (507200 * 770800 : ℝ) * (η ^ 4 * (Real.sqrt N / A) * (N : ℝ) ^ 2 * (Real.log N) ^ 4) := by ring
          _ = (507200 * 770800 : ℝ) * (η ^ 4 * ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (N : ℝ) ^ 2 * (Real.log N) ^ 4) := by
              rw [hsqrt_A]
          _ = _ := by ring
      rw [hEq, hpow_eta]
      have hnum : (507200 * 770800 : ℝ) ≤ 700000 ^ 2 := by norm_num
      have hsq_pos : 0 ≤ ((N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2) ^ 2 := sq_nonneg _
      calc (507200 * 770800 : ℝ) * ((N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2) ^ 2
          ≤ (700000 ^ 2 : ℝ) * ((N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hnum hsq_pos
        _ = _ := by ring
    have hsqrt_le :
        Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
          Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
            700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3)) ≤
        700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2 := by
      have h1 : 0 ≤ 7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 := by positivity
      calc Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
            Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
              700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3))
          ≤ Real.sqrt (507200 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
              Real.sqrt ((N : ℝ) ^ 2 * (770800 * η ^ 2 * (Real.log N) ^ 2 / A)) :=
            mul_le_mul (Real.sqrt_le_sqrt hCS1) (Real.sqrt_le_sqrt hCS2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt ((507200 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
              ((N : ℝ) ^ 2 * (770800 * η ^ 2 * (Real.log N) ^ 2 / A))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ ≤ Real.sqrt ((700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt hprod_le
        _ = 700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2 := Real.sqrt_sq (by positivity)
    calc Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
          Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
            700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3))
        ≤ 700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2 * 1 := by linarith only [hsqrt_le]
      _ ≤ 700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 2 * Real.log N :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = 700000 * (N : ℝ) ^ (-3 / 40 : ℝ) * (N : ℝ) * (Real.log N) ^ 3 := by ring
  have herr4 :
      1920 * (N : ℝ) * (Real.log N) ^ 3 / A + 1920 * (N : ℝ) * η * (Real.log N) ^ 4 +
        14400 * (N : ℝ) * (Real.log N) ^ 2 / A ^ 2 + 14400 * (N : ℝ) * η ^ 2 * (Real.log N) ^ 4 +
        Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
          Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
            700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3)) ≤
      (1920 * (N : ℝ) ^ (-1 / 4 : ℝ) + 1920 * (Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 10 : ℝ)) +
        14400 * (N : ℝ) ^ (-1 / 2 : ℝ) + 14400 * (Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 5 : ℝ)) +
        700000 * (N : ℝ) ^ (-3 / 40 : ℝ)) * (N : ℝ) * (Real.log N) ^ 3 := by
    have hA_inv : A⁻¹ = (N : ℝ) ^ (-1 / 4 : ℝ) := by
      dsimp only [A]; rw [← Real.rpow_neg hNp.le]; norm_num
    have hA2_inv : (A ^ 2)⁻¹ = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [hAsq, Real.sqrt_eq_rpow, ← Real.rpow_neg hNp.le]; norm_num
    have hη2_eq : η ^ 2 = (N : ℝ) ^ (-1 / 5 : ℝ) := by
      dsimp only [η]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNp.le]; norm_num
    have hlog23 : (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by
      calc (Real.log N) ^ 2 = (Real.log N) ^ 2 * 1 := by ring
        _ ≤ (Real.log N) ^ 2 * Real.log N := mul_le_mul_of_nonneg_left hl1 (sq_nonneg _)
        _ = (Real.log N) ^ 3 := by ring
    have ht1 : 1920 * (N : ℝ) * (Real.log N) ^ 3 / A =
        (1920 * (N : ℝ) ^ (-1 / 4 : ℝ)) * (N : ℝ) * (Real.log N) ^ 3 := by
      rw [div_eq_mul_inv, hA_inv]; ring
    have ht2 : 1920 * (N : ℝ) * η * (Real.log N) ^ 4 =
        1920 * (Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 10 : ℝ)) * (N : ℝ) * (Real.log N) ^ 3 := by
      dsimp only [η]; ring
    have ht3 : 14400 * (N : ℝ) * (Real.log N) ^ 2 / A ^ 2 ≤
        (14400 * (N : ℝ) ^ (-1 / 2 : ℝ)) * (N : ℝ) * (Real.log N) ^ 3 := by
      rw [div_eq_mul_inv, hA2_inv]
      calc 14400 * (N : ℝ) * (Real.log N) ^ 2 * (N : ℝ) ^ (-1 / 2 : ℝ)
          = (14400 * (N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ)) * (Real.log N) ^ 2 := by ring
        _ ≤ (14400 * (N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ)) * (Real.log N) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog23 (by positivity)
        _ = _ := by ring
    have ht4 : 14400 * (N : ℝ) * η ^ 2 * (Real.log N) ^ 4 =
        14400 * (Real.log (N : ℝ) ^ 1 * (N : ℝ) ^ (-1 / 5 : ℝ)) * (N : ℝ) * (Real.log N) ^ 3 := by
      rw [hη2_eq]; ring
    linarith only [ht1, ht2, ht3, ht4, herr4_CS]
  have herr5 :
      96 * (N : ℝ) * η * (Real.log N) ^ 3 + 92 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) +
        (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N) ^ 2 / A ≤
      (96 * (N : ℝ) ^ (-1 / 10 : ℝ) + 92 * (N : ℝ) ^ (-3 / 20 : ℝ) +
        (Real.log (N : ℝ))⁻¹ ^ 2 + (N : ℝ) ^ (-1 / 4 : ℝ)) * (N : ℝ) * (Real.log N) ^ 3 := by
    have hAη_inv : (A * η)⁻¹ = (N : ℝ) ^ (-3 / 20 : ℝ) := by
      dsimp only [A, η]
      rw [← Real.rpow_add hNp, ← Real.rpow_neg hNp.le]
      norm_num
    have hA_inv : A⁻¹ = (N : ℝ) ^ (-1 / 4 : ℝ) := by
      dsimp only [A]; rw [← Real.rpow_neg hNp.le]; norm_num
    have hlog23 : (Real.log N) ^ 2 ≤ (Real.log N) ^ 3 := by
      calc (Real.log N) ^ 2 = (Real.log N) ^ 2 * 1 := by ring
        _ ≤ (Real.log N) ^ 2 * Real.log N := mul_le_mul_of_nonneg_left hl1 (sq_nonneg _)
        _ = (Real.log N) ^ 3 := by ring
    have ht2 : 92 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) =
        92 * (N : ℝ) ^ (-3 / 20 : ℝ) * (N : ℝ) * (Real.log N) ^ 3 := by
      rw [div_eq_mul_inv, hAη_inv]; ring
    have ht3 : (N : ℝ) * Real.log N = (Real.log (N : ℝ))⁻¹ ^ 2 * (N : ℝ) * (Real.log N) ^ 3 := by
      field_simp [hl_pos.ne']
    have ht4 : (N : ℝ) * (Real.log N) ^ 2 / A ≤ (N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ) * (Real.log N) ^ 3 := by
      rw [div_eq_mul_inv, hA_inv]
      calc (N : ℝ) * (Real.log N) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ)
          = ((N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ)) * (Real.log N) ^ 2 := by ring
        _ ≤ ((N : ℝ) ^ (-1 / 4 : ℝ) * (N : ℝ)) * (Real.log N) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog23 (by positivity)
        _ = _ := by ring
    have ht1 : 96 * (N : ℝ) * η * (Real.log N) ^ 3 =
        96 * (N : ℝ) ^ (-1 / 10 : ℝ) * (N : ℝ) * (Real.log N) ^ 3 := by
      dsimp only [η]; ring
    linarith only [ht1, ht2, ht3, ht4]
  have heq_main : T (fun a b => f a * f b) + Complex.I * (D : ℂ) / 2 =
      (wTri N (wWide N X η) (fun a b => f_c Γ X a * f_c Γ X b) -
        I_tri (X * (1 - η)) (X * (1 + η)) N (f_c Γ X) (f_c Γ X)) +
      ((I_tri (X * (1 - η)) (X * (1 + η)) N (f_c Γ X) (f_c Γ X) -
        I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f₀ A B X)) +
       (I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f₀ A B X) + Complex.I * (D : ℂ) / 2)) := by
    have hT_eq : T (fun a b => f a * f b) = wTri N (wWide N X η) (fun a b => f_c Γ X a * f_c Γ X b) := rfl
    rw [hT_eq]
    ring
  rw [heq_main]
  have htri := (norm_add_le _ _).trans (add_le_add hsec3 ((norm_add_le _ _).trans (add_le_add hsec4 hsec5)))
  have hcomb :
      (32 * Real.sqrt N * (Real.log N) ^ 2 + 70 * (X * η) * (Real.log N) ^ 2) +
      ((1920 * (N : ℝ) * (Real.log N) ^ 3 / A + 1920 * (N : ℝ) * η * (Real.log N) ^ 4 +
        14400 * (N : ℝ) * (Real.log N) ^ 2 / A ^ 2 + 14400 * (N : ℝ) * η ^ 2 * (Real.log N) ^ 4 +
        Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
          Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
            700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3))) +
       (96 * (N : ℝ) * η * (Real.log N) ^ 3 + 92 * (N : ℝ) * (Real.log N) ^ 3 / (A * η) +
        (N : ℝ) * Real.log N + (N : ℝ) * (Real.log N) ^ 2 / A)) ≤
      errNorm N * (N : ℝ) * (Real.log N) ^ 3 := by
    unfold errNorm
    linarith only [herr3, herr4, herr5]
  exact (htri.trans hcomb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hErr_lt.le hNp.le) (by positivity))
