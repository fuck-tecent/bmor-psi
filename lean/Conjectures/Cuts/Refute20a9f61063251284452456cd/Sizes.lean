import Conjectures.Cuts.Refute20a9f61063251284452456cd.Scale

noncomputable section
namespace Shift20.Dir
open Filter

set_option maxHeartbeats 350000 in
theorem sizes (hp : PrimeControl) (m : ℕ) (hm : 2 ≤ m) (α : ℝ)
    (ha : 0 < α) (ha' : α < 1/10) :
    ∀ᶠ K : ℕ in atTop,
      Sizes m K ⌊(K:ℝ)^(1/2-α)⌋₊ ⌊(K:ℝ)^(1/2-2*α)⌋₊
        (edge m (step m K) (m-1)) ⌊step m K⌋₊ := by
  obtain ⟨C,hC⟩ := primeData hp
  have hm₀ : 0 < m := by omega
  have ht := step_toTop hm₀
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps : 0 < Real.log 2 / (16 * (m:ℝ)^2) := by positivity
  have hsmall : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (Real.log 2 / (16*(m:ℝ)^2))*‖x‖ :=
    (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop) heps
  have hsmall' := ht.eventually hsmall
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (3 * (m:ℝ)/α),
    ht.eventually_ge_atTop (2 * (8*C + eulerLoss + Real.log 2) / Real.log 2),
    hsmall'] with K hK hu hlarge hcost hlog
  let u := step m K
  let z := edge m u (m-1)
  let H := ⌊u⌋₊
  let X := ⌊(K:ℝ)^(1/2-α)⌋₊
  let R := ⌊(K:ℝ)^(1/2-2*α)⌋₊
  change Sizes m K X R z H
  change 1 ≤ u at hu
  change 3 * (m:ℝ)/α ≤ u at hlarge
  change 2 * (8*C+eulerLoss+Real.log 2) / Real.log 2 ≤ u at hcost
  change ‖Real.log u‖ ≤ (Real.log 2 / (16*(m:ℝ)^2))*‖u‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hu), Real.norm_of_nonneg (by linarith)] at hlog
  have hK₁ : 1 ≤ (K:ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hK₀ : 0 < (K:ℝ) := by linarith
  have huz := step_pow hm₀ (by omega : 1 ≤ K)
  change u^(m*m) = Real.log K at huz
  have hz₁ : 1 ≤ z := edge_one hu _ _
  have hzexp : (z:ℝ) ≤ Real.exp (u^((m-1)*m)) := Nat.floor_le (by positivity)
  have hH : (H:ℝ) ≤ u := Nat.floor_le (by linarith)
  have hlarge' := (div_le_iff₀ ha).mp hlarge
  have hpow : u ≤ u^(m-1) := by
    simpa using (pow_le_pow_right₀ hu (by omega : 1 ≤ m-1))
  have hpartition : (m-1)*m + 1 + (m-1) = m*m := by
    rw [show (m-1)*m = m*m-m by
      rw [Nat.sub_mul, one_mul]]
    have hmle : m ≤ m*m := by
      simpa only [one_mul] using Nat.mul_le_mul_right m (by omega : 1 ≤ m)
    omega
  have hlogbound : (3*(m:ℝ)) * ((H:ℝ) * u^((m-1)*m)) ≤ α * Real.log K := by
    calc
      _ ≤ (3*(m:ℝ)) * (u * u^((m-1)*m)) := by gcongr
      _ ≤ (u*α) * (u * u^((m-1)*m)) := by gcongr
      _ ≤ α * (u^((m-1)*m) * u * u^(m-1)) := by
        calc
          _ = α * (u^((m-1)*m) * u * u) := by ring
          _ ≤ _ := by gcongr
      _ = _ := by rw [← pow_succ, ← pow_add, hpartition, huz]
  have hpacked : (((z^H)^m * (z^H)^m * (z^H)^m : ℕ):ℝ) ≤ (K:ℝ)^α := by
    simp only [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (Real.exp (u^((m-1)*m))^H)^m *
          (Real.exp (u^((m-1)*m))^H)^m *
          (Real.exp (u^((m-1)*m))^H)^m := by gcongr
      _ = Real.exp ((3*(m:ℝ))*((H:ℝ)*u^((m-1)*m))) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (α * Real.log K) := Real.exp_le_exp.mpr hlogbound
      _ = (K:ℝ)^α := by rw [Real.rpow_def_of_pos hK₀, mul_comm α]
  have hαK : (K:ℝ)^α ≤ K := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK₁ (by linarith : α ≤ 1)
  have hXX : (X:ℝ) ≤ (K:ℝ)^(1/2-α) := Nat.floor_le (by positivity)
  have hRR : (R:ℝ) ≤ (K:ℝ)^(1/2-2*α) := Nat.floor_le (by positivity)
  have hZ : 1 ≤ ((z^H:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ hz₁ : 1 ≤ z^H)
  have hZm : 1 ≤ (((z^H)^m:ℕ):ℝ) := by
    exact_mod_cast (one_le_pow₀ (one_le_pow₀ hz₁) : 1 ≤ (z^H)^m)
  have hprefix : (((z^H)^m * (z^H)^m:ℕ):ℝ) ≤ (K:ℝ)^α := by
    apply le_trans _ hpacked
    push_cast
    apply le_mul_of_one_le_right
    · positivity
    · exact_mod_cast hZm
  have hZsmall : ((z^H:ℕ):ℝ) ≤ (K:ℝ)^α := by
    apply le_trans _ hprefix
    have hpow' : ((z^H:ℕ):ℝ) ≤ (((z^H)^m:ℕ):ℝ) := by
      push_cast
      simpa using pow_le_pow_right₀ hZ (by omega : 1 ≤ m)
    rw [Nat.cast_mul]
    exact hpow'.trans (le_mul_of_one_le_right (by positivity) hZm)
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_trans (Nat.floor_mono (Real.exp_le_exp.mpr ?_))
      (show ⌊Real.exp (Real.log (K:ℝ))⌋₊ ≤ K from by rw [Real.exp_log hK₀, Nat.floor_natCast])
    rw [← huz]
    exact pow_le_pow_right₀ hu (by omega)
  · exact Nat.floor_pos.mpr (by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hK₁
        (by linarith : 0 ≤ 1/2-2*α))
  · have hXK : (K:ℝ)^(1/2-α) ≤ K := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK₁
        (by linarith : 1/2-α ≤ 1)
    exact_mod_cast hXX.trans hXK
  · apply Nat.le_floor
    calc
      _ ≤ (K:ℝ)^α * (K:ℝ)^(1/2-2*α) := by
        rw [Nat.cast_mul]
        gcongr
      _ = _ := by rw [← Real.rpow_add hK₀]; ring_nf
  · apply (@Nat.cast_le ℝ _ _ _ _ _).mp
    push_cast
    calc
      (X:ℝ)*(R:ℝ) ≤ (K:ℝ)^(1/2-α) * (K:ℝ)^(1/2-2*α) := by gcongr
      _ ≤ K := by
        rw [← Real.rpow_add hK₀]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK₁
          (by linarith : (1/2-α) + (1/2-2*α) ≤ 1)
  · apply (@Nat.cast_le ℝ _ _ _ _ _).mp
    push_cast
    calc
      (X:ℝ)*(z:ℝ)^H ≤ (K:ℝ)^(1/2-α) * (K:ℝ)^α :=
        mul_le_mul hXX (by exact_mod_cast hZsmall) (by positivity) (by positivity)
      _ ≤ K := by
        rw [← Real.rpow_add hK₀]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK₁
          (by linarith : (1/2-α) + α ≤ 1)
  · exact_mod_cast hpacked.trans hαK
  · have hc₁ := harm_base hC hK huz
    have hc₂ := (div_le_iff₀ hl₂).mp hcost
    have hc₃ := Nat.lt_floor_add_one u
    have hc₄ := (le_div_iff₀ (show 0 < 16*(m:ℝ)^2 by positivity)).mp
      (show Real.log u ≤ (Real.log 2*u)/(16*(m:ℝ)^2) by simpa [div_mul_eq_mul_div] using hlog)
    rw [highCost, div_le_one (by positivity : 0 < (2:ℝ)^H),
      ← Real.exp_log (by norm_num : 0 < (2:ℝ)), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hc₃.le hl₂.le]

end Shift20.Dir
