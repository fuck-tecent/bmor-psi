import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsLevel
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTrunc

/- TwoDirectionPower -/
section

/-! Choose the even power of a fixed test polynomial at a variable scale. -/

namespace Lin2.Pressure
open Filter
open scoped Topology

private theorem length_bounds :
    ∀ᶠ N : ℕ in atTop, Real.log N ≤ (Real.log 2 + 0.000002)*(len N:ℝ) ∧
      (len N:ℝ) ≤ 2 * Real.log N := by
  have h₀ : (0.25:ℝ) < factor := by
    unfold factor
    rw [lt_div_iff₀ (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have h₁ : factor < Real.log 2 / 2 + 0.000001 := by
    linarith [factor_le, Real.log_two_gt_d9]
  filter_upwards [len_grows.eventually (eventually_gt_atTop 0),
    len_scale.eventually (lt_mem_nhds h₀), len_scale.eventually (gt_mem_nhds h₁)] with N hN hl hu
  have hL : 0 < 2 * (len N : ℝ) := by positivity
  have hl' := (lt_div_iff₀ hL).mp hl
  have hu' := (div_lt_iff₀ hL).mp hu
  constructor <;> linarith only [hl', hu']

private theorem frequency_bound (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, len N * d * 2^(len N+1) ≤ N := by
  have hlim := (len_mul_bound 1).const_mul (4*(d:ℝ))
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0:ℕ), length_bounds,
    hlim.eventually (gt_mem_nhds zero_lt_one)] with N hN hl hh
  have h : 4*(d:ℝ)*((2:ℝ)^len N * Real.log N ^ 1 / N) < 1 := hh
  rw [pow_one, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  have he : (len N:ℝ) * d * 2^(len N+1) ≤ N := by
    rw [pow_succ]
    calc
      _ ≤ (2 * Real.log N) * d * ((2:ℝ)^len N * 2) := by gcongr; exact hl.2
      _ = 4*(d:ℝ)*((2:ℝ)^len N * Real.log N) := by ring
      _ ≤ _ := h.le
  exact_mod_cast he

theorem absorb_const (C d : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, Trunc.y N ≤ 2*Z →
      C + d * Real.log N ≤ (Z:ℝ)^η := by
  have hl := (((Trunc.log_div_y 0 hη).const_mul C).add
    ((Trunc.log_div_y 1 hη).const_mul d)).const_mul ((2:ℝ)^η)
  simp only [mul_zero, add_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with N hN Z hZ
  have hy : 0 < (Trunc.y N:ℝ) := by exact_mod_cast Trunc.y_pos N
  have h : (2:ℝ)^η * (C * (Real.log N ^ 0 / (Trunc.y N:ℝ)^η) +
      d * (Real.log N ^ 1 / (Trunc.y N:ℝ)^η)) < 1 := hN
  rw [pow_zero, pow_one, ← mul_div_assoc, ← mul_div_assoc, mul_one, ← add_div,
    ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) η)
  refine h.le.trans ?_
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow hy.le (by exact_mod_cast hZ) hη.le

private theorem choose_even {ρ : ℝ} (hρ : 0 < ρ) {T : ℕ} (hT : 0 < T) (Z : ℕ) :
    ∃ k : ℕ, Even k ∧ (k:ℝ)*T*ρ ≤ Real.log Z ∧
      Real.log Z ≤ ((k:ℝ)*T + 2*T)*ρ := by
  have ha : 0 < 2*(T:ℝ)*ρ := by positivity
  let x := Real.log Z / (2*T*ρ)
  refine ⟨2*⌊x⌋₊, even_two_mul _, ?_, ?_⟩
  · have h := (le_div_iff₀ ha).mp (Nat.floor_le (show 0 ≤ x from
      div_nonneg (Real.log_natCast_nonneg _) ha.le))
    push_cast
    linarith only [h]
  · have h := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one x)
    push_cast
    linarith only [h]


private theorem pay_power {B G ρ C η Z s T D : ℝ} (hZ : 0 < Z) (hs : 0 ≤ s)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 < η) (hη' : η ≤ 1/10)
    (hb : (1+2*η)*ρ ≤ B) (hg : G ≤ (1-2*η)*ρ)
    (hlo : s*ρ ≤ Real.log Z) (hhi : Real.log Z ≤ (s+2*T)*ρ)
    (hd : Real.exp (2*T*B)*C + D ≤ Z^η) :
    Z^2 * (Real.exp (-s*B) * C) + D * Real.exp (s*G) ≤ Z^(1-η) := by
  have h₁ : Z^2 * Real.exp (-s*B) ≤ Real.exp (2*T*B) * Z^(1-2*η) := by
    rw [← Real.rpow_two, Real.rpow_def_of_pos hZ, Real.rpow_def_of_pos hZ, ← Real.exp_add,
      ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hhi (show 0 ≤ 1+2*η by positivity),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ s+2*T by positivity)]
  have h₂ : Real.exp (s*G) ≤ Z^(1-2*η) := by
    rw [Real.rpow_def_of_pos hZ, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hg hs,
      mul_le_mul_of_nonneg_right hlo (show 0 ≤ 1-2*η by linarith)]
  calc
    _ ≤ Real.exp (2*T*B) * Z^(1-2*η) * C + D * Z^(1-2*η) := by
      rw [← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ hC) (mul_le_mul_of_nonneg_left h₂ hD)
    _ = (Real.exp (2*T*B)*C + D) * Z^(1-2*η) := by ring
    _ ≤ Z^η * Z^(1-2*η) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by rw [← Real.rpow_add hZ]; ring_nf

theorem direction_power {α B G : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hb : α * Real.log 2 + 0.000004 ≤ B) (hg : G + 0.000004 ≤ B)
    {T : ℕ} (hT : 0 < T) (d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/10 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Z : ℕ, Trunc.y N ≤ 2*Z → (Z:ℝ) ≤ (N:ℝ)^α →
        ∃ k : ℕ, Even k ∧ (k:ℝ)*T ≤ len N ∧ k*d*2^(len N+1) ≤ N ∧
          (Z:ℝ)^2 * (Real.exp (-((k:ℝ)*T)*B) * C) +
            ((k:ℝ)*d + 1) * Real.exp ((k:ℝ)*T*G) ≤ (Z:ℝ)^(1-η) := by
  let ρ := B - 0.000002
  have hρ : 0 < ρ := by
    unfold ρ
    linarith [mul_nonneg ha (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  let η := min (1/10) (0.000001/ρ)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/10 := min_le_left _ _
  have hηρ : η*ρ ≤ 0.000001 := (le_div_iff₀ hρ).mp (min_le_right _ _)
  have hb' : (1+2*η)*ρ ≤ B := by unfold ρ at *; linarith only [hηρ]
  have hg' : G ≤ (1-2*η)*ρ := by unfold ρ at *; linarith only [hηρ,hg]
  refine ⟨η, hη, hη', ?_⟩
  filter_upwards [length_bounds, frequency_bound d, eventually_gt_atTop (0:ℕ),
    absorb_const (Real.exp (2*T*B)*C + 1) (2*d) hη] with N hL hf hN hA Z hy hz
  have hZ : 0 < (Z:ℝ) := by
    have := Trunc.y_pos N
    exact_mod_cast (by omega : 0 < Z)
  have hlog := Real.log_le_log hZ hz
  rw [Real.log_rpow (by positivity)] at hlog
  obtain ⟨k, hke, hlo, hhi⟩ := choose_even hρ hT Z
  have hkL : (k:ℝ)*T ≤ (len N:ℝ) := by
    apply le_of_mul_le_mul_right _ hρ
    refine hlo.trans (hlog.trans ((mul_le_mul_of_nonneg_left hL.1 ha).trans ?_))
    rw [← mul_assoc, mul_comm (len N:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold ρ
    linarith only [hb, ha']
  have hk : (k:ℝ) ≤ (len N:ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hT : (1:ℝ) ≤ T)) hkL
  have hk' : k ≤ len N := by exact_mod_cast hk
  refine ⟨k, hke, hkL, le_trans (by gcongr) hf, pay_power hZ (by positivity)
    (by positivity) hC (by positivity) hη hη' hb' hg' hlo hhi ?_⟩
  refine le_trans ?_ (hA Z hy)
  linarith only [mul_le_mul_of_nonneg_right (hk.trans hL.2) (Nat.cast_nonneg (α := ℝ) d)]

end Lin2.Pressure

end
