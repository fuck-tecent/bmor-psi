import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Base

open Filter
open scoped Classical

noncomputable section

namespace YuAlmostEqual

def windowExponent : ℝ := 17/30
def arcExponent : ℝ := 1/1000
def primeCutoff (k N : ℕ) : ℕ := ⌊(N:ℝ)^(windowExponent/(k:ℝ))/4⌋₊
def halfWindow (k N : ℕ) : ℕ := (2*primeCutoff k N)^k
def arcScale (N : ℕ) : ℝ := (N:ℝ)^arcExponent
def denominators (N : ℕ) : ℕ := ⌊arcScale N⌋₊
def dirichletLimit (N : ℕ) : ℕ := ⌊(N:ℝ)^(1/10:ℝ)⌋₊
def radius (k N : ℕ) : ℝ := arcScale N / (halfWindow k N : ℝ)

theorem floor_comparison {x : ℝ} (hx : 2 ≤ x) :
    x/2 ≤ (⌊x⌋₊:ℝ) ∧ (⌊x⌋₊:ℝ) ≤ x := by
  have h := Nat.lt_floor_add_one x
  exact ⟨by linarith, Nat.floor_le (by linarith)⟩

theorem eventually_nat_rpow_ge {e : ℝ} (he : 0 < e) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A ≤ (N:ℝ)^e :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A

theorem eventually_const_le_pow_gap {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C*(N:ℝ)^a ≤ (N:ℝ)^b := by
  filter_upwards [eventually_nat_rpow_ge (sub_pos.mpr hab) C,
    eventually_ge_atTop (1:ℕ)] with N h hn
  have hN : (0:ℝ) < N := by positivity
  calc
    _ ≤ (N:ℝ)^(b-a)*(N:ℝ)^a := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add hN, sub_add_cancel]

theorem eventually_log_pow_le {e : ℝ} (he : 0 < e) (m : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * Real.log (N:ℝ)^m ≤ (N:ℝ)^e := by
  let K : ℝ := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) he).bound (inv_pos.mpr hK)
  have ht : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h, eventually_ge_atTop (1:ℕ)] with N hN h1
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  change ‖Real.log (N:ℝ)^(m:ℝ)‖ ≤ K⁻¹ * ‖(N:ℝ)^e‖ at hN
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
  have hC : C ≤ K := le_max_right _ _
  calc
    _ ≤ K * Real.log (N:ℝ)^m := mul_le_mul_of_nonneg_right hC (pow_nonneg hlog _)
    _ ≤ _ := (le_inv_mul_iff₀ hK).mp hN

end YuAlmostEqual
