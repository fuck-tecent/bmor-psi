import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitDecay
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldPrice

/-! One truncation estimate for both Poisson formulas. Two powers pay for summability; all other powers only compare to the support radius. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter Fold

def modes (J : ℝ) : Finset ℤ := Icc (-(⌊J⌋₊:ℤ)) (⌊J⌋₊:ℤ)

theorem large_mode {m : ℤ} {J : ℝ} (hm : m ∉ modes J) : J < |(m:ℝ)| := by
  by_contra! hle
  have hv : m.natAbs ≤ ⌊J⌋₊ := Nat.le_floor (by simpa using hle)
  simp only [modes,mem_Icc] at hm
  omega

theorem small_mode {m : ℤ} {J : ℝ} (hj : 0 ≤ J) (hm : m ∈ modes J) : |(m:ℝ)| ≤ J := by
  have hv := mem_Icc.mp hm
  have ha : m.natAbs ≤ ⌊J⌋₊ := by omega
  simpa using (show (m.natAbs:ℝ) ≤ J from (Nat.cast_le.mpr ha).trans (Nat.floor_le hj))

private theorem depth_exists : ∃ n : ℕ, n = 32000000 := ⟨_, rfl⟩

def depth : ℕ := depth_exists.choose

theorem depth_eq : depth = 32000000 := depth_exists.choose_spec

theorem wpow (x n : ℕ) : W x ^ (1000000*n) = (x:ℝ)^n := by
  rw [W,← pow_mul,← mul_assoc]
  exact l_pow_big x n

private theorem tail_pow {x P R q W₀ J A : ℝ} {f : ℝ → ℂ} {k : ℕ}
    (hx : 0 < x) (hr : 0 < R) (hq : 0 < q) (hw : 0 < W₀) (hk : W₀^k = x^32)
    (hs : Supported f) (hf : Reg (k+2) A P f)
    (hsize : P*q/R ≤ x^2) (hgap : W₀*(P*q/R) ≤ J) {m : ℤ} (hm : m ∉ modes J) :
    x^5 * ‖𝓕 f ((m:ℝ)*R/q)‖ ≤ 8*A / x^23 * (1/(m:ℝ)^2) := by
  have hp := hf.scale
  have hA := hf.base
  let z := (m:ℝ)*R/q
  have h₀ : 0 < |(m:ℝ)| := lt_of_le_of_lt (by positivity : 0 ≤ W₀*(P*q/R))
    (hgap.trans_lt (large_mode hm))
  have hm' : 0 < (m:ℝ)^2 := by rw [← sq_abs]; positivity
  have he : |z| * (P*q/R) = |(m:ℝ)| * P := by
    rw [show |z| = |(m:ℝ)| * R/q by rw [show z = _ from rfl,abs_div,abs_mul,
      abs_of_pos hr,abs_of_pos hq]]
    field_simp
  have hh : W₀ * P ≤ |z| := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < P*q/R)
    rw [he,mul_right_comm W₀]
    exact mul_le_mul_of_nonneg_right (hgap.trans (large_mode hm).le) (by positivity)
  have hs' : |(m:ℝ)| * P ≤ |z| * x^2 := by rw [← he]; gcongr
  have hfin : x^5 * ‖𝓕 f z‖ * (m:ℝ)^2 * x^23 * (x^9 * P^(k+2)) ≤
      8*A * (x^9 * P^(k+2)) := by
    calc
      _ = x^5 * ‖𝓕 f z‖ * (|(m:ℝ)| * P)^2 * (W₀*P)^k := by
        rw [mul_pow,mul_pow,hk,sq_abs,pow_add]; ring
      _ ≤ x^5 * ‖𝓕 f z‖ * (|z| * x^2)^2 * |z|^k := by gcongr
      _ = |z|^(k+2) * ‖𝓕 f z‖ * x^9 := by rw [pow_add]; ring
      _ ≤ 8*A * P^(k+2) * x^9 := mul_le_mul_of_nonneg_right (decay hf hs z) (by positivity)
      _ = _ := by ring
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hm',le_div_iff₀ (by positivity : 0 < x^23)]
  exact le_of_mul_le_mul_right hfin (by positivity)

theorem tail (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ {P R q J : ℝ} {f : ℝ → ℂ} {g : ℤ → ℂ},
      0 < R → 0 < q → Supported f → Reg (depth+2) A P f →
      P*q/R ≤ (x:ℝ)^2 → W x*(P*q/R) ≤ J →
      (∀ m ∉ modes J, ‖g m‖ ≤ (x:ℝ)^5 * ‖𝓕 f ((m:ℝ)*R/q)‖) →
      ‖(∑' m : ℤ, g m) - ∑ m ∈ modes J, g m‖ ≤ 1/(x:ℝ)^22 := by
  let B := ∑' m : ℤ, 1/(m:ℝ)^2
  filter_upwards [eventually_gt_atTop 0, tall_aux,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*A*B))]
      with x hx hw hc
  have hk : W x ^ depth = (x:ℝ)^32 := by rw [depth_eq]; exact wpow x 32
  generalize W x = V at hw hk ⊢
  intro P R q J f g hr hq hs hf hp hj hg
  have hA := hf.base
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hw' : 0 < V := lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) hw.1
  change 8 * A * B ≤ (x:ℝ) at hc
  have hv := @tail_pow (x:ℝ) P R q V J A f depth hx' hr hq hw' hk hs hf hp hj
  have h := poisson_tail (modes J) g (8*A/(x:ℝ)^23) (by positivity)
    (fun m hm => (hg m hm).trans (hv hm))
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hc (show 0 ≤ (x:ℝ)^23 by positivity)).trans_eq
    (by rw [show 23 = 22+1 by rfl,pow_succ];field_simp)

end TDAP.Complete
end
