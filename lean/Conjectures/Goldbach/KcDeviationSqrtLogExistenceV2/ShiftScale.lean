import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.CriticalScale
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PrimeMinorMoment
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ConditionalReduction

open Filter Finset Real KcSqrtLogArcs KcSqrtLogReduction
open scoped Topology

namespace KcSqrtLogScale

noncomputable def primeScale (C P : ℝ) (d M : ℕ) : ℝ :=
  (width C M / P) ^ (1/(d:ℝ))

theorem width_atTop {C : ℝ} (hC : 1 ≤ C) :
    Tendsto (fun M : ℕ => width C M) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_width hC (B:=1) le_rfl)).mono
    fun _ h => h.1

theorem primeScale_atTop {C P : ℝ} {d : ℕ} (hC : 1 ≤ C) (hP : 0 < P) (hd : 0 < d) :
    Tendsto (primeScale C P d) atTop atTop := by
  exact (tendsto_rpow_atTop (by positivity : 0 < 1/(d:ℝ))).comp
    ((width_atTop hC).atTop_div_const hP)

theorem primeScale_eq {C P : ℝ} {d M : ℕ} (hP : 0 < P) (hd : d ≠ 0)
    (hW : 0 ≤ width C M) : P*(primeScale C P d M)^d = width C M := by
  rw [primeScale, one_div, rpow_inv_natCast_pow (div_nonneg hW hP.le) hd]
  field_simp

theorem arcWidth_zero (K : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    Tendsto (fun M : ℕ => K/width C M) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (width_atTop hC)

theorem arcWidth_bounds (K : ℝ) (Q : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ M : ℕ in atTop, K/width C M ≤ 1/2 ∧ 2*(K/width C M)*(Q:ℝ)^2 < 1 := by
  have ht := arcWidth_zero K hC
  have ht' := (ht.const_mul 2).mul_const ((Q:ℝ)^2)
  simp only [mul_zero, zero_mul] at ht'
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    ht'.eventually_lt_const zero_lt_one] with M h1 h2 using ⟨h1.le, h2⟩

theorem shift_geometry {C P : ℝ} {d : ℕ} (hC : 1 ≤ C) (hP : 32*(2:ℝ)^d ≤ P)
    (hd : 2 ≤ d) :
    ∀ᶠ M : ℕ in atTop,
      let W := width C M
      let Y := primeScale C P d M
      16 ≤ W ∧ W+2 ≤ (M:ℝ)/2 ∧ P*Y^d = W ∧
      ∀ r ∈ primes Y, r.Prime ∧ 2*r^d ≤ M ∧ (r:ℝ)^d ≤ W ∧
        ∀ plus : Bool, (Even M → Even (Shift M d r plus)) ∧ |(Shift M d r plus : ℝ)-M| ≤ W/16 := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  filter_upwards [(width_atTop hC).eventually_ge_atTop 16,
    tendsto_natCast_atTop_atTop.eventually (eventually_width hC (B:=4) (by norm_num))]
    with M hW hM
  let W := width C M
  let Y := primeScale C P d M
  change 16 ≤ W at hW
  change sqrt M ≤ W ∧ 4*W ≤ M at hM
  have hW0 : 0 ≤ W := by linarith
  have hY : 0 ≤ Y := rpow_nonneg (div_nonneg hW0 hp.le) _
  have he : P*Y^d = W := primeScale_eq hp (by omega) hW0
  refine ⟨hW, by linarith [hM.2], he, ?_⟩
  intro r hr
  obtain ⟨hr, hpr⟩ := mem_filter.mp hr
  have hu := (Nat.cast_le (α:=ℝ)).mpr (mem_Ioc.mp hr).2
  have hrY := hu.trans (Nat.floor_le (show 0 ≤ 2*Y by positivity))
  have hr0 := pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) d
  have hrd : 32*(r:ℝ)^d ≤ W := calc
    _ ≤ 32*(2*Y)^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg r) hrY d) (by norm_num)
    _ = (32*2^d)*Y^d := by rw [mul_pow]; ring
    _ ≤ P*Y^d := mul_le_mul_of_nonneg_right hP (pow_nonneg hY _)
    _ = W := he
  have hshift : 2*r^d ≤ M := by
    exact_mod_cast (show 2*(r:ℝ)^d ≤ M by linarith [hM.2])
  refine ⟨hpr, hshift, by linarith, ?_⟩
  intro plus
  cases plus <;> simp only [Shift, Bool.false_eq_true, ite_false, ite_true, Nat.cast_sub hshift,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, abs_le]
  · refine ⟨?_, by constructor <;> linarith⟩
    rintro ⟨k, hk⟩
    exact ⟨k-r^d, by omega⟩
  · refine ⟨?_, by constructor <;> linarith⟩
    rintro ⟨k, hk⟩
    exact ⟨k+r^d, by omega⟩

end KcSqrtLogScale
