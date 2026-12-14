import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairSeries
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.IterCore

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairData.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Paired Kloosterman coefficients
We use the first disk for the deformation variable and extract the second one formally.
-/

noncomputable section
namespace Dwork.Birch
open Filter Topology PowerSeries
open scoped Kronecker Matrix.Norms.Elementwise
variable {p : ℕ} [Fact p.Prime]

/-- Frobenius product indexed by a product type. -/
def AIter9 (M : Matrix I9 I9 (TateDisk p (rc p))) :
    ℕ → (z : ℂ_[p]) → ‖z‖ ≤ 1 → Matrix I9 I9 ℂ_[p]
  | 0, _, _ => 1
  | r + 1, z, hz =>
      M.map (TateDisk.eval (z ^ (p ^ r))
        ((Iter.norm_pow_le z hz _).trans (rc_gt p).le)) * AIter9 M r z hz

namespace Pair

variable (θ : TateDisk p (rd p)) (K : Matrix (Fin 3) (Fin 3) (TateDisk p (rk p)))
  (a b : ℂ_[p])

/-- The formal product in the integration variable. -/
def series : Matrix I9 I9 (PowerSeries (TateDisk p (rc p))) :=
  scaled (r := rc p) 1 θ • (K.map (scaled (r := rc p) (a • TateDisk.T ^ 3)) ⊗ₖ K.map (scaled (r := rc p) (b • TateDisk.T)))

def m (n : ℕ) : Matrix I9 I9 (TateDisk p (rc p)) := (series θ K a b).map (coeff n)

def initial := K.map TateDisk.evalZero ⊗ₖ K.map TateDisk.evalZero

theorem series_apply (i j : I9) :
    series θ K a b i j =
      scaled (r := rc p) 1 θ * (scaled (r := rc p) (a • TateDisk.T ^ 3) (K i.1 j.1) *
        scaled (r := rc p) (b • TateDisk.T) (K i.2 j.2)) := rfl

theorem m_zero (hθ : θ.coeff 0 = 1) :
    m θ K a b 0 = (initial K).map (algebraMap ℂ_[p] (TateDisk p (rc p))) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [m, Matrix.map_apply, series_apply, coeff_zero_eq_constantCoeff, map_mul,
    initial, Matrix.kronecker_apply, TateDisk.evalZero_apply]
  simp only [← coeff_zero_eq_constantCoeff, coeff_scaled, pow_zero, Algebra.smul_def,
    hθ, map_one, one_mul, mul_one]

private theorem map_scaled_const {r R : PosReal} (f : TateDisk p r)
    {z : TateDisk p R} (hz : z.coeff 0 = 0) :
    PowerSeries.map (TateDisk.evalZero (p := p) (r := R)).toRingHom (scaled z f) =
      C (f.coeff 0) := by
  ext n
  rw [coeff_map, coeff_scaled, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_smul,
    map_pow, TateDisk.evalZero_apply, hz, coeff_C]
  cases n <;> simp

theorem m_evalZero (n : ℕ) :
    (m θ K a b n).map TateDisk.evalZero = θ.coeff n • initial K := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  change TateDisk.evalZero (coeff n (series θ K a b (i,j) (k,l))) =
    θ.coeff n * (TateDisk.evalZero (K i k) * TateDisk.evalZero (K j l))
  let V := (TateDisk.evalZero (p := p) (r := rc p)).toRingHom
  change V _ = _
  rw [← coeff_map, series_apply, map_mul (PowerSeries.map V), map_mul (PowerSeries.map V)]
  have hx : (a • (TateDisk.T : TateDisk p (rc p)) ^ 3).coeff 0 = 0 := by
    rw [← TateDisk.evalZero_apply, map_smul, map_pow]
    simp
  have hy : (b • (TateDisk.T : TateDisk p (rc p))).coeff 0 = 0 := by simp
  rw [map_scaled_const _ hx, map_scaled_const _ hy, ← map_mul (C (R := ℂ_[p])), coeff_mul_C,
    coeff_map, coeff_scaled, one_pow]
  simp [V, Algebra.smul_def]

theorem radius_prod (p : ℕ) [Fact p.Prime] :
    (rc p).1 ^ 3 * (rd p).1 ≤ (rk p).1 := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [rc_val, rd_val, rk_val, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hp.le),
    ← Real.rpow_add (zero_lt_one.trans hp)]
  apply Real.rpow_le_rpow_of_exponent_le hp.le
  field_simp
  norm_num

theorem scaled_theta (θ : TateDisk p (rd p)) :
    Decays (rd p) (scaled (1 : TateDisk p (rc p)) θ) :=
  scaled_decays _ _ _ (by rw [norm_one, one_mul])

theorem scaled_right {b : ℂ_[p]} (hb : ‖b‖ = 1) (f : TateDisk p (rk p)) :
    Decays (rd p) (scaled (b • (TateDisk.T : TateDisk p (rc p))) f) := by
  refine scaled_decays _ _ _ ?_
  rw [norm_smul, hb, one_mul, TateDisk.norm_T]
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (rc_gt p).le (by decide : 3 ≠ 0))
    (rd p).2.le).trans (radius_prod p)

theorem scaled_left {a : ℂ_[p]} (ha : ‖a‖ = 1) (f : TateDisk p (rk p)) :
    Decays (rd p) (scaled (a • (TateDisk.T : TateDisk p (rc p)) ^ 3) f) := by
  refine scaled_decays _ _ _ ?_
  rw [norm_smul, ha, one_mul]
  refine (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (rd p).2.le).trans ?_
  rw [TateDisk.norm_T]
  exact radius_prod p

theorem series_decays {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (i j : I9) :
    Decays (rd p) (series θ K a b i j) := by
  rw [series_apply]
  exact (scaled_theta θ).mul ((scaled_left ha _).mul (scaled_right hb _))

theorem bound {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Tendsto (fun n => ‖m θ K a b n‖ * (rd p).1 ^ n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n =>
    hc.trans_le (mul_nonneg (norm_nonneg _) (pow_pos (rd p).2 n).le), fun ε hε => ?_⟩
  have h : ∀ᶠ n : ℕ in atTop, ∀ i j, ‖m θ K a b n i j‖ * (rd p).1 ^ n < ε / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (series_decays θ K ha hb i j).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have hR := pow_pos (rd p).2 n
  exact (le_div_iff₀ hR).mp ((Matrix.norm_le_iff (div_nonneg (half_pos hε).le hR.le)).2
    fun i j => (le_div_iff₀ hR).mpr (hn i j).le)

end Pair
end Dwork.Birch
