import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Normed

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairSeries.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Weighted series in the auxiliary variable

The analytic variable stays in a Tate disk. We keep the auxiliary variable formal and
bound its coefficients. This lets the two Euler derivatives be handled separately.
-/

noncomputable section
namespace Dwork.Birch.Pair
open Filter Topology PowerSeries
open scoped Kronecker Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {r ρ : PosReal}

/-- Substitute `z j` in a one-variable Tate function, where `z` belongs to the disk in s. -/
def scaled (z : TateDisk p r) : TateDisk p ρ →+* PowerSeries (TateDisk p r) :=
  (PowerSeries.rescale z).comp
    ((PowerSeries.map (algebraMap ℂ_[p] (TateDisk p r))).comp
      TateDisk.toPowerSeries.toRingHom)

theorem coeff_scaled (z : TateDisk p r) (f : TateDisk p ρ) (n : ℕ) :
    coeff n (scaled z f) = f.coeff n • (z ^ n) := by
  simp only [scaled, RingHom.comp_apply, coeff_rescale, coeff_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, TateDisk.coeff_toPowerSeries, Algebra.smul_def, mul_comm]

theorem scaled_T (z : TateDisk p r) :
    scaled z (TateDisk.T : TateDisk p ρ) = C z * X := by
  ext n
  by_cases h : n = 1 <;> simp [coeff_scaled, coeff_C_mul, coeff_X, h]

theorem scaled_smul (z : TateDisk p r) (c : ℂ_[p]) (f : TateDisk p ρ) :
    scaled z (c • f) = C (algebraMap ℂ_[p] (TateDisk p r) c) * scaled z f := by
  ext n
  rw [coeff_scaled, coeff_C_mul, coeff_scaled, TateDisk.coeff_smul, mul_smul,
    ← Algebra.smul_def]

/-- Euler operator in j. -/
def dj (f : PowerSeries (TateDisk p r)) : PowerSeries (TateDisk p r) :=
  mk fun n => (n : ℂ_[p]) • coeff n f

/-- Euler operator in s. -/
def ds (f : PowerSeries (TateDisk p r)) : PowerSeries (TateDisk p r) :=
  mk fun n => TateDisk.D (coeff n f)

theorem coeff_dj (f : PowerSeries (TateDisk p r)) (n : ℕ) :
    coeff n (dj f) = (n : ℂ_[p]) • coeff n f := coeff_mk _ _

theorem coeff_ds (f : PowerSeries (TateDisk p r)) (n : ℕ) :
    coeff n (ds f) = TateDisk.D (coeff n f) := coeff_mk _ _

theorem dj_mul (f g : PowerSeries (TateDisk p r)) :
    dj (f*g) = dj f * g + f * dj g := by
  ext n
  simp only [coeff_dj, map_add, coeff_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij, Nat.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]

theorem ds_mul (f g : PowerSeries (TateDisk p r)) :
    ds (f*g) = ds f * g + f * ds g := by
  ext n
  simp only [coeff_ds, map_add, coeff_mul, map_sum, TateDisk.D_mul, Finset.sum_add_distrib]

theorem dj_scaled (z : TateDisk p r) (f : TateDisk p ρ) :
    dj (scaled z f) = scaled z (TateDisk.D f) := by
  ext n
  rw [coeff_dj, coeff_scaled, coeff_scaled, TateDisk.coeff_D, mul_smul]

theorem ds_scaled {z : TateDisk p r} {m : ℂ_[p]} (hz : TateDisk.D z = m • z)
    (f : TateDisk p ρ) :
    ds (scaled z f) = C (algebraMap ℂ_[p] (TateDisk p r) m) * scaled z (TateDisk.D f) := by
  ext n
  rw [coeff_ds, coeff_C_mul, coeff_scaled, coeff_scaled, TateDisk.coeff_D,
    ← Algebra.smul_def, map_smul]
  cases n with
  | zero => simp
  | succ n =>
    rw [TateDisk.D_pow, hz, mul_smul_comm, ← pow_succ]
    simp only [smul_smul, mul_assoc, mul_comm]

/-- A weighted coefficient condition that survives multiplication. -/
def Decays (ρ : PosReal) (f : PowerSeries (TateDisk p r)) : Prop :=
  Tendsto (fun n => ‖coeff n f‖ * ρ.1 ^ n) atTop (𝓝 0)

theorem scaled_decays (z : TateDisk p r) (f : TateDisk p ρ) (R : PosReal)
    (h : ‖z‖ * R.1 ≤ ρ.1) : Decays R (scaled z f) := by
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg R.2.le n))
    (fun n => ?_) (TateDisk.tendsto_coeff_zero f)
  rw [coeff_scaled, norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (norm_pow_le z n) (pow_nonneg R.2.le n)).trans
    ((mul_pow _ _ _).symm.le.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) R.2.le) h n))

theorem Decays.mul {f g : PowerSeries (TateDisk p r)}
    (hf : Decays ρ f) (hg : Decays ρ g) : Decays ρ (f*g) := by
  unfold Decays at *
  obtain ⟨A,hA⟩ := hf.bddAbove_range
  obtain ⟨B,hB⟩ := hg.bddAbove_range
  let L := max 1 (max A B)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hfa : ∀ i, ‖coeff i f‖ * ρ.1 ^ i ≤ L :=
    fun i => (hA (Set.mem_range_self i)).trans
      ((le_max_left _ _).trans (le_max_right 1 _))
  have hgb : ∀ i, ‖coeff i g‖ * ρ.1 ^ i ≤ L :=
    fun i => (hB (Set.mem_range_self i)).trans
      ((le_max_right _ _).trans (le_max_right 1 _))
  refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall fun n =>
    ha.trans_le (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.2.le n)), fun b hb => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hf.eventually (gt_mem_nhds (div_pos (half_pos hb) hL))).and
      (hg.eventually (gt_mem_nhds (div_pos (half_pos hb) hL))))
  filter_upwards [eventually_ge_atTop (N+N)] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self hb)
  rw [coeff_mul]
  refine (le_div_iff₀ (pow_pos ρ.2 n)).mp
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (half_pos hb).le (pow_pos ρ.2 n).le) fun ij hij => ?_)
  apply (le_div_iff₀ (pow_pos ρ.2 n)).mpr
  have h := Finset.mem_antidiagonal.mp hij
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (pow_pos ρ.2 n).le).trans ?_
  rw [← h, pow_add, mul_mul_mul_comm]
  rcases (show N ≤ ij.1 ∨ N ≤ ij.2 by omega) with h1|h2
  · exact (mul_le_mul_of_nonneg_left (hgb _) (mul_nonneg (norm_nonneg _)
      (pow_pos ρ.2 _).le)).trans ((lt_div_iff₀ hL).mp (hN _ h1).1).le
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hfa _) (mul_nonneg (norm_nonneg _)
      (pow_pos ρ.2 _).le)).trans ((lt_div_iff₀ hL).mp (hN _ h2).2).le

def specialization (s : ℂ_[p]) (hs : ‖s‖ ≤ r.1)
    (f : PowerSeries (TateDisk p r)) (hf : Decays ρ f) : TateDisk p ρ :=
  TateDisk.ofFun (fun n => TateDisk.eval s hs (coeff n f)) <|
    squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_pos ρ.2 n).le)
      (fun n => mul_le_mul_of_nonneg_right (TateDisk.norm_eval_le s hs _) (pow_pos ρ.2 n).le) hf

theorem specialization_mul (s : ℂ_[p]) (hs : ‖s‖ ≤ r.1)
    {f g : PowerSeries (TateDisk p r)} (hf : Decays ρ f) (hg : Decays ρ g) :
    specialization s hs (f*g) (hf.mul hg) = specialization s hs f hf * specialization s hs g hg := by
  apply TateDisk.ext
  intro n
  simp only [specialization, TateDisk.coeff_mul, TateDisk.coeff_ofFun, coeff_mul,
    map_sum, map_mul]

theorem eval_scaled (s : ℂ_[p]) (hs : ‖s‖ ≤ r.1) {R : PosReal}
    (t : ℂ_[p]) (ht : ‖t‖ ≤ R.1) (f : TateDisk p ρ) (z : TateDisk p r)
    (hf : Decays R (scaled z f)) (hz : ‖TateDisk.eval s hs z * t‖ ≤ ρ.1) :
    TateDisk.eval t ht (specialization s hs (scaled z f) hf) =
      TateDisk.eval _ hz f := by
  change (∑' n, TateDisk.eval s hs (coeff n (scaled z f)) * t ^ n) =
      ∑' n, f.coeff n * (TateDisk.eval s hs z * t) ^ n
  apply tsum_congr
  intro n
  rw [coeff_scaled, map_smul, map_pow, smul_eq_mul, mul_pow, mul_assoc]

section Tensor

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Two connections, one pulled back by Frobenius. -/
def Equation (δ : R → R) (c : R) (U H G : Matrix ι ι R) : Prop :=
  U.map δ + c • (H * U) = U * G

theorem Equation.tensor {δ : R → R} {c : R}
    (hd : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    {U H G : Matrix ι ι R} {V K J : Matrix κ κ R}
    (hU : Equation δ c U H G) (hV : Equation δ c V K J) :
    Equation δ c (U ⊗ₖ V) (H ⊗ₖ 1 + 1 ⊗ₖ K) (G ⊗ₖ 1 + 1 ⊗ₖ J) := by
  have hid : (U ⊗ₖ V).map δ = U.map δ ⊗ₖ V + U ⊗ₖ V.map δ := by
    ext i j
    exact hd _ _
  unfold Equation at *
  rw [hid, add_mul, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, smul_add, add_add_add_comm,
    ← Matrix.smul_kronecker, ← Matrix.kronecker_smul c U, ← Matrix.add_kronecker,
    ← Matrix.kronecker_add, hU, hV]

theorem Equation.twist {δ : R → R} {c u h g : R}
    (hd : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    {U H G : Matrix ι ι R}
    (hu : δ u + c * (h * u) = u * g) (hU : Equation δ c U H G) :
    Equation δ c (u • U) (h • (1 : Matrix ι ι R) + H) (g • (1 : Matrix ι ι R) + G) := by
  have hid : (u • U).map δ = δ u • U + u • U.map δ := by
    ext i j
    exact hd _ _
  unfold Equation at *
  rw [hid, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, Matrix.mul_one,
    smul_mul_assoc, smul_add, add_add_add_comm, smul_smul, smul_smul,
    ← add_smul, mul_assoc c h u, hu, smul_comm c u, ← smul_add, hU, smul_smul]

theorem Equation.scale {δ δ' : R → R} {c a : R} {U H G : Matrix ι ι R}
    (hU : Equation δ c U H G) (h : ∀ i j, δ' (U i j) = a * δ (U i j)) :
    Equation δ' c U (a • H) (a • G) := by
  have hid : U.map δ' = a • U.map δ := by ext i j; exact h i j
  unfold Equation at *
  rw [hid, smul_mul_assoc, mul_smul_comm, smul_comm c a, ← smul_add, hU]

end Tensor

end Dwork.Birch.Pair
