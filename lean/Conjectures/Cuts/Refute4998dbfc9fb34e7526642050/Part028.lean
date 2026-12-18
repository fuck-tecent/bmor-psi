import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part027

open Matrix
open MeasureTheory
open MvPolynomial

namespace Port322
section Source224
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open scoped RealInnerProductSpace
namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section Blichfeldt
open MeasureTheory ZSpan
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_short (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    {r : ℝ} (hr : 0 < r) (hd : |e.toBasis.det b| < r ^ finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hm : MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p : Submodule ℤ E) : VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p : Submodule ℤ E) : MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt : μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis) := by
    rw [measure_fundamentalDomain b μ e.toBasis, μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨t, ht, rfl⟩, he⟩ := Set.not_disjoint_iff.mp h
  refine ⟨_, (x-y).property, fun h => sub_ne_zero.mpr hxy (Subtype.ext h), ?_⟩
  change y.val + r • t = x.val + r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub, smul_sub]; linear_combination (norm := abel) -he,
      norm_smul, Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity), ← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b := ∑ _i : ι, (1 : ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs := hs i
  have ht := ht i
  simp only [e.coe_toBasis_repr_apply, e.repr_apply_apply, Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs, abs_le, inner_sub_right]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem dual_basis (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ∃ c : Basis ι ℝ E, (∀ i x, ⟪c i, x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1 := by
  let D : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c := b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i : ι) (x : E) : ⟪c i, x⟫ = b.repr x i := by
    change D (c i) x = _
    rw [Basis.map_apply, LinearEquiv.trans_apply, D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c, h, ?_⟩
  have hd : (e.toBasis.toMatrix c).transpose * e.toBasis.toMatrix b = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner, h]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← abs_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_mul, hd, Matrix.det_one, abs_one]
end Blichfeldt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Dual (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem short_dual [Nontrivial E] (Γ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Γ : Set E) = ⊤)
    {h : ℝ} (hh : 0 < h) (hΓ : ∀ x ∈ Γ, x ≠ 0 → 2 * finrank ℝ E < ‖x‖ * h) :
    ∃ y, Dual Γ y ∧ y ≠ 0 ∧ ‖y‖ ≤ h := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2 * finrank ℝ E / h, by positivity, fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have : IsZLattice ℝ Γ := ⟨hspan⟩
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a := b.ofZLatticeBasis ℝ Γ
  let e := stdOrthonormalBasis ℝ E
  let s := √(finrank ℝ E)
  have hs : 0 < s := by positivity
  have hs' : s ^ 2 = (finrank ℝ E : ℝ) := sq_sqrt hn.le
  have hd : (2*s/h) ^ finrank ℝ E ≤ |e.toBasis.det a| := by
    by_contra! hh'
    obtain ⟨x, hx, hx0, hxn⟩ := exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm, div_mul_cancel₀ _ hh.ne', mul_assoc, ← sq, hs']
  obtain ⟨c, hc, hcd⟩ := dual_basis e a
  have hd' : |e.toBasis.det c| < (h/s) ^ finrank ℝ E := by
    by_contra! hh'
    have := mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd, ← mul_pow, show h / s * (2*s/h) = 2 by field_simp] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y, hy, hy0, hyn⟩ := exists_short _ _ (by positivity) hd'
  refine ⟨y, ?_, hy0, hyn.trans (div_mul_cancel₀ _ hs.ne').le⟩
  obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z : Γ, ∃ n : ℤ, ⟪∑ i, m i • c i, (z : E)⟫ = n from
    fun z hz => this ⟨z, hz⟩
  intro z
  use ∑ i, m i * b.repr z i
  rw [sum_inner, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hc,
    b.ofZLatticeBasis_repr_apply ℝ, Int.cast_mul]
omit [FiniteDimensional ℝ E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem primitive (Γ : Submodule ℤ E) (hs : Submodule.span ℝ (Γ : Set E) = ⊤)
    {y : E} (hd : Dual Γ y) (hy : y ≠ 0) :
    ∃ w, Dual Γ w ∧ ‖w‖ ≤ ‖y‖ ∧ ∃ z ∈ Γ, ⟪w, z⟫ = 1 := by
  let f := innerₛₗ ℝ y
  let H := ((f.toAddMonoidHom).comp Γ.toAddSubgroup.subtype).range.comap (Int.castAddHom ℝ)
  obtain ⟨d, hd'⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨z, hz⟩ := d.property
  change ⟪y, (z : E)⟫ = d.val at hz
  have ha (x : E) (hx : x ∈ Γ) : ∃ m : ℤ, ⟪y, x⟫ = m * (d.val : ℝ) := by
    obtain ⟨n, hn⟩ := hd x hx
    obtain ⟨m, hm⟩ := hd' ⟨n, ⟨⟨x, hx⟩, hn⟩⟩
    refine ⟨m, hn.trans ?_⟩
    have hm' : n = m * d.val := congrArg Subtype.val hm.symm
    exact_mod_cast hm'
  have hd0 : d.val ≠ 0 := by
    intro h
    have : Submodule.span ℝ (Γ : Set E) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun x hx => by
        obtain ⟨m, hm⟩ := ha x hx
        exact show ⟪y, x⟫ = 0 by simp [hm, h]
    exact hy (inner_self_eq_zero.mp (@this y (by simp [hs])))
  have hd1 : 1 ≤ |(d.val : ℝ)| := by exact_mod_cast (show 1 ≤ |d.val| by have := abs_pos.mpr hd0; omega)
  have hd2 : (d.val : ℝ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨(d.val : ℝ)⁻¹ • y, ?_, ?_, z, z.property, by
    rw [real_inner_smul_left, hz, inv_mul_cancel₀ hd2]⟩
  · intro x hx
    obtain ⟨m, hm⟩ := ha x hx
    exact ⟨m, by rw [real_inner_smul_left, hm]; field_simp⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd1)
open Submodule
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Near (r : ℝ) := ∃ n : ℤ, |r-n| ≤ 1/8
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Hyp (n : ℕ) (h : ℝ) (Γ : Submodule ℤ E) (x : E) :=
  ∀ y, Dual Γ y → ‖y‖^2 ≤ n * h^2 → Near ⟪y, x⟫
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Claim (h : ℝ) (n : ℕ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], finrank ℝ F = n →
  ∀ (Λ : Submodule ℤ F) (u : F), Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2 * h^2 ≤ (n:ℝ)^3
variable {n : ℕ} {h : ℝ} {Γ : Submodule ℤ E} {x : E}
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem short_sq (hh : 0 < h) {w : E} (hw : ‖w‖ ≤ h) :
    ‖w‖^2 ≤ (↑(n+1 : ℕ):ℝ) * h^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (le_mul_of_one_le_left (by positivity) (by simp))
omit [FiniteDimensional ℝ E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem combine (hh : 0 < h) {w : E} (hw : w ≠ 0)
    (ho : ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2 * h^2 ≤ (n:ℝ)^3)
    (hi : |⟪w, x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have hl : ‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n + 1 := by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, norm_smul,
      Real.norm_eq_abs, abs_div, id_eq, abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w), add_mul, ← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem near_small {r : ℝ} (hn : Near r) (hb : |r| ≤ 1/2) : |r| ≤ 1/8 := by
  obtain ⟨m, hm⟩ := hn
  have h : |m| < 1 := by
    have : |(m:ℝ)| < 1 := by rw [abs_le] at hb hm; rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have hm0 : m = 0 := by rw [abs_lt] at h; omega
  simpa [hm0] using hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem project (hh : 0 < h) (ih : Claim h n) (hn : finrank ℝ E = n+1)
    (hx : Hyp (n+1) h Γ x) {w : E} (hw : w ≠ 0)
    (he : (w ∈ Γ ∧ ‖w‖ * h ≤ 2 * (n+1)) ∨ (∀ z ∈ Γ, ⟪w, z⟫ = 0)) :
    ∃ z ∈ Γ, ‖x-z‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
  let W := (ℝ ∙ w)ᗮ
  let P := W.orthogonalProjectionOnto
  let Λ := Γ.map (P.toLinearMap.restrictScalars ℤ)
  have h₁ : Hyp n h Λ (P x) := by
    intro u hu hn
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply hx u.val _ (hn.trans (by gcongr; omega))
    intro z hz
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hu _ ⟨_, hz, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hb⟩ := ih (F := W) (finrank_orthogonal_span_singleton hw) _ _ h₁
  change ‖P x - P z‖^2 * _ ≤ _ at hb
  rcases he with ⟨hwΓ, hwh⟩ | he
  · let r := ⟪w, x-z⟫ / ‖w‖^2
    refine ⟨_, Γ.add_mem hz (Γ.smul_mem (round r) hwΓ), combine hh hw ?_ ?_⟩
    · rwa [map_sub, map_add, map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    · have hr : r * ‖w‖^2 = ⟪w, x-z⟫ := div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub, inner_sub_right, ← hr, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r : ℝ)| * (‖w‖ * h) * ‖w‖ := by ring
        _ ≤ 1/2 * (2 * (n+1)) * ‖w‖ := by gcongr; exact abs_sub_round r
        _ = _ := by ring
  · refine ⟨_, hz, combine hh hw (by rwa [map_sub]) ?_⟩
    rw [inner_sub_right, he _ hz, sub_zero]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by simp))
    by_contra! hbig
    have hne : ⟪w, x⟫ ≠ 0 := by intro h; rw [h, abs_zero, zero_mul] at hbig; exact hpos.asymm hbig
    let t := 1/2 / ⟪w, x⟫
    have hd : Dual Γ (t • w) := fun u hu =>
      ⟨0, by rw [real_inner_smul_left, he _ hu, mul_zero, Int.cast_zero]⟩
    have hs : ‖t • w‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      field_simp
      linarith
    have hnear := hx _ hd (short_sq hh hs)
    rw [real_inner_smul_left, div_mul_cancel₀ _ hne] at hnear
    have := near_small hnear (by norm_num)
    norm_num at this
omit [FiniteDimensional ℝ E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem residue (hh : 0 < h) (hx : Hyp (n+1) h Γ x)
    {w : E} (hw : Dual Γ w) (hd : |⟪w, x⟫| ≤ 1/8) :
    |⟪w, x⟫| * h ≤ ‖w‖ := by
  by_contra! hbig
  have hd0 : 0 < |⟪w, x⟫| := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hbig) hh.le
  let m := ⌈1/4 / |⟪w, x⟫|⌉
  have hm : 1/4 ≤ m * |⟪w, x⟫| := (div_le_iff₀ hd0).mp (Int.le_ceil _)
  have hm' : m * |⟪w, x⟫| ≤ 1/2 := by
    have : ((m:ℝ)-1) * |⟪w, x⟫| < 1/4 :=
      (lt_div_iff₀ hd0).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
    linarith
  have hm0 : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < m * |⟪w, x⟫|) hd0.le
  have hd : Dual Γ ((m:ℝ) • w) := by
    intro z hz
    obtain ⟨k, hk⟩ := hw z hz
    use m*k
    rw [real_inner_smul_left, hk, Int.cast_mul]
  have hs : ‖(m:ℝ) • w‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hm0.le]
    linarith [mul_le_mul_of_nonneg_left hbig.le hm0.le,
      mul_le_mul_of_nonneg_right hm' hh.le]
  have hb := near_small (hx _ hd (short_sq hh hs))
  rw [real_inner_smul_left, abs_mul, abs_of_pos hm0] at hb
  linarith [hb hm']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem interpolate {t a d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : |d| ≤ 1/8) (h₁ : Near (a + t*d)) (h₂ : Near (a + (t-1)*d)) : Near a := by
  obtain ⟨m, hm⟩ := h₁
  have hk : |a+(t-1)*d-m| ≤ 1/8 := near_small (by
      obtain ⟨k, hk⟩ := h₂
      exact ⟨k-m, by rwa [Int.cast_sub, sub_sub_sub_cancel_right]⟩)
    (by rw [abs_le] at *; constructor <;> linarith)
  use m
  rcases le_total d 0 with h|h <;> rw [abs_le] at * <;>
    constructor <;> nlinarith
omit [FiniteDimensional ℝ E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem restrict (hx : Hyp (n+1) h Γ x)
    {w z : E} (hw : Dual Γ w) (hs : ‖w‖ ≤ h) (hd : |⟪w, x⟫| ≤ 1/8)
    (hz : z ∈ Γ) (ho : ⟪w, z⟫ = 1) :
    let W := (ℝ ∙ w)ᗮ
    Hyp n h (Γ.comap (W.subtype.restrictScalars ℤ)) (W.orthogonalProjectionOnto x) := by
  intro W u hu hn
  have step (s : ℝ) (k : ℤ) (hk : ⟪(u:E), z⟫ + s = k) (hs' : |s| ≤ 1) :
      Near (⟪(u:E), x⟫ + s*⟪w, x⟫) := by
    rw [← real_inner_smul_left, ← inner_add_left]
    apply hx
    · intro v hv
      obtain ⟨m, hm⟩ := hw v hv
      have hv' : v - m • z ∈ W := mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm, ho]
        ring)
      obtain ⟨l, hl⟩ := hu ⟨_, hv'⟩ (Γ.sub_mem hv (Γ.smul_mem m hz))
      change ⟪(u:E), v - m • z⟫ = _ at hl
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right] at hl
      use l + k*m
      rw [inner_add_left, real_inner_smul_left, hm, Int.cast_add, Int.cast_mul, ← hl, ← hk]
      ring
    · have hsw : ‖s • w‖ ≤ h := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hs
      have : ⟪w, (u:E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w, this,
        mul_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hsw 2)
  let k := ⌈⟪(u:E), z⟫⌉
  let t := k - ⟪(u:E), z⟫
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.le_ceil _)
  have ht' : t ≤ 1 := sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact interpolate ht ht' hd
    (step _ k (by dsimp [t]; ring) (by rwa [abs_of_nonneg ht]))
    (step _ (k-1) (by dsimp [t]; push_cast; ring) (by rw [abs_le]; constructor <;> linarith))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem main (hh : 0 < h) (N : ℕ) : Claim h N := by
  induction N with
  | zero =>
      intro E _ _ _ hn Γ x hx
      have : Subsingleton E := Module.finrank_zero_iff.mp hn
      exact ⟨0, Γ.zero_mem, by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
      intro E _ _ _ hn Γ x hx
      have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
      have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hn]; omega)
      by_cases hopen : Submodule.span ℝ (Γ : Set E) ≠ ⊤
      · have horth := mt orthogonal_eq_bot_iff.mp hopen
        obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot horth
        exact project hh ih hn hx hw0 (.inr fun z hz => by
          rw [real_inner_comm]; exact hw z (subset_span hz))
      rw [not_ne_iff] at hopen
      by_cases hΓ : ∀ u ∈ Γ, u ≠ 0 → 2 * finrank ℝ E < ‖u‖ * h
      swap
      · push Not at hΓ
        obtain ⟨u, hu, hu0, hs⟩ := hΓ
        exact project hh ih hn hx hu0 (.inl ⟨hu, by simpa [hn] using hs⟩)
      obtain ⟨y, hd, hy, hys⟩ := short_dual Γ hopen hh hΓ
      obtain ⟨w, hw, hws, z, hz, ho⟩ := primitive Γ hopen hd hy
      have hw0 : w ≠ 0 := by rintro rfl; simp at ho
      have hs := hws.trans hys
      obtain ⟨m, hm⟩ := hx w hw (short_sq hh hs)
      let x' := x - m • z
      have hd : |⟪w, x'⟫| ≤ 1/8 := by
        dsimp [x']
        rwa [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ho, mul_one]
      have hx' : Hyp (n+1) h Γ x' := by
        intro u hu hs
        obtain ⟨k, hk⟩ := hx _ hu hs
        obtain ⟨l, hl⟩ := hu _ (Γ.smul_mem m hz)
        exact ⟨k-l, by dsimp [x']; rwa [inner_sub_right, hl, Int.cast_sub,
          sub_sub_sub_cancel_right]⟩
      obtain ⟨u, hu, hb⟩ := ih (F := (ℝ ∙ w)ᗮ) (finrank_orthogonal_span_singleton hw0) _ _
        (restrict hx' hw hs hd hz ho)
      refine ⟨m • z + (u:E), Γ.add_mem (Γ.smul_mem m hz) hu, ?_⟩
      rw [← sub_sub]
      apply combine hh hw0
      · rwa [map_sub, orthogonalProjectionOnto_mem_subspace_eq_self]
      · rw [inner_sub_right, mem_orthogonal_singleton_iff_inner_right.mp u.property, sub_zero]
        exact (residue hh hx' hw hd).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem euclidean (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y, ‖y‖ ≤ H → Dual Γ y → Near ⟪y, x⟫) :
    ∃ z ∈ Γ, ‖z-x‖ ≤ (finrank ℝ E : ℝ)^2 / H := by
  cases subsingleton_or_nontrivial E
  · exact ⟨0, Γ.zero_mem, by rw [Subsingleton.elim x 0, sub_zero, norm_zero]; positivity⟩
  let n : ℝ := finrank ℝ E
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let h := H / √n
  have he : n * h^2 = H^2 := by
    rw [div_pow, sq_sqrt hn.le]
    field_simp
  have hx' : Hyp (finrank ℝ E) h Γ x := fun y hd hs =>
    hx y ((sq_le_sq₀ (norm_nonneg _) hH.le).mp (hs.trans_eq he)) hd
  obtain ⟨z, hz, hs⟩ := main (by positivity : 0 < h) _ rfl Γ x hx'
  refine ⟨z, hz, ?_⟩
  change ‖z-x‖ ≤ n^2 / H
  rw [norm_sub_rev, le_div_iff₀ hH, ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, ← he]
  change _ ≤ n^3 at hs
  linear_combination n * hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ellipsoid {F : Type} [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hs : Function.Surjective T)
    (Γ : Submodule ℤ F) (x : F) (H : ℝ) (hH : 0 < H)
    (hx : ∀ f : Module.Dual ℝ F, (∀ u, f (T u) ≤ H * ‖u‖) →
      (∀ z ∈ Γ, ∃ n : ℤ, f z = n) → Near (f x)) :
    ∃ u, x - T u ∈ Γ ∧ ‖u‖ ≤ (finrank ℝ F : ℝ)^2 / H := by
  let W := T.kerᗮ
  let P := W.orthogonalProjectionOnto
  let S := T.domRestrict W
  have hp (u : E) : S (P u) = T u := by
    have h : u - W.starProjection u ∈ Wᗮ := sub_starProjection_mem_orthogonal u
    rw [orthogonal_orthogonal] at h
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact h) : T u = T (P u)).symm
  have hb : Function.Bijective S := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_, ?_⟩
    · exact inner_self_eq_zero.mp (w.property w hw)
    · intro z
      obtain ⟨u, rfl⟩ := hs z
      exact ⟨_, hp u⟩
  let e := (LinearEquiv.ofBijective _ hb).symm
  let Λ := Γ.comap (S.restrictScalars ℤ)
  have he (z : F) : S (e z) = z := e.symm_apply_apply z
  obtain ⟨w, hw, hd⟩ := euclidean Λ (e x) H hH (fun y hy hd => by
    apply hx ((innerₛₗ ℝ y).comp e.toLinearMap)
    · intro u
      change ⟪y, e (T u)⟫ ≤ _
      rw [show e (T u) = P u from hb.1 ((he _).trans (hp u).symm),
        inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    · intro z hz
      exact hd _ (show S (e z) ∈ Γ by rwa [he]))
  refine ⟨((e x - w : W) : E), ?_, ?_⟩
  · change x - S (e x - w) ∈ Γ
    rw [map_sub, he, sub_sub_cancel]
    exact hw
  · change ‖e x - w‖ ≤ _
    rwa [e.finrank_eq, norm_sub_rev]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem dual_dot {K : Type} [Field K] (f : Module.Dual K (ι → K)) (z : ι → K) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ z = f z := by
  have h : ∑ i, z i • Pi.single i (1:K) = z := by ext; simp [Pi.single_apply]
  simpa only [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm] using congrArg f h
open WithLp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sup_norm (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
      (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → Near (y ⬝ᵥ x)) :
    ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H := by
  let Λ := Γ.comap ((WithLp.linearEquiv 2 ℝ _).toLinearMap.restrictScalars ℤ)
  have he (y : EuclideanSpace ℝ ι) (z : ι → ℝ) : ⟪y, toLp 2 z⟫ = y.ofLp ⬝ᵥ z := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  obtain ⟨w, hw, hd⟩ := euclidean Λ (toLp 2 x) H hH (fun y hy hd => by
    rw [he]
    apply hx _ (fun i => (PiLp.norm_apply_le _ _).trans hy)
    intro z hz
    rw [← he]
    exact hd _ hz)
  refine ⟨w.ofLp, hw, ?_⟩
  rw [← finrank_euclideanSpace (𝕜 := ℝ)]
  refine le_trans ?_ hd
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (w - toLp 2 x))
open Matrix
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem complex_ellipsoid {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] (ι → ℂ)) (hs : Function.Surjective T)
    (x : ι → ℂ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ u, ‖p ⬝ᵥ T u‖ ≤ H * ‖u‖) → p ⬝ᵥ x = 0) :
    ∃ u, (∀ i, x i - T u i ∈ gaussian) ∧ ‖u‖ ≤ (2 * Fintype.card ι : ℝ)^2 / H := by
  let Γ := Submodule.pi Set.univ (fun _ : ι => gaussian.toAddSubgroup.toIntSubmodule)
  have hn : (finrank ℝ (ι → ℂ) : ℝ) = 2 * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, mul_comm,
      Module.finrank_eq_card_basis Complex.basisOneI]
  rw [← hn]
  let := InnerProductSpace.rclikeToReal ℂ F
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  apply Exists.imp (fun u h => ⟨fun i => h.1 i trivial, h.2⟩)
    (ellipsoid (T.restrictScalars ℝ) hs Γ x H hH ?_)
  intro f hb hd
  let p := fun i => f.extendRCLike (Pi.single i 1) (𝕜 := ℂ)
  have hp := dual_dot (f.extendRCLike (𝕜 := ℂ))
  rw [← f.re_extendRCLike_apply (𝕜 := ℂ), ← hp, hx p, map_zero]
  · exact ⟨0, by norm_num⟩
  · intro i
    have he : Pi.single i 1 ∈ Γ := by
      intro j _
      change (Pi.single i (1:ℂ) : ι → ℂ) j ∈ gaussian
      rw [Pi.single_apply]
      split
      · exact gaussian.one_mem
      · exact gaussian.zero_mem
    obtain ⟨m, hm⟩ := hd _ he
    obtain ⟨n, hn⟩ := hd (Complex.I • Pi.single i 1) (fun j hj =>
      gaussian.mul_mem I_mem_gaussian (he j hj))
    dsimp [p]
    rw [f.extendRCLike_apply]
    change (↑(f _) : ℂ) - Complex.I * ↑(f (Complex.I • Pi.single i 1)) ∈ _
    rw [hm, hn, Complex.ofReal_intCast, Complex.ofReal_intCast]
    exact gaussian.sub_mem (intCast_mem gaussian _)
      (gaussian.mul_mem I_mem_gaussian (intCast_mem gaussian _))
  · intro u
    rw [hp]
    have ha : ‖f.extendRCLike (T u) (𝕜 := ℂ)‖ ^2 ≤
        H * (‖f.extendRCLike (T u) (𝕜 := ℂ)‖ * ‖u‖) := by
      rw [f.norm_extendRCLike_apply_sq, ← map_smul]
      apply (hb _).trans
      rw [norm_smul, Complex.norm_conj]
    nlinarith [show 0 ≤ H * ‖u‖ by positivity]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem torus (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      p ⬝ᵥ y = 0) :
    ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
      ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε := by
  let F := EuclideanSpace ℂ (ι ⊕ κ)
  let L : F →ₗ[ℂ] (ι → ℂ) := ⟨⟨fun u i => u (.inl i), by intros; rfl⟩, by intros; rfl⟩
  let R : F →ₗ[ℂ] (κ → ℂ) := ⟨⟨fun u i => u (.inr i), by intros; rfl⟩, by intros; rfl⟩
  let T := (ε : ℂ) • L + X.mulVecLin.comp ((B : ℂ) • R)
  have ht (u : F) : T u = (ε : ℂ) • L u + X *ᵥ ((B : ℂ) • R u) := rfl
  have hs : Function.Surjective T := by
    intro v
    refine ⟨toLp 2 (Sum.elim ((ε : ℂ)⁻¹ • v) 0), ?_⟩
    change (ε : ℂ) • (ε : ℂ)⁻¹ • v + X *ᵥ ((B : ℂ) • 0) = v
    rw [smul_inv_smul₀ (by exact_mod_cast hε.ne'), smul_zero, mulVec_zero, add_zero]
  let H := 100 * ((Fintype.card ι : ℝ)+1)^3
  have hH : 0 < H := by positivity
  obtain ⟨u, hu, hd⟩ := complex_ellipsoid T hs y H hH (by
    intro p hp hb
    apply hy p hp
    · intro i
      let v : F := PiLp.single 2 (.inl i) 1
      have hl : L v = Pi.single i 1 := by
        funext j
        change v (.inl j) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      have hr : R v = 0 := by
        funext j
        change v (.inr j) = 0
        simp [v]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, mulVec_zero, add_zero, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le] using hb
    · intro j
      let v : F := PiLp.single 2 (.inr j) 1
      have hl : L v = 0 := by
        funext i
        change v (.inl i) = 0
        simp [v]
      have hr : R v = Pi.single j 1 := by
        funext i
        change v (.inr i) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, zero_add, dotProduct_mulVec, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le] using hb)
  have hd' : ‖u‖ ≤ 1 := by
    refine hd.trans ((div_le_one hH).mpr ?_)
    dsimp [H]
    nlinarith [show (0:ℝ) ≤ (Fintype.card ι : ℝ)^3 by positivity]
  refine ⟨(B : ℂ) • R u, fun j => ?_, fun i => ⟨_, hu i, ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact mul_le_of_le_one_right hB.le ((PiLp.norm_apply_le u (.inr j)).trans hd')
  · rw [ht, Pi.add_apply, sub_sub_sub_cancel_left, add_sub_cancel_right, Pi.smul_apply,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u (.inl i)).trans hd')
end TransferProof
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem TransferLaws.assemblyStep : TransferLaws where
  euclidean := TransferProof.euclidean
  real := TransferProof.sup_norm
  torus := TransferProof.torus
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source224
section Source237
namespace OAI.NumberTheory.Transcendence
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem qbar.isAlgClosure : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem qbar.isAlgClosed : IsAlgClosed qbar := by
  let _qc := qbar.isAlgClosure
  exact IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end Source237
section Source238
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type} [Fintype I]
section Arithmetic
open NumberField
variable {K : Type} [Field K] [NumberField K]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma coeff_mem (S : Submodule ℂ (I → ℂ)) (x : I → 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) ∈ S := by
  classical
  let a := (integralBasis K).traceDual j
  have eq : (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ a • (fun i => σ (x i)) := by
    funext i
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply,
      Algebra.traceForm_apply, mul_comm] at h
    have h' := congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma annihilate_integral (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → K) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (small : ∀ σ : K →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    ∑ i, (f i : K) * x i = 0 := by
  let y (i) : 𝓞 K := ⟨x i, int i⟩
  have : ∃ b : 𝓞 K, ∑ i, f i • y i = m • b := by
    let e := (RingOfIntegers.basis K).equivFun
    have hd (j) : m ∣ e (∑ i, f i • y i) j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e, Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact funext hc
  obtain ⟨b, hb⟩ := this
  have eq : ∑ i, (f i : K) * x i = (m : K) * b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
    exact h
  suffices b = 0 by rw [eq, this]; simp
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree : (∑ i, (f i : ℂ) * σ (x i)) = ∑ i, (g i : ℂ) * σ (x i) := by
    let B := RingOfIntegers.basis K
    have expn (i) : σ (x i) = ∑ j, (B.repr (y i) j : ℂ) * σ (B j) := by
      have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
      exact h
    simp only [expn, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h := congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e : (∑ i, (f i : ℂ) * σ (x i)) = (m : ℂ) * σ b := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg σ eq
  rw [e, norm_mul, Complex.norm_intCast, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma extend_field_embedding {A B : Type} [Field A] [Field B] [Algebra A B]
    [Algebra.IsAlgebraic A B] (σ : A →+* ℂ) :
    ∃ τ : B →+* ℂ, ∀ a : A, τ (algebraMap A B a) = σ a := by
  let _σ := σ.toAlgebra
  let g : B →ₐ[A] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom, fun a => g.commutes a⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma annihilate_atom (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → qbar) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : qbar →+* ℂ, (σ ∘ x) ∈ S)
    (small : ∀ σ : qbar →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  let _qc := qbar.isAlgClosure
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := @NumberField.mk _ _ _ fd
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have ext (σ : E →+* ℂ) : ∃ τ : qbar →+* ℂ, ∀ i, σ (y i) = τ (x i) := by
    have : Algebra.IsAlgebraic E qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    obtain ⟨τ, hτ⟩ := extend_field_embedding (B := qbar) σ
    exact ⟨τ, fun i => (hτ (y i)).symm⟩
  have h : ∑ i, (f i : E) * y i = 0 := by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact small τ
  have h' := congrArg E.val h
  simp only [map_sum, map_mul, map_intCast, map_zero] at h'
  exact h'
end Arithmetic
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma points_retract (T : Submodule ℂ (I → ℂ)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] (I → ℤ), (∀ z, (fun i => (p z i : ℂ)) ∈ T) ∧
      ∀ z, (fun i => (z i : ℂ)) ∈ T → p z = z := by
  let c : (I → ℤ) →ₗ[ℤ] (I → ℂ) :=
    ⟨⟨fun z i => z i, by intros; ext; simp⟩, by intros; ext; simp⟩
  let q := T.mkQ.restrictScalars ℤ ∘ₗ c
  have : Module.IsTorsionFree ℤ ((I → ℂ) ⧸ T) := Module.IsTorsionFree.trans ℂ
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z) : q.rangeRestrict z = 0 ↔ (fun i => (z i : ℂ)) ∈ T := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict, fun z => (ker _).mp ?_, fun z hz => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma extend_integer (T : Submodule ℂ (I → ℂ)) (g : I → ℝ)
    (int : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ∃ a : ℤ, (g ⬝ᵥ fun i => (z i : ℝ)) = a) :
    ∃ f : I → ℤ, ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ) := by
  classical
  obtain ⟨p, hp, hp'⟩ := points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f, fun z hz => ?_⟩
  have e : ∑ i, z i • p (Pi.single i 1) = z := by
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) := {
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩
  , add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ)) ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨y, hy, hdual, hnon⟩ : ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q, ∃ a : ℤ, y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0 := by
    by_contra! bad
    obtain ⟨x, ⟨z, d, hz, hd, heq⟩, hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0, by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z, d, hz, hd, fun i => ?_⟩
    rw [sub_sub, ← heq, abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  let g := (Q : ℝ) • y
  have hsmall (i) : |g i| ≤ Q * H := by
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f, dot⟩ := extend_integer T g fun z hz => by
    simp only [g, smul_dotProduct, ← dotProduct_smul]
    exact hdual _ ⟨0, z, points_zero _, hz, by simp⟩
  refine ⟨f, g, hsmall, ?_, dot, ?_⟩
  · unfold g
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm : (D : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ mesh S T D Q :=
      ⟨z, 0, hz, points_zero _, by simp [div_eq_inv_mul]⟩
    obtain ⟨a, ha⟩ := hdual _ hm
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a, ?_⟩
    apply_fun (fun z : ℤ => (z : ℝ))
    · simp only [dot z (sub hz), g, smul_dotProduct, ha, smul_eq_mul, Int.cast_mul, mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i : I, Q * H * B := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I : ℝ) * H * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < _ := mul_lt_mul_of_pos_left hgap Qpos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨f, g, hsmall, hnon, dot, ann⟩ := mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i : ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z, d, hz, -, he⟩; exact hfar ⟨z, d, hz, he⟩)
  refine ⟨f, ?_, ?_, ann⟩
  · intro i
    have : (f i : ℝ) = g i := by
      simpa [dotProduct, Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end Source238
end Port322
namespace Port322
section Source076
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Retraction {I J K : Type*} [CommSemiring K]
    (wI : I → ℕ) (wJ : J → ℕ) (E : J → MvPolynomial I K) (D : ℕ) (cap : I → ℕ) where
  L : MvPolynomial I K →ₗ[K] MvPolynomial J K
  one : L 1 = 1
  homog {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j : J) {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d)
      (hD : wJ j + d ≤ D) :
    L (E j * g) = X j * L g
  kill (i : I) (g : MvPolynomial I K) : L (X i ^ cap i * g) = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def linForm {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (j : J) : MvPolynomial I K :=
  ∑ i, A i j • X i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev LineRetraction {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (d q : ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def genWeight {I : Type*} {s : ℕ} (p : ℕ) (x : I × Fin s) : ℕ := p ^ x.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def genCap {I : Type*} {s : ℕ} (p q : ℕ) (x : I × Fin s) : ℕ :=
  q * p ^ (s - 1 - x.2.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev TriRetraction {I J : Type*} {p s : ℕ}
    (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q : ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TriRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D : ℕ} [Fact p.Prime]
    {A : I → J → ZMod p} {b : J → I → ZMod p}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0) →
  (∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h, (E (j, h)).coeff (Finsupp.single (i, h) 1) = A i j) →
  LineRetraction A d q →
  D / (p ^ (s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)
end OAI.NumberTheory.ABC.Polar
end
end
end Source076
section Source077
section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J : Type*}
namespace Retraction
variable {K : Type*} [CommSemiring K]
  {wI : I → ℕ} {wJ : J → ℕ} {E : J → MvPolynomial I K}
  {D : ℕ} {cap : I → ℕ} (r : Retraction wI wJ E D cap)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aeval_mul (hE : ∀ j, IsWeightedHomogeneous wI (E j) (wJ j))
    {f : MvPolynomial J K} {g : MvPolynomial I K} {m n : ℕ}
    (hf : IsWeightedHomogeneous wJ f m) (hg : IsWeightedHomogeneous wI g n)
    (hD : m + n ≤ D) :
    r.L (aeval E f * g) = f * r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add, add_mul, add_mul, map_add, hp hD, hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i), map_mul (aeval E), aeval_X, mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega), ih (by omega), mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kill_support {g : MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i, cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), monomial_add_single,
    mul_comm, r.kill]
end Retraction
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma TriRetraction.kill_channel {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) (i : I)
    {g : MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support, s * q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _ : Fin s, q * p ^ (s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i, a) * p ^ a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q * p ^ (s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q * p ^ k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]
end OAI.NumberTheory.ABC.Polar
end
end Source077
section Source078
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial Port322.MvPolynomial
variable {p s : ℕ} {I J : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]
variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_isWeightedHomogeneous (A : I → J → ℤ) (j : J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight, wt] using image_homog p A j
variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def transfer : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma transfer_deg (g : WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_transfer (g : WP J s (ZMod p)) {u : WP I s (ZMod p)} (hu : Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ret_monomial_homog (m : I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt, homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma support_transfer (g : WP J s (ZMod p)) {m}
    (hm : m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support, Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k, hk, n, hn', e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n, hn', by rw [← e', ret_monomial_homog r m' _ hk, e]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma transfer_one : transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)), r.one, Action.pair_one]
    simp
  rw [coeff_one, ite_eq_right (Ne.symm hm)]
  by_contra h
  obtain ⟨n, hn, e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one, Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e, hn, map_zero]; exact zero_lt_one)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma transfer_axis [DecidableEq I] (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ s * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull_wlower_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    {m : ℕ} {u : WP I s (ZMod p)} (hu : IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv : IsWeightedHomogeneous (genWeight p) (monomial d (1 : ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n + m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g) :
    pull p A (transfer r hD g) = g := by
  simpa [r.one] using pull_wlower_transfer r hD hg (isWeightedHomogeneous_one _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma shift_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    (z : J → W p s (ZMod p)) :
    let _wn := @W.ringData.{0}
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  intro _wn
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm), Action.pair_apply, Action.pair_apply,
    ← shift_wlower, ← shift_wlower, constantCoeff_shift, constantCoeff_shift,
    ← waeval_pull, pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jet_transfer {f g : WP J s (ZMod p)} (hf : Deg (wt p) D f) (hg : Deg (wt p) D g)
    {z : J → W p s (ZMod p)} {b : ℝ}
    (h : Jet z b f g) :
    let _wn := @W.ringData.{0}
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  intro _wn
  rw [Jet, ← map_sub, shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n, hn, e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e
end OAI.NumberTheory.ABC.Polar
end
end
end Source078
section Source079
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar.OpExtension
variable {I Ω K : Type*} [CommSemiring K]
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι : I → Ω) (L : MvPolynomial I K →ₗ[K] MvPolynomial Ω K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def separate : (MvPolynomial Ω K) →ₐ[K] (MvPolynomial I K) ⊗[K] (MvPolynomial Ω K) :=
  aeval (Function.extend ι (fun i => includeLeft (S := K) (X i)) (fun j => includeRight (X j)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma separate_rename (hι : Function.Injective ι) (g : (MvPolynomial I K)) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1 : (MvPolynomial Ω K)) := by
  have : (separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i : 1
    rw [AlgHom.comp_apply, rename_X, separate, aeval_X, hι.extend_apply]
  exact DFunLike.congr_fun this g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma separate_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1 : (MvPolynomial I K)) ⊗ₜ[K] h := by
  let e := rename (R := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have : (separate ι).comp e = includeRight.comp e := by
    ext j : 1
    dsimp [e]
    rw [rename_X, separate, aeval_X, Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g, rfl⟩ := hh
  exact DFunLike.congr_fun this g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extend (ι : I → Ω) (L : (MvPolynomial I K) →ₗ[K] (MvPolynomial Ω K)) : (MvPolynomial Ω K) →ₗ[K] (MvPolynomial Ω K) :=
  TensorProduct.lift ((LinearMap.mul K (MvPolynomial Ω K)).comp L) ∘ₗ (separate ι).toLinearMap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_rename_mul (hι : Function.Injective ι) (g : (MvPolynomial I K))
    {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g * h) = L g * h := by
  rw [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι, separate_outside ι hh,
    tmul_mul_tmul, mul_one, one_mul, TensorProduct.lift.tmul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_one (hι : Function.Injective ι) (hL : L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one, hL, mul_one] using extend_rename_mul ι L hι 1 (one_mem _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_mul_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) (f : (MvPolynomial Ω K)) :
    extend ι L (h * f) = h * extend ι L f := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_outside ι hh]
  induction separate (K := K) ι f with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul, one_mul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_kill (hι : Function.Injective ι) {x : (MvPolynomial I K)}
    (hL : ∀ g, L (x * g) = 0) (f : (MvPolynomial Ω K)) :
    extend ι L (rename ι x * f) = 0 := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι]
  induction separate (K := K) ι f with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul, TensorProduct.lift.tmul]
    change L (x * g) * _ = _
    rw [hL, zero_mul]
variable {w : Ω → ℕ} {wi : I → ℕ} {s : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma separate_induction (hscale : ∀ i, w (ι i) = s * wi i)
    (P : (MvPolynomial Ω K) → ℕ → Prop)
    (zero : ∀ n, P 0 n)
    (add : ∀ f g n, P f n → P g n → P (f + g) n)
    (mul : ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g * h) (s * a + b))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f * (rename ι g * h)) (n + (s * a + b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul, rename_C, mul_assoc, zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc, add_assoc]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hscale, ← add_assoc (s * _), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm : X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_, hx, rfl⟩
      rw [mul_left_comm (X x), add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_homog (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s * a))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extend_intertwines (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    {x : (MvPolynomial I K)} {y : (MvPolynomial Ω K)} {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → s * a ≤ n → L (x * g) = y * L g) :
    extend ι L (rename ι x * f) = y * extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x * f) = y * extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add, map_add, hp hm, hq hm, map_add, mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul, extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs, hL hg (by omega), mul_assoc]
end OAI.NumberTheory.ABC.Polar.OpExtension
end
end
end Source079
section Source080
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar.Digit
variable {I J K : Type*} [CommSemiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def lo (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def hi (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma split {t : ℕ} (ht : 0 < t) (d : I →₀ ℕ) :
    ∃ l h, (∀ i, l i < t) ∧ d = l + t • h :=
  ⟨lo t d, hi t d, fun _ => Nat.mod_lt _ ht, by
    ext i; simp [lo, hi, Nat.mod_add_div]⟩
variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def splice : MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1 : K)) * expand t (L (monomial (hi t d) 1))
variable {t}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma splice_monomial_one (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t) (h : I →₀ ℕ) :
    splice t u L (monomial (l + t • h) 1) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h 1)) := by
  have hlo : lo t (l + t • h) = l := by
    ext; simp [lo, Nat.mod_eq_of_lt (hl _)]
  have hhi : hi t (l + t • h) = h := by
    ext; simp [hi, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l + t • h) (1 : K) = basisMonomials I K (l + t • h)
    by rw [coe_basisMonomials]]
  rw [splice, Module.Basis.constr_basis, hlo, hhi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma splice_monomial (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (h : I →₀ ℕ) (c : K) :
    splice t u L (monomial (l + t • h) c) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h c)) := by
  have hscale (d : I →₀ ℕ) : monomial d c = c • monomial d (1 : K) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hscale, map_smul, splice_monomial_one u L ht hl,
    hscale h, map_smul, map_smul, mul_smul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma splice_mul_expand (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (g : MvPolynomial I K) :
    splice t u L (monomial l 1 * expand t g) =
      aeval u (monomial l (1 : K)) * expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial, monomial_mul_monomial, one_mul, splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma splice_one (ht : 0 < t) (hL : L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0 : monomial (0 : I →₀ ℕ) (1 : K) = 1 := rfl
  simpa only [h0, hL, map_one, one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma monomial_split (l h : I →₀ ℕ) (c : K) :
    monomial (l + t • h) c = monomial l 1 * expand t (monomial h c) := by
  rw [expand_monomial, monomial_mul_monomial, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma splice_kill (ht : 0 < t) {f : MvPolynomial I K}
    (hL : ∀ g, L (f * g) = 0) (g : MvPolynomial I K) :
    splice t u L (expand t f * g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | monomial d c =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [monomial_split, mul_left_comm, ← map_mul (expand t),
      splice_mul_expand u L ht hl, hL, map_zero, mul_zero]
variable {wI : I → ℕ} {wJ : J → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expand_homog {g : MvPolynomial I K} {a : ℕ}
    (hg : IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t * a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, hd, smul_eq_mul])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma splice_homog (ht : 0 < t) (hu : ∀ i, IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd, map_add, map_nsmul, smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma low_carry {l : I →₀ ℕ} (hl : ∀ i, l i < t) (i : I) :
    (∀ k, (l + Finsupp.single i 1 : I →₀ ℕ) k < t) ∨
      ∃ l' : I →₀ ℕ, (∀ k, l' k < t) ∧
        l + Finsupp.single i 1 = l' + Finsupp.single i t := by
  classical
  by_cases h : l i + 1 < t
  · left
    intro k
    by_cases hk : k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h' : l i + 1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk : k = i
      · simp [hk, h']
      · simp [Finsupp.single_eq_of_ne hk, hk]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma splice_X_mul (ht : 0 < t) {i : I} {j : J} (hu : u i = X j) {D : ℕ}
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → wI i + a ≤ D →
      L (X i * f) = X j * L f)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b)
    (hb : (wI i + b) / t ≤ D) :
    splice t u L (X i * g) = X j * splice t u L g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    have hX : X i * monomial l (1 : K) = monomial (l + Finsupp.single i 1) 1 := by
      rw [monomial_add_single, pow_one, mul_comm]
    rw [monomial_split, splice_mul_expand u L ht hl, ← mul_assoc, ← mul_assoc,
      ← hu, ← aeval_X (R := K) u i, ← map_mul (aeval u), hX]
    rcases low_carry hl i with hlow | ⟨l', hl', he⟩
    · exact splice_mul_expand u L ht hlow _
    · have hw : wI i + Finsupp.weight wI h ≤ D := by
        apply le_trans _ hb
        rw [Nat.le_div_iff_mul_le ht, mul_comm, mul_add, ← hd, map_add, map_nsmul,
          smul_eq_mul, ← add_assoc]
        have hw := congrArg (Finsupp.weight wI) he
        simp only [map_add, Finsupp.weight_single, smul_eq_mul] at hw
        omega
      rw [he, monomial_add_single, ← expand_X, mul_assoc, ← map_mul (expand t),
        splice_mul_expand u L ht hl',
        hL (isWeightedHomogeneous_monomial _ _ _ rfl) hw,
        map_mul (expand t), expand_X, expand_X,
        map_mul (aeval u), map_pow, aeval_X, hu, mul_assoc]
end OAI.NumberTheory.ABC.Polar.Digit
end
end
end Source080
section Source081
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J K : Type*} [Fintype I] [CommRing K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma linForm_homog (A : I → J → K) (j : J) (w : ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)
namespace Split
open Sum
variable (A : I → J → K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def π : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma π_inr (j : J) : π A (X (inr j)) = linForm A j := by simp [π]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma π_inl (g : MvPolynomial I K) : π A (rename inl g) = g := by
  have : (π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma π_homog {w n : ℕ} {g : MvPolynomial (I ⊕ J) K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def error (j : J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma π_error (j : J) : π A (error A j) = 0 := by rw [error, map_sub, π_inr, π_inl, sub_self]
variable [Fintype J] (b : J → I → K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def ψ : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j, b j i • error A j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ψ_homog {w n : ℕ} {g : MvPolynomial I K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ψ_X (i : I) : ψ A b (X i) = X (inl i) + ∑ j, b j i • error A j :=
  aeval_X _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma π_ψ (g : MvPolynomial I K) : π A (ψ A b g) = g := by
  have : (π A).comp (ψ A b) = .id _ _ := by
    ext i : 1
    rw [AlgHom.comp_apply, ψ_X, map_add, map_sum]
    simp only [map_smul, π_error, smul_zero, Finset.sum_const_zero, add_zero]
    simp [π]
  exact DFunLike.congr_fun this g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0) (j : J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k : J) : ∑ i, A i j * b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm, map_sum]
  simp only [map_smul, ψ_X, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hb', ite_smul, error, linForm]
end Split
open Split Sum
variable {p : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expand_eq (k : ℕ) (f : MvPolynomial J (ZMod p)) :
    f ^ (p ^ k) = expand (p ^ k) f := by
  have h : iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand, h, MvPolynomial.map_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LineRetraction.dilate [Fintype J] [DecidableEq J]
    {A : I → J → ZMod p} {d q : ℕ} (r : LineRetraction A d q)
    {b : J → I → ZMod p}
    (hb : ∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0)
    (k : ℕ) {D : ℕ} (hD : D / (p ^ k) ≤ d) :
    Nonempty (LineRetraction A D (q * p ^ k)) := by
  have ht : 0 < p ^ k := pow_pos (Fact.out (p := p.Prime)).pos _
  let L := r.L ∘ₗ (π A).toLinearMap
  let u : I ⊕ J → MvPolynomial J (ZMod p) := Sum.elim (fun _ => 0) X
  refine ⟨⟨Digit.splice (p ^ k) u L ∘ₗ (ψ A b).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change Digit.splice _ _ _ (ψ A b 1) = 1
    rw [map_one]
    apply Digit.splice_one u L ht
    change r.L (π A 1) = 1
    rw [map_one, r.one]
  · intro g n hg
    apply Digit.splice_homog u L ht _ _ (ψ_homog A b hg)
    · rintro (i | j)
      · exact isWeightedHomogeneous_zero ..
      · exact isWeightedHomogeneous_X ..
    · exact fun {_ _} hf => r.homog (π_homog A hf)
  · intro j g n hg hn
    change Digit.splice _ _ _ (ψ A b (linForm A j * g)) = _
    rw [map_mul (ψ A b), ψ_form A b hb]
    refine Digit.splice_X_mul u L ht rfl ?_ (ψ_homog A b hg)
      ((Nat.div_le_div_right hn).trans hD)
    intro f a hf ha
    change r.L (π A (X (inr j) * f)) = _
    rw [map_mul (π A), π_inr]
    exact r.intertwines j (π_homog A hf) ha
  · intro i g
    change Digit.splice _ _ _ (ψ A b (X i ^ (q * p ^ k) * g)) = 0
    rw [map_mul (ψ A b), pow_mul, map_pow (ψ A b), expand_eq]
    apply Digit.splice_kill u L ht
    intro h
    change r.L (π A (ψ A b (X i ^ q) * h)) = 0
    rw [map_mul (π A), π_ψ]
    exact r.kill i _
end OAI.NumberTheory.ABC.Polar
end
end Source081
section Source082
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J Ω K : Type*} [CommRing K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma supported_of_high_vars {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {v : Set Ω}
    {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
    (hv : ∀ x ∈ v, n ≤ w x)
    (hc : ∀ x ∈ v, n = w x → g.coeff (Finsupp.single x 1) = 0) :
    g ∈ supported K vᶜ := by
  rw [mem_supported]
  intro x hx hxv
  obtain ⟨d, hd, hdx⟩ := (mem_vars_iff_mem_support x).mp hx
  obtain ⟨a, rfl⟩ : ∃ a, d = Finsupp.single x 1 + a :=
    exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdx)))
  rw [mem_support_iff] at hd
  have h := hg hd
  rw [map_add, Finsupp.weight_single, one_smul] at h
  have h0 : Finsupp.weight w a = 0 := by have := hv x hxv; omega
  have ha : a = 0 := by
    have hw' := nonTorsionWeight_of (fun x => (hw x).ne')
    exact Finsupp.ext ((weightedDegree_eq_zero_iff hw').mp h0)
  rw [ha, add_zero] at hd
  exact hd (hc x hxv (by omega))
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma coeff_insert {ι : I → Ω} (hι : Function.Injective ι)
    (A : I → J → K) (i : I) (j : J) :
    (rename ι (linForm A j)).coeff (Finsupp.single (ι i) 1) = A i j := by
  classical
  simp [linForm, coeff_X, Finsupp.single_left_inj, hι.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure SlotOp (ι : I → Ω) (w : Ω → ℕ) (s : ℕ)
    (A : I → J → K) (E : J → MvPolynomial Ω K) (D c : ℕ) where
  F : MvPolynomial Ω K →ₗ[K] MvPolynomial Ω K
  one : F 1 = 1
  homog {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n) :
    IsWeightedHomogeneous w (F g) n
  intertwines (j : J) {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
      (hD : s + n ≤ D) :
    F (E j * g) = rename ι (linForm A j) * F g
  kill (i : I) (g : MvPolynomial Ω K) : F (X (ι i) ^ c * g) = 0
  outside {h : MvPolynomial Ω K} (hh : h ∈ supported K (Set.range ι)ᶜ)
      (g : MvPolynomial Ω K) :
    F (h * g) = h * F g
open OpExtension
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma slotOp_nonempty {ι : I → Ω} (hι : Function.Injective ι)
    {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {s : ℕ} (hs : 0 < s)
    (hwι : ∀ i, w (ι i) = s)
    {A : I → J → K} {E : J → MvPolynomial Ω K}
    (hE : ∀ j, IsWeightedHomogeneous w (E j) s)
    (hA : ∀ i j, (E j).coeff (Finsupp.single (ι i) 1) = A i j)
    {D c : ℕ} (r : LineRetraction A (D / s) c) :
    Nonempty (SlotOp ι w s A E D c) := by
  let M (j) := rename ι (linForm A j)
  have hM (j) : IsWeightedHomogeneous w (M j) s :=
    Homogeneous.rename (linForm_homog A j s) hwι
  let e (j) := E j - M j
  have he (j) : IsWeightedHomogeneous w (e j) s := Homogeneous.sub (hE j) (hM j)
  have hout (j) : e j ∈ supported K (Set.range ι)ᶜ := by
    apply supported_of_high_vars hw (he j)
    · rintro _ ⟨i, rfl⟩; exact (hwι i).ge
    · rintro _ ⟨i, rfl⟩ _
      exact (coeff_sub _ _ _ _).trans (sub_eq_zero.mpr ((hA i j).trans
        (coeff_insert hι A i j).symm))
  let y (j) := M j - e j
  have hy (j) : IsWeightedHomogeneous w (y j) s := Homogeneous.sub (hM j) (he j)
  let L := (aeval y).toLinearMap ∘ₗ r.L
  have hscale (i) : w (ι i) = s * (fun _ : I => 1) i := by simp [hwι]
  refine ⟨⟨extend ι L, ?_, ?_, ?_, ?_, fun hh g => extend_mul_outside ι L hh g⟩⟩
  · apply extend_one ι L hι
    change aeval y (r.L 1) = _
    rw [r.one, map_one]
  · intro g n hg
    apply extend_homog ι L hι (wi := fun _ => 1) hscale _ hg
    intro f a hf
    have hre : IsWeightedHomogeneous (fun _ => s) (r.L f) (s * a) :=
      Homogeneous.reweight (r.homog hf) (AddMonoidHom.mulLeft s) (fun _ => (mul_one s).symm)
    exact Homogeneous.aeval hre hy
  · intro j g n hg hD
    have hlin : extend ι L (M j * g) = y j * extend ι L g := by
      apply extend_intertwines ι L hι (wi := fun _ => 1) hscale hg
      intro f a hf ha
      have hd : 1 + a ≤ D / s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [mul_comm, mul_add, mul_one]; omega)
      change aeval y (r.L _) = _
      rw [r.intertwines j hf hd, map_mul, aeval_X]
      rfl
    have heq : E j = M j + e j := (add_sub_cancel ..).symm
    have hye : y j + e j = M j := sub_add_cancel ..
    rw [heq, add_mul, map_add, hlin, extend_mul_outside ι L (hout j),
      ← add_mul, hye]
  · intro i g
    rw [← rename_X, ← map_pow]
    apply extend_kill ι L hι
    intro f
    change aeval y (r.L _) = _
    rw [r.kill, map_zero]
end OAI.NumberTheory.ABC.Polar
end
end
end Source082
section Source083
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
namespace Triangular
variable {I J : Type} [Fintype I] {p s : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def slot (h : Fin s) (i : I) : I × Fin s := (i, h)
variable (A : I → J → ZMod p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def linear (x : J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  rename (slot x.2) (linForm A x.1)
variable (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def system (m : ℕ) (x : J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  if x.2.val < m then E x else linear A x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private structure PartialRetraction (D q m : ℕ) where
  L : (MvPolynomial (I × Fin s) (ZMod p)) →ₗ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p))
  one : L 1 = 1
  homog {g : (MvPolynomial (I × Fin s) (ZMod p))} {n : ℕ} (hg : IsWeightedHomogeneous (genWeight p) g n) :
    IsWeightedHomogeneous (genWeight p) (L g) n
  intertwines (x : J × Fin s) {g : (MvPolynomial (I × Fin s) (ZMod p))} {n : ℕ}
      (hg : IsWeightedHomogeneous (genWeight p) g n)
      (hD : genWeight p x + n ≤ D) :
    L (system A E m x * g) = X x * L g
  kill (x : I × Fin s) (hx : x.2.val < m) (g : (MvPolynomial (I × Fin s) (ZMod p))) :
    L (X x ^ genCap p q x * g) = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma start [Fintype J] [DecidableEq J]
    {b : J → I → ZMod p}
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0)
    (D q : ℕ) :
    Nonempty (PartialRetraction A E D q 0) := by
  let y (x : I × Fin s) : (MvPolynomial (J × Fin s) (ZMod p)) := ∑ j, b j x.1 • X (j, x.2)
  let φ : (MvPolynomial (I × Fin s) (ZMod p)) →ₐ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p)) := aeval y
  have hφ (x : J × Fin s) : φ (linear A x) = X x := by
    rcases x with ⟨k, h⟩
    have hb' (j : J) : ∑ i, A i k * b j i = if j = k then 1 else 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [linear, linForm, φ, map_sum, map_smul, rename_X, aeval_X, y, slot,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hb', ite_smul]
  refine ⟨⟨φ.toLinearMap, φ.map_one, ?_, ?_, ?_⟩⟩
  · intro g n hg
    apply Homogeneous.aeval hg
    intro i
    exact IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
      Homogeneous.smul (isWeightedHomogeneous_X ..) _
  · intro x g n _ _
    change φ (_ * g) = X x * φ g
    rw [system, ite_eq_right (Nat.not_lt_zero _), map_mul, hφ]
  · intro x hx
    exact absurd hx (Nat.not_lt_zero _)
variable [Fact p.Prime]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma outside_X (h : Fin s) (x : I × Fin s) (hx : x.2 ≠ h) :
    X x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  rw [X_mem_supported]
  rintro ⟨i, rfl⟩
  exact hx rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma outside_system
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (x : J × Fin s) (hx : x.2 ≠ h) :
    system A E h.val x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  unfold system
  split
  · rename_i hlt
    have hw (i : I) : genWeight p x < genWeight p (slot h i) :=
      Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hlt
    apply supported_of_high_vars _ (hE x)
    · rintro _ ⟨i, rfl⟩; exact (hw i).le
    · rintro _ ⟨i, rfl⟩ heq; exact absurd heq (hw i).ne
    · intro; exact pow_pos (Fact.out (p := p.Prime)).pos _
  · simp only [linear, linForm, map_sum, map_smul, rename_X]
    exact sum_mem fun i _ => (supported _ _).smul_mem (outside_X h (slot x.2 i) hx) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma step {D q : ℕ}
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (r : PartialRetraction A E D q h.val)
    (op : SlotOp (slot h) (genWeight p) (p ^ h.val)
      A (fun j => E (j, h)) D (q * p ^ (s - 1 - h.val))) :
    Nonempty (PartialRetraction A E D q (h.val + 1)) := by
  refine ⟨⟨r.L ∘ₗ op.F, ?_, ?_, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply, op.one, r.one]
  · exact fun hg => r.homog (op.homog hg)
  · intro x g n hg hD
    suffices op.F (system A E (h.val + 1) x * g) = system A E h.val x * op.F g from by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, this,
        r.intertwines x (op.homog hg) hD]
    by_cases hx : x.2 = h
    · rcases x with ⟨j, h'⟩
      change h' = h at hx
      subst h'
      rw [system, ite_eq_left (Nat.lt_succ_self _), system, ite_eq_right (Nat.lt_irrefl _)]
      exact op.intertwines j hg hD
    · have hiff : x.2.val < h.val + 1 ↔ x.2.val < h.val := by omega
      have heq : system A E (h.val + 1) x = system A E h.val x := by
        simp only [system, hiff]
      rw [heq]
      exact op.outside (outside_system A E hE h x hx) g
  · intro x hx g
    rw [LinearMap.comp_apply]
    by_cases hxe : x.2 = h
    · rcases x with ⟨i, h'⟩
      change h' = h at hxe
      subst h'
      change r.L (op.F (X (slot h i) ^ (q * _) * g)) = 0
      rw [op.kill i g, map_zero]
    · rw [op.outside (pow_mem (outside_X h x hxe) _)]
      exact r.kill x (by omega) _
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma finish {D q : ℕ} (r : PartialRetraction A E D q s) :
    Nonempty (TriRetraction E D q) := by
  refine ⟨⟨r.L, r.one, r.homog, ?_, fun x => r.kill x x.2.isLt⟩⟩
  intro x g n hg hD
  simpa only [system, ite_eq_left x.2.isLt] using r.intertwines x hg hD
end Triangular
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triRetraction_theorem : TriRetractionStatement := by
  intro I J _ _ _ p s d q D _ A b E hb hE hA r hD
  have build (m : ℕ) (hm : m ≤ s) :
      Nonempty (Triangular.PartialRetraction A E D q m) := by
    induction m with
    | zero => exact Triangular.start A E hb D q
    | succ m ih =>
      obtain ⟨r'⟩ := ih (by omega)
      let h : Fin s := ⟨m, hm⟩
      have hd : D / p ^ h.val / p ^ (s - 1 - h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le
          (show h.val ≤ s - 1 by omega)]
        exact hD
      obtain ⟨rh⟩ := r.dilate hb _ hd
      have hι : Function.Injective (Triangular.slot (I := I) h) :=
        fun _ _ he => congrArg Prod.fst he
      have hp := (Fact.out (p := p.Prime)).pos
      have hw : ∀ x : I × Fin s, 0 < genWeight p x := fun _ => pow_pos hp _
      obtain ⟨op⟩ := slotOp_nonempty hι hw (pow_pos hp h.val) (fun _ => rfl)
        (fun j => hE (j, h)) (fun i j => hA i j h) rh
      exact Triangular.step A E hE h r' op
  obtain ⟨r'⟩ := build s le_rfl
  exact Triangular.finish A E r'
end OAI.NumberTheory.ABC.Polar
end
end Source083
end Port322
namespace Port322
section Source232
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier
namespace Menu
variable {x y : Obj K S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev setData : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext {m n : Menu K S} (h : letI := @Menu.setData; ∀ x, x ∈ m ↔ x ∈ n) : m = n :=
  let _ds := @Menu.setData
  SetLike.ext h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finite (m : Menu K S) : letI := @Menu.setData; (m : Set (Obj K S)).Finite := m.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma live (m : Menu K S) : letI := @Menu.setData; Live (m : Set (Obj K S)) := m.3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonempty (m : Menu K S) : letI := @Menu.setData; (m : Set (Obj K S)).Nonempty :=
  let _ds := @Menu.setData
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonemptyData (m : Menu K S) : letI := @Menu.setData; Nonempty m := m.nonempty.to_subtype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev fintypeData (m : Menu K S) : letI := @Menu.setData; Fintype m := m.finite.fintype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev partialData : PartialOrder (Menu K S) := letI := @Menu.setData; PartialOrder.lift _ SetLike.coe_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev maxData : Max (Menu K S) :=
  let _ds := @Menu.setData
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev semilatticeData : SemilatticeSup (Menu K S) :=
  let _ds := @Menu.setData
  let _di := @Menu.partialData
  let _dj := @Menu.maxData
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_iff {m n : Menu K S} : letI := @Menu.setData; letI := @Menu.semilatticeData; m ≤ n ↔ (m : Set (Obj K S)) ⊆ n := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_sup (m n : Menu K S) : letI := @Menu.setData; letI := @Menu.semilatticeData; ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_sup {m n : Menu K S} : letI := @Menu.setData; letI := @Menu.semilatticeData; x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def single (x : Obj K S) (h : letI := @Obj.monoidZeroData; x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_single (hx : letI := @Obj.monoidZeroData; x ≠ 0) : letI := @Menu.setData; (single x hx : Set (Obj K S)) = {x} := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_single (hx : letI := @Obj.monoidZeroData; x ≠ 0) : letI := @Menu.setData; y ∈ single x hx ↔ y = x := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev oneData : One (Menu K S) := letI := @Obj.monoidZeroData; letI := @Obj.nontrivialData; ⟨single 1 one_ne_zero⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mulData : Mul (Menu K S) :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev powData : Pow (Menu K S) ℕ :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev monoidData : CommMonoid (Menu K S) :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _do := @Menu.oneData
  let _dm := @Menu.mulData
  let _dq := @Menu.powData
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distribData : letI := @Menu.monoidData; letI := @Menu.semilatticeData; Tropical.SupDistrib (Menu K S) :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  ⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeHom : letI := @Obj.monoidZeroData; letI := @Menu.monoidData; Menu K S →* Set (Obj K S) := letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; ⟨⟨SetLike.coe,rfl⟩,fun _ _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_one : letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_one : letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_mul (m n : Menu K S) : letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_pow (m : Menu K S) (n : ℕ) :
    letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul_mem {m n : Menu K S} (hx : letI := @Menu.setData; x ∈ m) (hy : letI := @Menu.setData; y ∈ n) : letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; x*y ∈ m*n :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  Set.mul_mem_mul hx hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_mem {m : Menu K S} (hx : letI := @Menu.setData; x ∈ m) (n : ℕ) : letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; x^n ∈ m^n :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  Set.pow_mem_pow hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    letI := @Obj.monoidZeroData; letI := @Menu.setData; letI := @Menu.monoidData; (↑(∏ i ∈ s, f i) : Set (Obj K S)) = ∏ i ∈ s, (f i : Set (Obj K S)) :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _dc := @Menu.monoidData
  map_prod coeHom _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma single_mul (hx : letI := @Obj.monoidZeroData; x ≠ 0) (hy : letI := @Obj.monoidZeroData; y ≠ 0) :
    letI := @Obj.monoidZeroData; letI := @Obj.noZeroDivisorsData; letI := @Menu.monoidData; single (x*y) (mul_ne_zero hx hy) = single x hx * single y hy :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  SetLike.coe_injective Set.singleton_mul_singleton.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (f : S → S') : letI := @Menu.monoidData; Menu K S →* Menu K S' :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _dc := @Menu.monoidData
  {
    toFun m := ⟨_, m.finite.image _, m.live.map f⟩
    map_one' := SetLike.coe_injective (by
      change _ '' (1 : Set (Obj K S)) = 1
      rw [Set.image_one, map_one]
      rfl)
    map_mul' _ _ := SetLike.coe_injective (Set.image_mul _) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_map (f : S → S') (m : Menu K S) :
    letI := @Menu.setData; (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    letI := @Menu.setData; y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_sup (f : S → S') (m n : Menu K S) : letI := @Menu.semilatticeData; map f (m ⊔ n) = map f m ⊔ map f n :=
  let _ds := @Menu.setData
  SetLike.coe_injective (Set.image_union ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_single (f : S → S') (hx : letI := @Obj.monoidZeroData; x ≠ 0) :
    letI := @Obj.monoidZeroData; map f (single x hx) = single (Obj.map f x) (by simpa only [Ne,Obj.map_eq_zero] using hx) :=
  let _ds := @Menu.setData
  SetLike.coe_injective Set.image_singleton
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def R (m n : Menu K S) := letI := @Menu.setData; AsymptoticOrder (m : Set (Obj K S)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compatible : letI := @Menu.monoidData; letI := @Menu.semilatticeData; Tropical.Compatible (R (K := K) (S := S)) :=
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  {
    of_le := AsymptoticOrder.of_sub
    trans h g := AsymptoticOrder.trans h g (live _)
    mul_right z h := AsymptoticOrder.mul_right h z
    sup_le h g := AsymptoticOrder.union h g (live _)
    one_le m := by
      obtain ⟨x,h,z⟩ := m.live
      exact Dominated.tx (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩) }
end Menu
namespace Price
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pay (p : Price K S) (m : Menu K S) : ℝ :=
  let _df := @Price.funData
  let _ds := @Menu.setData
  let _da := @Menu.nonemptyData
  let _db := @Menu.fintypeData
  Finset.univ.sup' Finset.univ_nonempty (fun x : m => p x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_continuous (m : Menu K S) : letI := @Price.topologyData; Continuous (fun p : Price K S => p.pay m) :=
  let _df := @Price.funData
  let _dp := @Price.topologyData
  let _ds := @Menu.setData
  let _da := @Menu.nonemptyData
  let _db := @Menu.fintypeData
  Continuous.finset_sup'_apply (f := fun x : m => fun p : Price K S => p x)
    Finset.univ_nonempty (fun (x : m) _ => Price.continuous_eval (K := K) (S := S) x.val)
variable (p : Price K S) {x : Obj K S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_le {m : Menu K S} {a : ℝ} : letI := @Price.funData; letI := @Menu.setData; p.pay m ≤ a ↔ ∀ x ∈ m, p x ≤ a := by
  let _df := @Price.funData
  let _ds := @Menu.setData
  let _da := @Menu.nonemptyData
  let _db := @Menu.fintypeData
  simp [pay]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_pay {m : Menu K S} (hx : letI := @Menu.setData; x ∈ m) : letI := @Price.funData; p x ≤ p.pay m :=
  let _df := @Price.funData
  let _ds := @Menu.setData
  p.pay_le.mp le_rfl x hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_achieve (m : Menu K S) : letI := @Price.funData; letI := @Menu.setData; letI := @Obj.monoidZeroData; ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  let _df := @Price.funData
  let _ds := @Menu.setData
  let _da := @Menu.nonemptyData
  let _db := @Menu.fintypeData
  let _dw := @Obj.monoidZeroData
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i : m => p i)
  have b : p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z : x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_single (h : letI := @Obj.monoidZeroData; x ≠ 0) : letI := @Price.funData; p.pay (Menu.single x h) = p x :=
  let _df := @Price.funData
  let _ds := @Menu.setData
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_nonneg (m : Menu K S) : 0 ≤ p.pay m :=
  let _ds := @Menu.setData
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_le_pay {m n : Menu K S} :
    letI := @Price.funData; letI := @Menu.setData; p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n, p x ≤ p y := by
  let _df := @Price.funData
  let _ds := @Menu.setData
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩, fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_tx {m n : Menu K S} (h : letI := @Menu.setData; AsymptoticOrder (m : Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  let _ds := @Menu.setData
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_mono : letI := @Menu.semilatticeData; Monotone p.pay :=
  let _ds := @Menu.setData
  let _dl := @Menu.semilatticeData
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_mul (m n : Menu K S) : letI := @Menu.monoidData; p.pay (m*n) = p.pay m + p.pay n := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _dc := @Menu.monoidData
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_sup (m n : Menu K S) : letI := @Menu.semilatticeData; p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  let _ds := @Menu.setData
  let _dl := @Menu.semilatticeData
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tropical : letI := @Menu.monoidData; letI := @Menu.semilatticeData; Tropical.IsPrice Menu.R p.pay := letI := @Menu.monoidData; letI := @Menu.semilatticeData; ⟨p.pay_tx, p.pay_mul, p.pay_sup⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_one : letI := @Menu.monoidData; p.pay 1 = 0 :=
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  p.tropical.one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_pow (m : Menu K S) (n : ℕ) : letI := @Menu.monoidData; p.pay (m^n) = n * p.pay m :=
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  p.tropical.pow _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    letI := @Menu.monoidData; p.pay (∏ i ∈ s, f i) = ∑ i ∈ s, p.pay (f i) :=
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  p.tropical.prod _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_pull (f : S' → S) (m : Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  let _ds := @Menu.setData
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_scale (c : ℝ) (hc : 0 ≤ c) (m : Menu K S) : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pay_zero (m : Menu K S) : letI := @Price.zeroData; (0 : Price K S).pay m = 0 :=
  let _dz := @Price.zeroData
  let ⟨_,_,_,e⟩ := (0 : Price K S).pay_achieve m; e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext_pay {p q : Price K S} (e : ∀ m, p.pay m = q.pay m) : p = q := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  apply Price.ext
  intro x
  by_cases h : x = 0
  · simp [h,p.zero,q.zero]
  · simpa only [pay_single] using e (Menu.single x h)
end Price
namespace Menu
variable {v : Menu K S → ℝ} (hv : letI := @Menu.monoidData; letI := @Menu.semilatticeData; Tropical.IsPrice R v)
include hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma single_le {x : Obj K S} {m : Menu K S} (hx : letI := @Obj.monoidZeroData; x ≠ 0) (h : letI := @Menu.setData; x ∈ m) :
    v (single x hx) ≤ v m :=
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  let _ds := @Menu.setData
  hv.mono (AsymptoticOrder.of_sub (Set.singleton_subset_iff.mpr h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma achieve (m : Menu K S) :
    letI := @Menu.setData; ∃ x ∈ m, ∃ hx, v m = v (single x hx) := by
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _da := @Menu.nonemptyData
  let _db := @Menu.fintypeData
  let _dl := @Menu.semilatticeData
  let _dc := @Menu.monoidData
  let T := {x : m // (x : Obj K S) ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y' : T := ⟨⟨_,hy⟩,y0⟩
  have : Nonempty T := ⟨y'⟩
  let f : T → Menu K S := fun x => single x.1 x.2
  let n := Finset.univ.sup' Finset.univ_nonempty f
  have mem (z : T) : (z.1 : Obj K S) ∈ n := by
    have le : f z ≤ n := Finset.le_sup' f (Finset.mem_univ _)
    exact le (Set.mem_singleton _)
  have r : R m n := Dominated.tx (by
    intro x hx
    by_cases z : x = 0
    · subst x; exact ⟨_,mem y', Obj.Res.zero _⟩
    · exact ⟨_,mem ⟨⟨_,hx⟩,z⟩,Obj.Res.refl _⟩)
  have k := hv.mono r
  dsimp only [n] at k
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at k
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v ∘ f)
  exact ⟨_, x.1.2, x.2, le_antisymm (k.trans e.le) (single_le hv _ x.1.2)⟩
end Menu
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Price.of_tropical {v : Menu K S → ℝ} (hv : letI := @Menu.monoidData; letI := @Menu.semilatticeData; Tropical.IsPrice Menu.R v) :
    ∃ p : Price K S, v = p.pay := by
  let _df := @Price.funData
  let _dw := @Obj.monoidZeroData
  let _dn := @Obj.noZeroDivisorsData
  let _ds := @Menu.setData
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  let f := fun x : Obj K S => if h : x ≠ 0 then v (Menu.single x h) else 0
  have z : f 0 = 0 := dite_eq_right (not_not.mpr rfl)
  have s {x} (h : x ≠ 0) : f x = v (Menu.single x h) := dite_eq_left h
  have nn (x) : 0 ≤ f x := by
    by_cases h : x = 0
    · rw [h,z]
    · rw [s h]
      exact hv.nonneg Menu.compatible _
  have hf : IsPrice f := {
    zero := z
    nonneg := nn
    mul := by
      intro x y hx hy
      rw [s hx,s hy,s (mul_ne_zero hx hy),Menu.single_mul,hv.mul]
    res := by
      intro x y h
      by_cases hy : y = 0
      · rw [hy,z]; exact nn x
      rw [s hy,s (h.ne hy)]
      exact hv.mono (Dominated.tx (by intro b hb; rw [show b = y from hb]; exact ⟨_,rfl,h⟩))
    tx := by
      intro x V hf hl t
      let n : Menu K S := ⟨V,hf,hl⟩
      obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv n
      refine ⟨y,hy,?_⟩
      by_cases hx : x = 0
      · rw [hx,z]; exact nn y
      rw [s hx,s zy,←e]
      exact hv.mono t
  }
  let p : Price K S := ⟨f,hf⟩
  refine ⟨p, funext (fun m => ?_)⟩
  apply le_antisymm
  · obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
    rw [e,← s zx]
    exact p.le_pay hx
  · obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
    exact e.le.trans ((s zx).le.trans (Menu.single_le hv zx hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Menu.compare_of_unit {g : Obj K S} (hg : letI := @Obj.monoidZeroData; g ≠ 0)
    (hu : letI := @Menu.monoidData; Tropical.IsPowerUnit Menu.R (Menu.single g hg))
    {m n : Menu K S} (h : ∀ p : Price K S, p.pay m ≤ p.pay n) :
    letI := @Menu.setData; AsymptoticOrder (m : Set (Obj K S)) n := by
  let _dw := @Obj.monoidZeroData
  let _ds := @Menu.setData
  let _dc := @Menu.monoidData
  let _dl := @Menu.semilatticeData
  let _dd := @Menu.distribData
  refine AsymptoticOrder.of_iterates (g := g) n.live (fun d _ => ?_)
  exact Menu.compatible.iterates (x := m) (y := n) hu (fun v hv => by
    obtain ⟨p,rfl⟩ := Price.of_tropical hv
    exact h p) d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Menu.tx_iff [Laws] [Finite S] [Nonempty S] (m n : Menu K S) :
    letI := @Menu.setData; AsymptoticOrder (m : Set (Obj K S)) n ↔ ∀ p : Price K S, p.pay m ≤ p.pay n :=
  let _ds := @Menu.setData
  ⟨fun h p => p.pay_tx h, fun h =>
    Laws.compare _ _ m.finite m.live n.finite n.live
      (fun p => p.pay_le_pay.mp (h p))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Price.pay_sup' {J : Type*} (p : Price K S) {s : Finset J} (hs : s.Nonempty)
    (f : J → Menu K S) :
    letI := @Menu.semilatticeData; p.pay (s.sup' hs f) = s.sup' hs (p.pay ∘ f) :=
  let _dl := @Menu.semilatticeData
  Finset.apply_sup'_eq_sup'_comp _ _ p.pay_sup
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Menu.mem_sup' {J : Type*} {s : Finset J} (hs : s.Nonempty)
    {f : J → Menu K S} {x : Obj K S} :
    letI := @Menu.setData; letI := @Menu.semilatticeData; x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  let _ds := @Menu.setData
  let _dl := @Menu.semilatticeData
  constructor
  · refine Finset.sup'_induction hs f (p := fun m => x ∈ m → ∃ i ∈ s, x ∈ f i) ?_ ?_
    · exact fun _ a _ b => Or.rec a b
    · exact fun i hi hx => ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact (Menu.le_iff.mp (Finset.le_sup' f hi)) hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Menu.motion [Laws] [Fintype S] (m : Menu K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p.pay (Menu.map f m) ≤ p.pay (Menu.map g m) + (∑ i, p.d (f i) (g i)) * C := by
  let _df := @Price.funData
  let _ds := @Menu.setData
  let _da := @Menu.nonemptyData
  let _db := @Menu.fintypeData
  choose C nn h using fun x : m => obj_motion (x : Obj K S)
  obtain ⟨x,hx⟩ := Finite.exists_max C
  refine ⟨_,nn x,fun p f g => p.pay_le.mpr ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (h ⟨y,hy⟩ p f g).trans (add_le_add
    (p.le_pay (mem_map.mpr ⟨_,hy,rfl⟩))
    (mul_le_mul_of_nonneg_left (hx _) (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..))))
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end Source232

end Port322
