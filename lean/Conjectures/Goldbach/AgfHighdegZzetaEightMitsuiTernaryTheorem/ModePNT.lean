import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Basic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ArchLattice
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.QCharBasic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Geometry
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.BoxOrbit
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.BoxPNT

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeDefs (Apache-2.0). -/

/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The coefficient sums now run over ideals of an arbitrary number field. -/
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def idealOne (K : Type) [Field K] [NumberField K] : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' I J := by
    by_cases hI : I = 0
    · simp [hI]
    by_cases hJ : J = 0
    · simp [hJ]
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, one_mul]

lemma idealOne_apply {I : Ideal (𝓞 K)} (hI : I ≠ 0) : idealOne K I = 1 :=
  ite_eq_right hI

lemma norm_idealOne_le_one (I : Ideal (𝓞 K)) : ‖idealOne K I‖ ≤ 1 := by
  by_cases hI : I = 0
  · rw [hI, map_zero, norm_zero]; exact zero_le_one
  · rw [idealOne_apply hI, norm_one]

def qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ idealLayer K n, ξ I

def qPrimeCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ idealLayer K n, (vm I : ℂ) * ξ I

def qLogCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else qPrimeCoeff ξ n / (Real.log (n : ℝ) : ℂ)

def qDirSum (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ :=
  ∑ I ∈ idealBall K N, ξ I

def qTail (ξ : Ideal (𝓞 K) →*₀ ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

def qLFunction (ξ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : ℂ :=
  s * qTail ξ 1 s

def DirBound (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ‖∑ I ∈ idealBall K N, ξ I‖ ≤ D * (N : ℝ) ^ (1-δ)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ShapeBump (Apache-2.0). -/

open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- The squared Euclidean length, used to cut off the origin smoothly. -/
def shapeEnergy (x : Arch K) : ℝ := ∑ v, ‖x v‖ ^ 2

theorem shapeEnergy_zero (K : Type) [Field K] [NumberField K] :
    shapeEnergy (0 : Arch K) = 0 := by simp [shapeEnergy]

theorem shapeEnergy_smul (r : ℝ) (x : Arch K) :
    shapeEnergy (r • x) = r ^ 2 * shapeEnergy x := by
  simp only [shapeEnergy, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem contDiff_shapeEnergy (K : Type) [Field K] [NumberField K] :
    ContDiff ℝ ∞ (shapeEnergy (K := K)) := by
  unfold shapeEnergy
  exact ContDiff.sum fun v _ => (contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ

theorem norm_sq_le_shapeEnergy (x : Arch K) (v : InfinitePlace K) :
    ‖x v‖ ^ 2 ≤ shapeEnergy x :=
  Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)

theorem pi_norm_sq_le_shapeEnergy (x : Arch K) : ‖x‖ ^ 2 ≤ shapeEnergy x := by
  have hE : 0 ≤ shapeEnergy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (shapeEnergy x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun v => ?_
    exact (Real.le_sqrt (norm_nonneg _) hE).mpr (norm_sq_le_shapeEnergy x v)
  exact (Real.le_sqrt (norm_nonneg _) hE).mp h

theorem shapeEnergy_pos {x : Arch K} (hx : x ≠ 0) : 0 < shapeEnergy x :=
  (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (pi_norm_sq_le_shapeEnergy x)

/-- A smooth angular cutoff on a cone with all coordinates comparable. -/
def shapeBump (B : ℝ) (x : Arch K) : ℝ :=
  ∏ v, Real.smoothTransition (B * ‖x v‖ ^ 2 / shapeEnergy x - 1)

theorem shapeBump_nonneg (B : ℝ) (x : Arch K) : 0 ≤ shapeBump B x :=
  Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _)

theorem shapeBump_of_zero (B : ℝ) {x : Arch K} {v : InfinitePlace K} (hv : x v = 0) :
    shapeBump B x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ v) (Real.smoothTransition.zero_of_nonpos ?_)
  simp [hv]

theorem shapeBump_zero (B : ℝ) : shapeBump B (0 : Arch K) = 0 :=
  shapeBump_of_zero B (v := Classical.arbitrary (InfinitePlace K)) rfl

theorem shapeBump_smul (B : ℝ) {r : ℝ} (hr : 0 < r) (x : Arch K) :
    shapeBump B (r • x) = shapeBump B x := by
  unfold shapeBump
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [shapeEnergy_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← mul_assoc, mul_comm B (r ^ 2), mul_assoc, mul_div_mul_left _ _ (pow_pos hr 2).ne']

theorem contDiffAt_shapeBump (B : ℝ) {x : Arch K} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (shapeBump B) x := by
  unfold shapeBump
  refine contDiffAt_prod fun v _ => ?_
  have h : ContDiffAt ℝ ∞ (fun y : Arch K => B * ‖y v‖ ^ 2 / shapeEnergy y - 1) x :=
    ((contDiffAt_const.mul
      ((contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ).contDiffAt).div
        (contDiff_shapeEnergy K).contDiffAt (shapeEnergy_pos hx).ne').sub contDiffAt_const
  exact Real.smoothTransition.contDiffAt.comp x h

/-- The cutoff vanishes on a neighborhood of every nonzero vector with
a zero coordinate. No reciprocal is taken near these boundary points. -/
theorem shapeBump_eventually_zero (B : ℝ) {x : Arch K} (hx : x ≠ 0)
    {v : InfinitePlace K} (hv : x v = 0) :
    shapeBump B =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : ContinuousAt (fun y : Arch K => B * ‖y v‖ ^ 2 / shapeEnergy y) x :=
    (continuousAt_const.mul ((continuous_apply _).continuousAt.norm.pow 2)).div
      (contDiff_shapeEnergy K).continuous.continuousAt (shapeEnergy_pos hx).ne'
  have hlt : B * ‖x v‖ ^ 2 / shapeEnergy x < 1 := by simp [hv]
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ v)
    (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le))

theorem shapeBump_support {B : ℝ} (hB : 1 ≤ B) {x : Arch K} (hx : shapeBump B x ≠ 0)
    (v : InfinitePlace K) : ‖x‖ ≤ B * ‖x v‖ := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ shapeBump_zero B)
  have h : 1 ≤ B * ‖x v‖ ^ 2 / shapeEnergy x := by
    by_contra! h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ v)
      (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hB2 : B ≤ B ^ 2 := by nlinarith only [hB]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).mp
  rw [mul_pow]
  have hE := (le_div_iff₀ (shapeEnergy_pos hx0)).mp h
  rw [one_mul] at hE
  exact (pi_norm_sq_le_shapeEnergy x).trans
    (hE.trans (mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)))

/-- Balanced points belong to the plateau of a sufficiently wide cutoff. -/
theorem shapeBump_eq_one {C : ℝ} {x : Arch K} (hx : x ≠ 0)
    (hbal : ∀ i j, ‖x i‖ ≤ C * ‖x j‖) :
    shapeBump (2 * (Fintype.card (InfinitePlace K) : ℝ) * C ^ 2) x = 1 := by
  refine Finset.prod_eq_one fun v _ => Real.smoothTransition.one_of_one_le ?_
  have hE : shapeEnergy x ≤ (Fintype.card (InfinitePlace K) : ℝ) * (C * ‖x v‖) ^ 2 := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖x i‖ ^ 2) ((C * ‖x v‖) ^ 2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hbal i v) 2)
    simpa only [Finset.card_univ, nsmul_eq_mul, shapeEnergy] using h
  rw [le_sub_iff_add_le, le_div_iff₀ (shapeEnergy_pos hx)]
  linarith only [hE]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Shape (Apache-2.0). -/

open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- Choose the opening so that every regular orbit meets the plateau. -/
private def shapeOpening (K : Type) [Field K] [NumberField K] : ℝ :=
  2 * (Fintype.card (InfinitePlace K) : ℝ) * (Classical.choose (balance_arch K)) ^ 2

private theorem shapeOpening_ge_one (K : Type) [Field K] [NumberField K] :
    1 ≤ shapeOpening K := by
  have hc : 1 ≤ (Fintype.card (InfinitePlace K) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (InfinitePlace K) from Fintype.card_pos)
  have hC := (Classical.choose_spec (balance_arch K)).1
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
    (one_le_pow₀ hC)

private def shapeDen (x : Arch K) : ℝ :=
  ∑' u : (𝓞 K)ˣ, shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x)

/-- Smooth partition of unity for the action of the unit group. -/
def shape (x : Arch K) : ℝ := shapeBump (shapeOpening K) x / shapeDen x

theorem shape_nonneg (x : Arch K) : 0 ≤ shape x :=
  div_nonneg (shapeBump_nonneg _ _) (tsum_nonneg (fun _ => shapeBump_nonneg _ _))

theorem shape_zero (K : Type) [Field K] [NumberField K] : shape (0 : Arch K) = 0 := by
  rw [shape, shapeBump_zero, zero_div]

theorem shape_of_zero {x : Arch K} {v : InfinitePlace K} (hv : x v = 0) : shape x = 0 := by
  rw [shape, shapeBump_of_zero _ hv, zero_div]

theorem shape_smul {r : ℝ} (hr : 0 < r) (x : Arch K) : shape (r • x) = shape x := by
  unfold shape shapeDen
  simp only [mul_smul_comm, shapeBump_smul _ hr]

theorem shape_support (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Arch K, shape x ≠ 0 → ∀ v, ‖x‖ ≤ C * ‖x v‖ := by
  refine ⟨shapeOpening K, shapeOpening_ge_one K, fun x hx =>
    shapeBump_support (shapeOpening_ge_one K) ?_⟩
  intro h
  exact hx (by rw [shape, h, zero_div])

theorem shape_eventually_zero {x : Arch K} (hx : x ≠ 0)
    {v : InfinitePlace K} (hv : x v = 0) :
    shape =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [shapeBump_eventually_zero (shapeOpening K) hx hv] with y hy
  rw [shape, hy, zero_div]

private theorem regular_ne_zero {x : Arch K} (hx : ∀ v, x v ≠ 0) : x ≠ 0 := by
  intro h
  exact hx (Classical.arbitrary _) (by rw [h]; rfl)

private theorem regular_unit_mul {x : Arch K} (hx : ∀ v, x v ≠ 0)
    (u : (𝓞 K)ˣ) (v : InfinitePlace K) : (emb (u : 𝓞 K) * x) v ≠ 0 :=
  mul_ne_zero (emb_ne_zero u.ne_zero v) (hx v)

private theorem shapeDen_unit_mul (u : (𝓞 K)ˣ) (x : Arch K) :
    shapeDen (emb (u : 𝓞 K) * x) = shapeDen x := by
  have h := (Equiv.mulRight u).tsum_eq
    (fun w : (𝓞 K)ˣ => shapeBump (shapeOpening K) (emb (w : 𝓞 K) * x))
  simpa only [Equiv.coe_mulRight, Units.val_mul, emb_mul, mul_assoc, shapeDen] using h

variable [IsTotallyComplex K]

private theorem unit_small_place (u : (𝓞 K)ˣ) :
    ∃ v, ‖emb (u : 𝓞 K) v‖ ≤ 1 := by
  have hnorm : nrm (u : 𝓞 K) = 1 := by
    rw [← absNorm_spanI, spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top]
  by_contra! h
  have hlt : (∏ _v : InfinitePlace K, (1 : ℝ)) < ∏ v, ‖emb (u : 𝓞 K) v‖ ^ 2 :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => zero_lt_one)
      (fun v _ => one_lt_pow₀ (h v) (by decide)) Finset.univ_nonempty
  simp only [Finset.prod_const_one, prod_norm_emb_sq, hnorm, Nat.cast_one, lt_self_iff_false] at hlt

/-- Only finitely many translates of the cutoff meet a neighborhood
of any given point with every component nonzero. -/
private theorem shape_local_finite {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ∃ S : Finset (𝓞 K)ˣ, ∀ᶠ y in 𝓝 x, ∀ u : (𝓞 K)ˣ, u ∉ S →
      shapeBump (shapeOpening K) (emb (u : 𝓞 K) * y) = 0 := by
  obtain ⟨v, _, hv⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  let m := ‖x v‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr (hx v))
  have hlo : ∀ᶠ y in 𝓝 x, ∀ i, m < ‖y i‖ := by
    apply eventually_all.mpr
    intro i
    have hmi : m < ‖x i‖ :=
      (half_lt_self (norm_pos_iff.mpr (hx v))).trans_le (hv i (Finset.mem_univ i))
    exact (continuous_apply i).continuousAt.norm.eventually (lt_mem_nhds hmi)
  have hhi : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  let M := shapeOpening K * (‖x‖ + 1) / m
  refine ⟨(finite_bounded_units K M).toFinset, ?_⟩
  filter_upwards [hlo, hhi] with y hy hy'
  intro u hu
  by_contra hn
  obtain ⟨w, hw⟩ := unit_small_place u
  apply hu
  rw [Set.Finite.mem_toFinset]
  intro i
  apply (le_div_iff₀ hm).mpr
  calc ‖emb (u : 𝓞 K) i‖ * m
      ≤ ‖emb (u : 𝓞 K) i‖ * ‖y i‖ := mul_le_mul_of_nonneg_left (hy i).le (norm_nonneg _)
    _ = ‖(emb (u : 𝓞 K) * y) i‖ := (norm_mul _ _).symm
    _ ≤ ‖emb (u : 𝓞 K) * y‖ := norm_le_pi_norm _ _
    _ ≤ shapeOpening K * ‖(emb (u : 𝓞 K) * y) w‖ :=
      shapeBump_support (shapeOpening_ge_one K) hn w
    _ ≤ shapeOpening K * (‖x‖ + 1) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (shapeOpening_ge_one K))
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ((norm_le_pi_norm y w).trans hy'.le)

private theorem shape_bump_summable {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    Summable (fun u : (𝓞 K)ˣ => shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x)) := by
  obtain ⟨_, h⟩ := shape_local_finite hx
  exact summable_of_ne_finset_zero h.self_of_nhds

private theorem shapeDen_ge_one {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    1 ≤ shapeDen x := by
  obtain ⟨u, hbal⟩ := (Classical.choose_spec (balance_arch K)).2 x hx
  have h := (shape_bump_summable hx).le_tsum u (fun _ _ => shapeBump_nonneg _ _)
  have heq : shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x) = 1 :=
    shapeBump_eq_one (regular_ne_zero (regular_unit_mul hx u)) hbal
  rw [heq] at h
  exact h

theorem shape_le_one (x : Arch K) : shape x ≤ 1 := by
  by_cases h : ∀ v, x v ≠ 0
  · have hd := shapeDen_ge_one h
    have hb : shapeBump (shapeOpening K) x ≤ 1 := Finset.prod_le_one₀
      (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)
    exact (div_le_one (zero_lt_one.trans_le hd)).mpr (hb.trans hd)
  push Not at h
  obtain ⟨v, hv⟩ := h
  rw [shape_of_zero hv]
  exact zero_le_one

theorem shape_hasSum_arch {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    HasSum (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * x)) 1 := by
  have h : HasSum (fun u : (𝓞 K)ˣ => shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x))
      (shapeDen x) := (shape_bump_summable hx).hasSum
  simp only [shape, shapeDen_unit_mul]
  simpa only [div_self (zero_lt_one.trans_le (shapeDen_ge_one hx)).ne'] using h.div_const (shapeDen x)

theorem shape_hasSum {z : 𝓞 K} (hz : z ≠ 0) :
    HasSum (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * emb z)) 1 :=
  shape_hasSum_arch (emb_ne_zero hz)

theorem shape_finite_arch (x : Arch K) :
    Set.Finite (Function.support (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * x))) := by
  by_cases hx : ∀ v, x v ≠ 0
  · obtain ⟨S, hS⟩ := shape_local_finite hx
    refine S.finite_toSet.subset fun u hu => ?_
    by_contra h
    change shape (emb (u : 𝓞 K) * x) ≠ 0 at hu
    exact hu (by rw [shape, hS.self_of_nhds u h, zero_div])
  push Not at hx
  obtain ⟨v, hv⟩ := hx
  refine Set.finite_empty.subset fun u hu => False.elim (hu ?_)
  exact shape_of_zero (v := v) (by rw [Pi.mul_apply, hv, mul_zero])

theorem shape_finite (z : 𝓞 K) :
    Set.Finite (Function.support (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * emb z))) :=
  shape_finite_arch (emb z)

private theorem contDiffAt_shapeDen {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ContDiffAt ℝ ∞ shapeDen x := by
  obtain ⟨S, hS⟩ := shape_local_finite hx
  have heq : shapeDen =ᶠ[𝓝 x] fun y =>
      ∑ u ∈ S, shapeBump (shapeOpening K) (emb (u : 𝓞 K) * y) := by
    filter_upwards [hS] with y hy
    exact tsum_eq_sum hy
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun u _ => ?_) heq
  exact (contDiffAt_shapeBump (shapeOpening K)
    (regular_ne_zero (regular_unit_mul hx u))).comp x (contDiffAt_const.mul contDiffAt_id)

theorem contDiffAt_shape {x : Arch K} (hx : x ≠ 0) : ContDiffAt ℝ ∞ shape x := by
  by_cases h : ∀ v, x v ≠ 0
  · exact (contDiffAt_shapeBump (shapeOpening K) hx).div (contDiffAt_shapeDen h)
      (zero_lt_one.trans_le (shapeDen_ge_one h)).ne'
  push Not at h
  obtain ⟨_, hv⟩ := h
  exact contDiffAt_const.congr_of_eventuallyEq (shape_eventually_zero hx hv)

omit [IsTotallyComplex K] in
/-- Normalization is Lipschitz at the scale of its first argument. -/
private theorem unit_directions_dist {x y : Arch K} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  let b := ‖y‖⁻¹ • y
  have hb : ‖b‖ = 1 := by
    rw [show b = ‖y‖⁻¹ • y from rfl, norm_smul_of_nonneg (inv_pos.mpr hy).le, inv_mul_cancel₀ hy.ne']
  have heq : ‖y‖ • b = y := smul_inv_smul₀ hy.ne' y
  have he : y - ‖x‖ • b = (‖y‖ - ‖x‖) • b := by rw [sub_smul, heq]
  rw [← norm_smul_of_nonneg hx.le, smul_sub, smul_inv_smul₀ hx.ne']
  calc ‖x - ‖x‖ • b‖
      ≤ ‖x - y‖ + ‖y - ‖x‖ • b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖x - y‖ + |‖x‖ - ‖y‖| := by rw [he, norm_smul, hb, mul_one, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ 2 * ‖x - y‖ := by linarith only [abs_norm_sub_norm_le x y]

/-- Uniform angular Lipschitz control, including the case of a zero second point. -/
theorem shape_lipschitz (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Arch K, 0 < ‖x‖ →
      |shape x - shape y| ≤ C * ‖x - y‖ / ‖x‖ := by
  have hl : LocallyLipschitzOn (Metric.sphere (0 : Arch K) 1) shape := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    obtain ⟨C, t, ht, hC⟩ := ((contDiffAt_shape hx0).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  refine ⟨max 1 (2 * (L : ℝ)), le_max_left _ _, fun x y hx => ?_⟩
  by_cases hy : y = 0
  · rw [hy, shape_zero K, sub_zero, sub_zero, abs_of_nonneg (shape_nonneg _), mul_div_cancel_right₀ _ hx.ne']
    exact (shape_le_one x).trans (le_max_left _ _)
  have hy' := norm_pos_iff.mpr hy
  have hunit (z : Arch K) (hz : 0 < ‖z‖) : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Arch K) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (inv_pos.mpr hz).le,
      inv_mul_cancel₀ hz.ne']
  have h := hL.dist_le_mul _ (hunit x hx) _ (hunit y hy')
  rw [Real.dist_eq, shape_smul (inv_pos.mpr hx), shape_smul (inv_pos.mpr hy'), dist_eq_norm_sub] at h
  rw [le_div_iff₀ hx]
  calc |shape x - shape y| * ‖x‖
      ≤ (L : ℝ) * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ * ‖x‖ := mul_le_mul_of_nonneg_right h hx.le
    _ = (L : ℝ) * (‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) := by ring
    _ ≤ (L : ℝ) * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left (unit_directions_dist hx hy') L.2
    _ = 2 * (L : ℝ) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticeDefs (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def tri (N n : ℕ) : ℝ := max 0 (1 - (n : ℝ) / N)

def smCount (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ :=
  ∑ I ∈ idealBall K N, (tri N (Ideal.absNorm I) : ℂ) * ξ I

def smRatio (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ := smCount ξ N / (N : ℂ)

def SmError (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) (b : ℂ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ‖smCount ξ N - (N : ℂ) * b‖ ≤ D * (N : ℝ) ^ (1-δ)

def DilationBound (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  ∀ N k : ℕ, 1 ≤ N → 1 ≤ k →
    ‖smCount ξ (k ^ deg K * N) - (k : ℂ) ^ deg K * smCount ξ N‖ ≤
      (k : ℝ) ^ deg K * D * (N : ℝ) ^ (1-δ)

structure GoodMode (ψ : Arch K → ℂ) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  norm : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖ψ x‖ = 1
  mul : ∀ {x y : Arch K}, (∀ v, x v ≠ 0) → (∀ v, y v ≠ 0) → ψ (x*y) = ψ x * ψ y
  scale : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → ψ (r • x) = ψ x
  lip : ∀ (x y : Arch K) (r : ℝ), 0 < r → (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
    ‖ψ x - ψ y‖ ≤ L * ‖x-y‖ / r

def smWeight (ψ : Arch K → ℂ) (N : ℕ) (x : 𝓞 K) : ℂ :=
  (tri N (nrm x) : ℂ) * (shape (emb x) : ℂ) * ψ (emb x)

lemma tri_nonneg (N n : ℕ) : 0 ≤ tri N n := le_max_left _ _

lemma tri_le_one (N n : ℕ) : tri N n ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tri_of_le {N n : ℕ} (hn : n ≤ N) : tri N n = 1 - (n : ℝ) / N := by
  rcases eq_or_ne N 0 with rfl|hN
  · simp [tri]
  exact max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast hn)))

lemma tri_of_lt {N n : ℕ} (hN : 0 < N) (hn : N < n) : tri N n = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast hn.le)))

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWDefs (Apache-2.0). -/

/- Uniform bounds for the finite real characters and the remaining infinite modes. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

def RayBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (M : ℕ) : Prop :=
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d, χ ≠ 1 → χ ^ 2 = 1 →
    ∀ ξ : Ideal (𝓞 K) →*₀ ℂ,
      (∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z) →
      DirBound ξ δ (C * (nrm d : ℝ) ^ M)

def ModeSquare {K : Type} [Field K] [NumberField K]
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  (∃ ξ₂ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ₂ I‖ ≤ 1) ∧
    (∀ I, ξ₂ I = ξ I ^ 2) ∧ DirBound ξ₂ δ D) ∨
  (∃ d : 𝓞 K, d ≠ 0 ∧ (nrm d : ℝ) ≤ D ∧
    ∃ χ : QChar d, χ ≠ 1 ∧ χ ^ 2 = 1 ∧
      ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)

def SWEstimate (K : Type) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ D : ℝ, 1 ≤ D → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ,
        (∀ I, ‖ξ I‖ ≤ 1) → DirBound ξ δ D → ModeSquare ξ δ D →
          ‖∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I‖ ≤ C * D * X / (Real.log X) ^ B

def SWPrincipalEstimate (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ d : 𝓞 K, d ≠ 0 → ∀ ξ : Ideal (𝓞 K) → ℂ,
        (∀ I, I ≠ 0 → ξ I = if IsCoprime I (spanI d) then 1 else 0) →
          ‖(∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - (X : ℂ)‖ ≤
            C * nrm d * X / (Real.log X) ^ B

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticePlan (Apache-2.0). -/

open NumberField
noncomputable section
namespace CMGold

def GridBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
  ∀ {a t : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
    (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r) → ht t ≤ H*r →
  ∀ N : ℕ, 1 ≤ N →
    (∑ᶠ y : 𝓞 K, ‖smWeight ψ (nrm a * N) (a*y+t) - smWeight ψ (nrm a * N) (a*y)‖) ≤
      C * L * H ^ k * (N:ℝ)^(1-δ)

def TrivialMode {K : Type} [Field K] [NumberField K] (ψ : Arch K → ℂ) : Prop :=
  ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ x = 1

def SmoothLatticeBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  SmError (idealOne K) δ C ((dedekindZeta_residue K : ℂ) / 2) ∧
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    χ ≠ 1 ∨ ¬ TrivialMode ψ → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) →
      SmError ξ δ (C * L * (nrm d : ℝ) ^ k) 0

def LatticeBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → |((idealBall K N).card:ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤
    C * (N:ℝ)^(1-δ)) ∧
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    χ ≠ 1 ∨ ¬ TrivialMode ψ → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) →
      DirBound ξ δ (C * L * (nrm d : ℝ) ^ k)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CharIdeal (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K]

lemma isCoprime_spanI_iff (x d : 𝓞 K) : IsCoprime (spanI x) (spanI d) ↔ IsCoprime x d :=
  Ideal.isCoprime_span_singleton_iff x d

variable [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

/-- A finite character multiplied by a compatible archimedean character
is a multiplicative function on ideals. Only the nonzero coordinates of
archimedean points are used. -/
theorem exists_charIdeal {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (ψ : Arch K → ℂ)
    (hnorm : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖ψ x‖ = 1)
    (hmul : ∀ {x y : Arch K}, (∀ v, x v ≠ 0) → (∀ v, y v ≠ 0) → ψ (x*y) = ψ x * ψ y)
    (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1) :
    ∃ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) ∧
      ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x) := by
  let f : 𝓞 K → ℂ := fun x => qCharEval χ x * ψ (emb x)
  have hfmul {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) : f (x*y) = f x * f y := by
    dsimp only [f]
    rw [qCharEval_mul, emb_mul, hmul (emb_ne_zero hx) (emb_ne_zero hy), mul_mul_mul_comm]
  let g : Ideal (𝓞 K) → ℂ := fun I => if I = 0 then 0 else f (gen I)
  have hdesc (x : 𝓞 K) (hx : x ≠ 0) : g (spanI x) = f x := by
    have hs := mt spanI_eq_zero.mp hx
    have hgen := gen_ne_zero hs
    obtain ⟨u, hu'⟩ := gen_span x
    have hfu : f (u : 𝓞 K) = 1 := hu u
    have h := hfmul hgen u.ne_zero
    rw [hu', hfu, mul_one] at h
    exact (ite_eq_right hs).trans h.symm
  have hg0 : g 0 = 0 := ite_eq_left rfl
  have hg1 : g 1 = 1 := by
    have hs : spanI (1 : 𝓞 K) = 1 := by simp [spanI]
    rw [← hs, hdesc 1 one_ne_zero]
    exact hu 1
  have hgmul (I J : Ideal (𝓞 K)) : g (I * J) = g I * g J := by
    by_cases hi : I = 0
    · rw [hi, zero_mul, hg0, zero_mul]
    by_cases hj : J = 0
    · rw [hj, mul_zero, hg0, mul_zero]
    have hx := gen_ne_zero hi
    have hy := gen_ne_zero hj
    rw [← spanI_gen I, ← spanI_gen J, ← spanI_mul, hdesc _ (mul_ne_zero hx hy),
      hfmul hx hy, hdesc _ hx, hdesc _ hy]
  let ξ : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := g, map_zero' := hg0, map_one' := hg1, map_mul' := hgmul }
  refine ⟨ξ, ?_, hdesc⟩
  intro I
  change ‖g I‖ ≤ 1
  by_cases hi : I = 0
  · rw [hi, hg0, norm_zero]
    exact zero_le_one
  have hx := gen_ne_zero hi
  rw [← spanI_gen I, hdesc _ hx]
  dsimp only [f]
  rw [norm_mul, hnorm _ (emb_ne_zero hx), mul_one]
  exact norm_qCharEval_le_one hd χ _

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchDensity (Apache-2.0). -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable [IsTotallyComplex K]

lemma round_arch_bound (x : Arch K) :
    ∃ z : 𝓞 K, ‖emb z - x‖ ≤ ‖(archFw K).toContinuousLinearMap‖ := by
  let v := archInv K x
  let y (i : Idx K) := ⌊v i⌋
  let z := (RingOfIntegers.basis K).equivFun.symm y
  have hcoord (i : Idx K) : coord z i = y i := by
    change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm y) i = _
    rw [LinearEquiv.apply_symm_apply]
  have he : emb z - x = archFw K ((fun i => (y i : ℝ)) - v) := by
    rw [map_sub,show archFw K v = x from archFw_archInv x,←archFw_coord z]
    simp only [hcoord]
  have hnorm : ‖(fun i => (y i : ℝ)) - v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    change -1 ≤ (⌊v i⌋ : ℝ) - v i ∧ (⌊v i⌋ : ℝ) - v i ≤ 1
    exact ⟨by linarith [Int.lt_floor_add_one (v i)],by linarith [Int.floor_le (v i)]⟩
  refine ⟨z,?_⟩
  rw [he]
  exact ((archFw K).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hnorm)

lemma arch_approx_scale (x : Arch K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : 𝓞 K) (r : ℝ), 0 < r ∧ ‖r • emb z - x‖ < ε := by
  let t := (‖(archFw K).toContinuousLinearMap‖ + 1)/ε
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨z,hz⟩ := round_arch_bound (t • x)
  refine ⟨z,t⁻¹,inv_pos.mpr ht,?_⟩
  rw [show t⁻¹ • emb z - x = t⁻¹ • (emb z - t • x) by
    rw [smul_sub,inv_smul_smul₀ ht.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
    inv_mul_lt_iff₀ ht]
  unfold t
  rw [div_mul_cancel₀ _ hε.ne']
  linarith

lemma exists_nontrivial_emb {ψ : Arch K → ℂ}
    (hscale : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → ψ (r • x) = ψ x)
    (hcont : ∀ x, (∀ v, x v ≠ 0) → ContinuousAt ψ x)
    (hnt : ∃ x, (∀ v, x v ≠ 0) ∧ ψ x ≠ 1) :
    ∃ β : 𝓞 K, β ≠ 0 ∧ ψ (emb β) ≠ 1 := by
  obtain ⟨x,hx,hψ⟩ := hnt
  have hne : x ≠ 0 := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    intro h
    exact hx v (congrFun h v)
  obtain ⟨δ,hδ,hclose⟩ := (Metric.continuousAt_iff.mp (hcont x hx))
    (dist 1 (ψ x)) (dist_pos.mpr hψ.symm)
  obtain ⟨β,r,hr,hb⟩ := arch_approx_scale x (lt_min hδ (norm_pos_iff.mpr hne))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  have hβ : β ≠ 0 := by
    rintro rfl
    simp at hb₂
  refine ⟨β,hβ,?_⟩
  intro h
  rw [←dist_eq_norm] at hb₁
  have hc := hclose hb₁
  rw [hscale (emb β) (emb_ne_zero hβ) r hr,h] at hc
  exact lt_irrefl _ hc

omit [IsTotallyComplex K] in
lemma arch_sq_eq_one_implies_one {ψ : Arch K → ℂ}
    (hmul : ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ (x*x) = ψ x * ψ x)
    (hsq : ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ x ^ 2 = 1) :
    ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ x = 1 := by
  intro x hx
  choose y hy using (fun v => IsAlgClosed.exists_pow_nat_eq (x v) (by decide : 0 < 2))
  have hne : ∀ v, y v ≠ 0 := by
    intro v hv
    exact hx v (by rw [←hy v,hv]; norm_num)
  have hh : x = y * y := funext (fun v => by rw [←hy v,sq]; rfl)
  rw [hh,hmul y hne,←sq,hsq y hne]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ModeTransfer (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


lemma GoodMode.enlarge {ψ : Arch K → ℂ} {L L' : ℝ} (hψ : GoodMode ψ L)
    (h : L ≤ L') : GoodMode ψ L' where
  one_le := hψ.one_le.trans h
  norm := hψ.norm
  mul := hψ.mul
  scale := hψ.scale
  lip x y r hr hx hy := (hψ.lip x y r hr hx hy).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) hr.le)

lemma GoodMode.square {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L) :
    GoodMode (fun x => ψ x ^ 2) (2*L) where
  one_le := by linarith [hψ.one_le]
  norm x hx := by rw [norm_pow,hψ.norm x hx,one_pow]
  mul hx hy := by rw [hψ.mul hx hy,mul_pow]
  scale x hx r hr := by rw [hψ.scale x hx r hr]
  lip x y r hr hx hy := by
    have hx' : ∀ v, x v ≠ 0 := fun v => norm_pos_iff.mp (hr.trans_le (hx v))
    have hy' : ∀ v, y v ≠ 0 := fun v => norm_pos_iff.mp (hr.trans_le (hy v))
    rw [sq_sub_sq,norm_mul]
    calc
      _ ≤ (‖ψ x‖ + ‖ψ y‖) * ‖ψ x - ψ y‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = 2 * ‖ψ x - ψ y‖ := by rw [hψ.norm x hx',hψ.norm y hy',one_add_one_eq_two]
      _ ≤ 2 * (L * ‖x-y‖ / r) := mul_le_mul_of_nonneg_left (hψ.lip x y r hr hx hy) (by norm_num)
      _ = _ := by ring

/-- The square of a nontrivial archimedean mode is nontrivial,
because every regular point has a regular coordinatewise square root. -/
lemma GoodMode.square_nontrivial {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (h : ¬ TrivialMode ψ) : ¬ TrivialMode (fun x => ψ x ^ 2) :=
  fun hsq => h (arch_sq_eq_one_implies_one (fun _ hx => hψ.mul hx hx) hsq)

lemma charIdeal_gen [IsPrincipalIdealRing (𝓞 K)] {d : 𝓞 K} {χ : QChar d}
    {ψ : Arch K → ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (heval : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x))
    {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    ξ I = qCharEval χ (gen I) * ψ (emb (gen I)) := by
  have h := heval _ (gen_ne_zero hI)
  rw [spanI_gen] at h
  exact h

private lemma transfer_mode_square {δ C : ℝ} {k : ℕ}
    (hl : LatticeBound K δ C k) {d : 𝓞 K} (hd : d ≠ 0)
    {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hnt : χ ≠ 1 ∨ ¬ TrivialMode ψ)
    (hD : (nrm d : ℝ) ≤ C * (2*L) * (nrm d : ℝ)^k)
    (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (heval : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) :
    ModeSquare ξ δ (C * (2*L) * (nrm d : ℝ)^k) := by
  by_cases hsq : χ ^ 2 ≠ 1 ∨ ¬ TrivialMode ψ
  · let ξ₂ : Ideal (𝓞 K) →*₀ ℂ :=
      { toFun := fun I => ξ I ^ 2
        map_zero' := by rw [map_zero]; norm_num
        map_one' := by rw [map_one,one_pow]
        map_mul' := fun I J => by rw [map_mul,mul_pow] }
    have hξ₂ (I) : ‖ξ₂ I‖ ≤ 1 := by
      change ‖ξ I ^ 2‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hξ I)
    have hnt₂ : χ ^ 2 ≠ 1 ∨ ¬ TrivialMode (fun x => ψ x ^ 2) :=
      hsq.imp_right hψ.square_nontrivial
    refine Or.inl ⟨ξ₂,hξ₂,fun _ => rfl,hl.2 hd hψ.square hnt₂ ξ₂ hξ₂ ?_⟩
    intro x hx
    change ξ (spanI x) ^ 2 = qCharEval (χ^2) x * ψ (emb x) ^ 2
    rw [heval x hx,mul_pow,qCharEval,qCharEval,MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
  · push Not at hsq
    obtain ⟨hsqχ,htriv⟩ := hsq
    refine Or.inr ⟨d,hd,hD,χ,hnt.resolve_right (not_not.mpr htriv),hsqχ,?_⟩
    intro x hx
    rw [heval x hx,htriv (emb x) (emb_ne_zero hx),mul_one]

theorem mode_transfer (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hl : LatticeBound K δ C k) (hsw : SWEstimate K δ)
    (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d)
      {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1) →
      χ ≠ 1 ∨ ¬ TrivialMode ψ →
      ∀ N : ℕ, 2 ≤ N →
        ‖∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval χ (gen I) * ψ (emb (gen I))‖ ≤
          D * L * (nrm d : ℝ)^k * N / (Real.log N)^B := by
  obtain ⟨A,hA,hprime⟩ := hsw B hB
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let D := 1 + δ + A * (2*C)
  have hD : 1 ≤ D := by unfold D; linarith [mul_pos hA (show 0 < 2*C by positivity)]
  refine ⟨D,hD,?_⟩
  intro d hd χ ψ L hψ hu hnt N hN
  have hnorm : (1 : ℝ) ≤ nrm d := by
    exact_mod_cast (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd))
  have hL : 1 ≤ L := hψ.one_le
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hcap : (nrm d : ℝ) ≤ C * (2*L) * (nrm d : ℝ)^k := by
    apply (le_self_pow₀ hnorm (show k ≠ 0 by omega)).trans
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hC (by linarith))
  obtain ⟨ξ,hξ,heval⟩ := exists_charIdeal hd χ ψ hψ.norm hψ.mul hu
  have hb := hl.2 hd (hψ.enlarge (show L ≤ 2*L by linarith)) hnt ξ hξ heval
  have hsq := transfer_mode_square hl hd hψ hnt hcap ξ hξ heval
  have hsum : (∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval χ (gen I) * ψ (emb (gen I))) =
      ∑ I ∈ idealBall K N, (vm I : ℂ) * ξ I := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [charIdeal_gen heval (mem_idealBall.mp hI).1,mul_assoc]
  rw [hsum]
  apply (hprime N hN _ (hnorm.trans hcap) ξ hξ hb hsq).trans
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmain : A * (2*C) ≤ D := le_add_of_nonneg_left (by positivity)
  rw [show A * (C * (2*L) * (nrm d : ℝ)^k) = A * (2*C) * L * (nrm d : ℝ)^k by ring]
  gcongr

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ModePNT (Apache-2.0). -/

/- Compare the prime and lattice sums in each compatible mode. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

private theorem pnt_power_le {δ : ℝ} (hδ : 0 < δ) (B : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ (1 - δ) ≤ (B.factorial / δ ^ B) * N / Real.log N ^ B := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hfac : (0 : ℝ) < B.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := Real.pow_div_factorial_le_exp (Real.log N * δ) (by positivity) B
  rw [← Real.rpow_def_of_pos hx, mul_pow, div_le_iff₀ hfac] at h
  have hp : (Real.log N) ^ B ≤ (B.factorial / δ ^ B) * (N : ℝ) ^ δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (B.factorial : ℝ)]
    exact h
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (N : ℝ) ^ (1 - δ) * (B.factorial / δ ^ B * (N : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = B.factorial / δ ^ B * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

private theorem pnt_error_le {δ : ℝ} (hδ : 0 < δ) (B : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {A E L d : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (hL : 0 ≤ L) (hd : 1 ≤ d) :
    A * L * d * N / Real.log N ^ (B + 1) + E * L * (N : ℝ) ^ (1 - δ) ≤
      (A / Real.log 2 + E * (B.factorial / δ ^ B)) * L * d * N / Real.log N ^ B := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  have hlogN := hlog₂.trans_le hlog
  have hd₀ := zero_le_one.trans hd
  have h₁ : A * L * d * N / Real.log N ^ (B + 1) ≤
      A / Real.log 2 * L * d * N / Real.log N ^ B := by
    rw [pow_succ]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlog (pow_nonneg hlogN.le B))).trans_eq ?_
    ring
  have h₂ : E * L * (N : ℝ) ^ (1 - δ) ≤
      E * (B.factorial / δ ^ B) * L * d * N / Real.log N ^ B := by
    have he := mul_le_mul (le_mul_of_one_le_right (by positivity : 0 ≤ E * L) hd)
      (pnt_power_le hδ B hN) (by positivity) (by positivity)
    exact he.trans_eq (by ring)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

private def modeMain {d : 𝓞 K} (χ : QChar d) (ψ : Arch K → ℂ) (N : ℕ) : ℂ :=
  if χ = 1 ∧ TrivialMode ψ then N else 0

/-- For the untwisted comparison sum the angular character descends
at level one. Thus there is no coprimality restriction on this sum. -/
private theorem angular_sum_le {δ C : ℝ} {k : ℕ} (hl : LatticeBound K δ C k)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hu : ∀ u : (𝓞 K)ˣ, ψ (emb (u : 𝓞 K)) = 1) (hn : ¬TrivialMode ψ)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ I ∈ idealBall K N, ψ (emb (gen I))‖ ≤ C * L * (N : ℝ) ^ (1 - δ) := by
  have hq (x : 𝓞 K) : qCharEval (1 : QChar (1 : 𝓞 K)) x = 1 := by
    rw [qCharEval_one_apply, ite_eq_left isCoprime_one_right]
  obtain ⟨ξ, hξ, hrep⟩ := exists_charIdeal (d := (1 : 𝓞 K)) one_ne_zero 1 ψ hψ.norm hψ.mul
    (fun u => by rw [hq, one_mul, hu])
  have h := hl.2 (d := (1 : 𝓞 K)) one_ne_zero (χ := 1) hψ (Or.inr hn) ξ hξ hrep N hN
  have hsum : (∑ I ∈ idealBall K N, ψ (emb (gen I))) = ∑ I ∈ idealBall K N, ξ I := by
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [charIdeal_gen hrep (mem_idealBall.mp hI).1, hq, one_mul]
  rw [hsum]
  simpa only [show nrm (1 : 𝓞 K) = 1 by simp [nrm], Nat.cast_one, one_pow, mul_one] using h

private theorem mode_lattice_error {δ C : ℝ} {k : ℕ} (hC : 1 ≤ C)
    (hl : LatticeBound K δ C k) {d : 𝓞 K} (χ : QChar d)
    {ψ : Arch K → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    (hu : ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑ I ∈ idealBall K N, (if χ = 1 then (((dedekindZeta_residue K)⁻¹ : ℝ) : ℂ) else 0) *
        ψ (emb (gen I))) - modeMain χ ψ N‖ ≤
      (dedekindZeta_residue K)⁻¹ * C * L * (N : ℝ) ^ (1 - δ) := by
  have hr := dedekindZeta_residue_pos K
  have hC₀ := zero_le_one.trans hC
  have hL₀ := zero_le_one.trans hψ.one_le
  by_cases hc : χ = 1
  · subst χ
    simp only [modeMain, ite_true, true_and, ← Finset.mul_sum]
    by_cases hm : TrivialMode ψ
    · rw [ite_eq_left hm]
      have he : (∑ I ∈ idealBall K N, ψ (emb (gen I))) = (((idealBall K N).card : ℝ) : ℂ) := by
        calc
          _ = ∑ _ ∈ idealBall K N, (1 : ℂ) := Finset.sum_congr rfl fun I hI =>
            hm _ (emb_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1))
          _ = _ := by simp
      have heq : ((dedekindZeta_residue K)⁻¹ : ℝ) * (((idealBall K N).card : ℝ) : ℂ) - (N : ℂ) =
          (((dedekindZeta_residue K)⁻¹ * (((idealBall K N).card : ℝ) - N * dedekindZeta_residue K)
            : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast N,
          mul_sub, mul_left_comm _ (N : ℂ), ← Complex.ofReal_mul _ (dedekindZeta_residue K), inv_mul_cancel₀ hr.ne',
          Complex.ofReal_one, mul_one]
      rw [he, heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      have h := mul_le_mul_of_nonneg_left (hl.1 N hN) (inv_pos.mpr hr).le
      rw [← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hψ.one_le) (by positivity))
    · have hunit (u : (𝓞 K)ˣ) : ψ (emb (u : 𝓞 K)) = 1 := by
        have h := hu u
        rwa [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d u), one_mul] at h
      rw [ite_eq_right hm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_mul_of_nonneg_left (angular_sum_le hl hψ hunit hm hN)
        (inv_pos.mpr hr).le).trans_eq (by ring)
  · simp only [modeMain, hc, false_and, ite_false, zero_mul,
      Finset.sum_const_zero, sub_zero, norm_zero]
    positivity

/-- Uniform prime estimate with the main term present precisely when
both the finite character and the archimedean mode are trivial. -/
private theorem mode_prime_error (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hl : LatticeBound K δ C k) (hsw : SWEstimate K δ)
    (hswp : SWPrincipalEstimate K) (B : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d)
      {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      (∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * ψ (emb (u : 𝓞 K)) = 1) →
      ∀ N : ℕ, 2 ≤ N →
        ‖(∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval χ (gen I) * ψ (emb (gen I))) -
          modeMain χ ψ N‖ ≤ D * L * (nrm d : ℝ)^k * N / (Real.log N)^(B + 1) := by
  obtain ⟨D, hD, hnon⟩ := mode_transfer K hδ hC hk hl hsw ((B + 1 : ℕ) : ℝ) (by positivity)
  obtain ⟨E, hE, hprin⟩ := hswp ((B + 1 : ℕ) : ℝ) (by positivity)
  refine ⟨max D E, hD.trans (le_max_left _ _), ?_⟩
  intro d hd χ ψ L hψ hu N hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL : 1 ≤ L := hψ.one_le
  have hL' := zero_lt_one.trans_le hL
  by_cases hc : χ = 1 ∧ TrivialMode ψ
  · rw [modeMain, ite_eq_left hc]
    obtain ⟨rfl, ht⟩ := hc
    have he : (∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval (1 : QChar d) (gen I) *
        ψ (emb (gen I))) = ∑ I ∈ idealBall K N, (vm I : ℂ) * qCharEval (1 : QChar d) (gen I) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [ht _ (emb_ne_zero (gen_ne_zero (mem_idealBall.mp hI).1)), mul_one]
    rw [he]
    have hcop (I : Ideal (𝓞 K)) (_ : I ≠ 0) :
        qCharEval (1 : QChar d) (gen I) = if IsCoprime I (spanI d) then 1 else 0 := by
      rw [qCharEval_one_apply, ← isCoprime_spanI_iff, spanI_gen]
    have h := hprin N hN d hd (fun I => qCharEval (1 : QChar d) (gen I)) hcop
    rw [Real.rpow_natCast] at h
    have hd' : (1 : ℝ) ≤ nrm d := by
      exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
    have hd₁ := le_self_pow₀ hd' (show k ≠ 0 by omega)
    have hE₁ : E ≤ max D E * L :=
      (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hL)
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hE₁ hd₁ (Nat.cast_nonneg _) (by positivity))
        (Nat.cast_nonneg _)) (by positivity))
  · rw [modeMain, ite_eq_right hc, sub_zero]
    have h := hnon hd χ hψ hu (not_and_or.mp hc) N hN
    rw [Real.rpow_natCast] at h
    exact h.trans (by gcongr; exact le_max_left _ _)

/-- For each compatible mode, the prime sum and the lattice comparison
have the same main term. Only one extra power in the frequency and
modulus bound is needed to account for the Lipschitz constant. -/
theorem mode_pnt (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] {δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hl : LatticeBound K δ C k) (hsw : SWEstimate K δ)
    (hswp : SWPrincipalEstimate K) :
    ModeEstimate K (dedekindZeta_residue K)⁻¹ := by
  obtain ⟨R, hR, hLip⟩ := mode_lipschitz K
  have hR₀ := zero_lt_one.trans_le hR
  have hr := dedekindZeta_residue_pos K
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨k + 1, fun B => ?_⟩
  obtain ⟨D, hD, hprime⟩ := mode_prime_error K hδ hC hk hl hsw hswp B
  have hD₀ := zero_lt_one.trans_le hD
  let E := (dedekindZeta_residue K)⁻¹ * C
  let T := D / Real.log 2 + E * (B.factorial / δ ^ B)
  have hE : 0 < E := by unfold E; positivity
  have hT : 0 < T := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold T
    positivity
  refine ⟨T * R, mul_pos hT hR₀, ?_⟩
  intro d hd χ m hu N hN
  let M := ‖fun i => (m i : ℝ)‖
  let L := R * (M + 1)
  have hM : 0 ≤ M := norm_nonneg _
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hR (by linarith only [hM])
  have hψ : GoodMode (mode χ m) L :=
    ⟨hL, fun x _ => mode_norm χ m x, fun {_ _} => mode_mul χ m,
      fun _ hx _ hr => mode_scale χ m hx hr, hLip χ m⟩
  have hd₁ : (1 : ℝ) ≤ nrm d := by
    exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  have hbound := pnt_error_le hδ B hN hD₀.le hE.le (zero_le_one.trans hL)
    (one_le_pow₀ (n := k) hd₁)
  have hp := hprime hd χ hψ hu N hN
  have hv := mode_lattice_error hC hl χ hψ hu (by omega : 1 ≤ N)
  have hc := (norm_sub_le _ _).trans (add_le_add hp hv)
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib] at hc
  have H :
      ‖∑ I ∈ idealBall K N, boxCross (dedekindZeta_residue K)⁻¹ χ I *
        mode χ m (emb (gen I))‖ ≤ T * L * (nrm d : ℝ) ^ k * N / Real.log N ^ B := by
    simp only [boxCross, sub_mul]
    exact hc.trans hbound
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpol : (M + 1) * (nrm d : ℝ) ^ k ≤ ((nrm d : ℝ) + M + 2) ^ (k + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by linarith only [hd₁])
      (pow_le_pow_left₀ (by positivity) (by linarith only [hM]) k) (by positivity) (by positivity)
  have hcoeff : T * L * (nrm d : ℝ) ^ k ≤ T * R * ((nrm d : ℝ) + M + 2) ^ (k + 1) := by
    rw [show T * L * (nrm d : ℝ) ^ k = T * R * ((M + 1) * (nrm d : ℝ) ^ k) by unfold L; ring]
    exact mul_le_mul_of_nonneg_left hpol (by positivity)
  exact H.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) (by positivity))

end CMGold
end

end
