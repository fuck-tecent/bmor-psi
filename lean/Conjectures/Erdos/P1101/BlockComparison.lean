import Mathlib
import Conjectures.Erdos.P1101.BlockLattice

noncomputable section
open scoped Classical

namespace Conjectures.Erdos.P1101

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Q U A C : Finset ℕ} {P m x y p n r : ℕ} {G : DigitGrid U P V} {G' : DigitGrid U P W}
    {a₀ a₁ a b t R0 X Y : ℝ}

def gainVal (m : ℕ) (L : Grid V) : ℝ := -Real.log (d_min L) / Real.log (m : ℝ)

def rowMargin (m : ℕ) (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) : ℝ :=
  gainVal m (freeGrid G A) - gainVal m (freeGrid G (A.erase y))

def deltaCharge (m : ℕ) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) : ℝ :=
  gainVal m (freeGrid G A) + gainVal m (freeGrid G ((A.erase x).erase y)) -
    gainVal m (freeGrid G (A.erase y)) - gainVal m (freeGrid G (A.erase x))

theorem comparison_base (hm : 2 ≤ m) : (1 : ℝ) < m := by exact_mod_cast hm

theorem rowBase_le (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :
    rowBase G A y ≤ freeGrid G A := freeGrid_mono G (Finset.erase_subset _ _)

theorem rowMargin_logb (m : ℕ) (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :
    rowMargin m G A y = Real.logb m (d_min (rowBase G A y) / d_min (freeGrid G A)) := by
  rw [Real.logb_div (grid_min_bounds (rowBase_finite G A y)).1.ne'
    (grid_min_bounds (freeGrid_locallyFinite G A)).1.ne']
  unfold rowMargin gainVal Real.logb rowBase
  ring

theorem rowMargin_nonneg (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :
    0 ≤ rowMargin m G A y := by
  have hfin := freeGrid_locallyFinite G A
  rw [rowMargin_logb]
  exact Real.logb_nonneg (comparison_base hm) ((one_le_div (grid_min_bounds hfin).1).mpr
    (grid_min_antitone hfin (rowBase_le G A y)))

theorem rowMargin_le_log (hm : 2 ≤ m) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hp : Nat.Coprime y P) (hA : A ⊆ U \ G.retained) (hy : y ∈ A) (hpos : 0 < y) :
    rowMargin m G A y ≤ Real.log (y : ℝ) / Real.log (m : ℝ) := by
  have hfin := rowBase_finite G A y
  have hlow := (grid_min_bounds (freeGrid_locallyFinite G A)).1
  rw [rowMargin_logb]
  apply Real.logb_le_logb_of_le (comparison_base hm) (div_pos (grid_min_bounds hfin).1 hlow)
  rw [div_le_iff₀ hlow, row_fraction hpair hp hA hy hpos]
  exact (fraction_min_bounds hfin (axisVec_mem G _) hpos).2

theorem rowMargin_le_K {K : ℕ} (hm : 2 ≤ m) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hp : Nat.Coprime y P) (hA : A ⊆ U \ G.retained) (hy : y ∈ A) (hpos : 0 < y)
    (hK : (y : ℝ) ≤ (m : ℝ) ^ K) : rowMargin m G A y ≤ (K : ℝ) := by
  have hbase := comparison_base hm
  refine (rowMargin_le_log hm hpair hp hA hy hpos).trans ?_
  have hle := Real.logb_le_logb_of_le hbase (Nat.cast_pos.mpr hpos) hK
  rw [Real.logb_pow, Real.logb_self_eq_one hbase, mul_one] at hle
  exact hle

theorem deltaCharge_eq_sub_margin (m : ℕ) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) :
    deltaCharge m G A x y = rowMargin m G A x - rowMargin m G (A.erase y) x := by
  unfold deltaCharge rowMargin
  rw [Finset.erase_right_comm]
  ring

theorem deltaCharge_symm (m : ℕ) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) :
    deltaCharge m G A x y = deltaCharge m G A y x := by
  unfold deltaCharge
  rw [Finset.erase_right_comm]
  ring

theorem rowBase_inter (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) :
    rowBase G A y ⊓ rowBase G A x = rowBase G (A.erase x) y := by
  have heq : A.erase y ∩ A.erase x = (A.erase x).erase y := by ext digit; grind
  rw [rowBase, rowBase, freeGrid_inter _ _ _ hpair, heq]
  rfl

theorem deltaCharge_logb (m : ℕ) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) :
    deltaCharge m G A x y = Real.logb m ((d_min (rowBase G A y) * d_min (rowBase G A x)) /
      (d_min (freeGrid G A) * d_min (rowBase G (A.erase x) y))) := by
  have hfirst := (grid_min_bounds (rowBase_finite G A y)).1
  have hsecond := (grid_min_bounds (rowBase_finite G A x)).1
  have hfull := (grid_min_bounds (freeGrid_locallyFinite G A)).1
  have hinter := (grid_min_bounds (rowBase_finite G (A.erase x) y)).1
  rw [Real.logb_div (mul_pos hfirst hsecond).ne' (mul_pos hfull hinter).ne',
    Real.logb_mul hfirst.ne' hsecond.ne', Real.logb_mul hfull.ne' hinter.ne']
  unfold deltaCharge gainVal Real.logb rowBase
  ring

theorem deltaCharge_nonneg (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) : 0 ≤ deltaCharge m G A x y := by
  have hfin := freeGrid_locallyFinite G A
  have hpos := mul_pos (grid_min_bounds hfin).1 (grid_min_bounds (rowBase_finite G (A.erase x) y)).1
  rw [deltaCharge_logb]
  apply Real.logb_nonneg (comparison_base hm)
  rw [one_le_div hpos, ← rowBase_inter G A x y hpair]
  exact grid_min_diamond hfin (rowBase_le G A y) (rowBase_le G A x)

def deltaPower (m : ℕ) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) : ℝ :=
  (m : ℝ) ^ deltaCharge m G A x y

def deltaPlus (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) : Grid V :=
  bottomSlice (rowBase G A y) ⊔ bottomSlice (rowBase G A x)

def deltaMinus (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) : Grid V :=
  bottomSlice (rowBase G A y) ⊓ bottomSlice (rowBase G A x)

def deltaIndex (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) : ℕ :=
  gridIndex (deltaPlus G A x y) (insideSat (freeGrid G A) (deltaPlus G A x y))

theorem deltaPower_one_le (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) : 1 ≤ deltaPower m G A x y :=
  Real.one_le_rpow (comparison_base hm).le (deltaCharge_nonneg hm G A x y hpair)

theorem deltaPower_volume (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) :
    deltaPower m G A x y * (d_min (freeGrid G A) * d_min (rowBase G (A.erase x) y)) =
      covol (bottomSlice (rowBase G A y)) * covol (bottomSlice (rowBase G A x)) := by
  have hbase := comparison_base hm
  have htop := mul_pos (grid_min_bounds (rowBase_finite G A y)).1 (grid_min_bounds (rowBase_finite G A x)).1
  have hbot := mul_pos (grid_min_bounds (freeGrid_locallyFinite G A)).1
    (grid_min_bounds (rowBase_finite G (A.erase x) y)).1
  rw [deltaPower, deltaCharge_logb, Real.rpow_logb (zero_lt_one.trans hbase) hbase.ne'
    (div_pos htop hbot), div_mul_cancel₀ _ hbot.ne', (grid_min (rowBase_finite G A y)).2.1,
    (grid_min (rowBase_finite G A x)).2.1]

theorem rowBottom_le (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :
    bottomSlice (rowBase G A y) ≤ freeGrid G A :=
  (grid_min (rowBase_finite G A y)).1.trans (rowBase_le G A y)

theorem deltaPlus_le (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ) :
    deltaPlus G A x y ≤ freeGrid G A := sup_le (rowBottom_le G A y) (rowBottom_le G A x)

theorem deltaMinus_le (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) : deltaMinus G A x y ≤ rowBase G (A.erase x) y := by
  rw [← rowBase_inter G A x y hpair]
  exact inf_le_inf (grid_min (rowBase_finite G A y)).1 (grid_min (rowBase_finite G A x)).1

theorem delta_volumes (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) :
    covol (deltaMinus G A x y) ≤ deltaPower m G A x y * d_min (rowBase G (A.erase x) y) ∧
    covol (deltaPlus G A x y) ≤ deltaPower m G A x y * d_min (freeGrid G A) := by
  have hfin := freeGrid_locallyFinite G A
  have hint := rowBase_finite G (A.erase x) y
  have hplus := grid_min_le hfin (deltaPlus_le G A x y)
  have hminus := grid_min_le hint (deltaMinus_le G A x y hpair)
  have hbound : covol (deltaPlus G A x y) * covol (deltaMinus G A x y) ≤
      deltaPower m G A x y * (d_min (freeGrid G A) * d_min (rowBase G (A.erase x) y)) := by
    rw [deltaPower_volume hm]
    exact grid_diamond hfin (rowBottom_le G A y) (rowBottom_le G A x)
  constructor
  · apply (mul_le_mul_iff_right₀ (grid_min_bounds hfin).1).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right hplus ((grid_min_bounds hint).1.le.trans hminus)).trans hbound
  · apply (mul_le_mul_iff_left₀ (grid_min_bounds hint).1).mp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hminus ((grid_min_bounds hfin).1.le.trans hplus)).trans hbound

theorem delta_conseq_sat (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) :
    1 ≤ deltaPower m G A x y ∧
    covol (deltaMinus G A x y) ≤ deltaPower m G A x y * d_min (rowBase G (A.erase x) y) ∧
    covol (deltaPlus G A x y) ≤ deltaPower m G A x y * d_min (freeGrid G A) ∧
    0 < deltaIndex G A x y ∧ (deltaIndex G A x y : ℝ) ≤ deltaPower m G A x y ∧
    ∀ R0 : ℝ, deltaPower m G A x y * R0 < 1 → ∀ vec ∈ shortLiftGrid G A R0 y,
      vec ∈ realHull (deltaPlus G A x y) ∧ deltaIndex G A x y • vec ∈ deltaPlus G A x y := by
  have hfin := freeGrid_locallyFinite G A
  have hle := deltaPlus_le G A x y
  have hu := deltaPower_one_le hm G A x y hpair
  obtain ⟨hminus, hplus⟩ := delta_volumes hm G A x y hpair
  have hsat := grid_sat hfin hle
  have hindex := (grid_index_mul (grid_down hfin inf_le_left) hsat.1 hsat.2.1.symm).1
  refine ⟨hu, hminus, hplus, hindex, grid_near_sat_index hfin hle hplus, ?_⟩
  intro radius hsmall
  have hincl : shortLiftGrid G A radius y ≤ insideSat (freeGrid G A) (deltaPlus G A x y) := by
    refine Submodule.span_le.mpr ?_
    rintro point ⟨hp, hnorm⟩
    refine ⟨hp, grid_near_short hfin hle hplus hp ?_⟩
    have hproj := grid_off_small (deltaPlus G A x y) (rowCleanMap G A y point)
    rw [one_mul, rowCleanMap, cleanMap, grid_off_comp (show bottomSlice (rowBase G A y) ≤
      deltaPlus G A x y from le_sup_left)] at hproj
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hproj.trans hnorm) (zero_le_one.trans hu)) hsmall
  exact fun vec hv => ⟨(hincl hv).2, grid_index_kill hsat.1 vec (hincl hv)⟩

theorem delta_conseq_angle (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) :
    ∀ w ∈ realHull (bottomSlice (rowBase G A x)), ‖offHull (deltaMinus G A x y) w‖ ≤
      deltaPower m G A x y * ‖rowCleanMap G A y w‖ := by
  have hfin := freeGrid_locallyFinite G A
  have hint := rowBase_finite G (A.erase x) y
  have hu := deltaPower_one_le hm G A x y hpair
  refine grid_diamond_angle hfin (rowBottom_le G A y) (rowBottom_le G A x) hu ?_
  rw [← deltaPower_volume hm G A x y]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (grid_min_le hfin (deltaPlus_le G A x y))
    (grid_min_le hint (deltaMinus_le G A x y hpair)) (grid_min_bounds hint).1.le
    (grid_pos (grid_down hfin (deltaPlus_le G A x y))).le) (zero_le_one.trans hu)

omit [FiniteDimensional ℝ W] in
theorem comparison_factor (space : Submodule ℝ V) (source : V →ₗ[ℝ] V) (target : V →ₗ[ℝ] W)
    {bound : ℝ} (hbound : 0 ≤ bound) (hsmall : ∀ vec ∈ space, ‖target vec‖ ≤ bound * ‖source vec‖) :
    ∃ factor : V →ₗ[ℝ] W, smallMap factor bound ∧ ∀ vec ∈ space, factor (source vec) = target vec := by
  let arrow := source.comp space.subtype
  obtain ⟨back, hback⟩ := arrow.rangeRestrict.exists_rightInverse_of_surjective arrow.range_rangeRestrict
  let proj := arrow.range.orthogonalProjectionOnto.toLinearMap
  let lift := space.subtype.comp (back.comp proj)
  have hlift : ∀ vec, lift vec ∈ space := fun vec => (back (proj vec)).property
  have hproj : ∀ vec, source (lift vec) = arrow.range.starProjection vec := by
    intro vec
    exact congrArg (fun point : arrow.range => point.val) (LinearMap.congr_fun hback (proj vec))
  refine ⟨target.comp lift, ?_, ?_⟩
  · intro vec
    have hle := hsmall _ (hlift vec)
    rw [hproj] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (arrow.range.norm_starProjection_apply_le vec) hbound)
  · intro vec hv
    have hmem : source vec ∈ arrow.range := ⟨⟨vec, hv⟩, rfl⟩
    have hle := hsmall _ (space.sub_mem (hlift (source vec)) hv)
    rw [map_sub, map_sub, hproj, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self,
      norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

theorem delta_conseq_factor (hm : 2 ≤ m) (G : DigitGrid U P V) (A : Finset ℕ) (x y : ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) {dest : Grid W} (T : V →ₗ[ℝ] W)
    (hfin : locallyFiniteGrid dest) (ha₀ : 0 ≤ a₀) (htop : a₀ ≤ 1)
    (hprod : a₀ * deltaPower m G A x y ≤ 1) (hsmall : smallMap T a₀)
    (hmap : gridImage T (freeGrid G ((A.erase x).erase y)) ≤ dest) :
    ∃ φ : V →ₗ[ℝ] W, smallMap φ (a₀ * deltaPower m G A x y) ∧
      ∀ w ∈ realHull (bottomSlice (rowBase G A x)), φ (rowCleanMap G A y w) = cleanMap dest (T w) := by
  have hu := deltaPower_one_le hm G A x y hpair
  have hvol := (delta_volumes hm G A x y hpair).1
  have hkill := grid_clean_factor_quant T (rowBase_finite G (A.erase x) y) hfin hmap hsmall ha₀ htop
    (deltaMinus_le G A x y hpair) hu hvol hprod
  refine comparison_factor (realHull (bottomSlice (rowBase G A x))) (rowCleanMap G A y)
    ((cleanMap dest).comp T) (mul_nonneg ha₀ (zero_le_one.trans hu)) ?_
  intro vec hv
  have heq : cleanMap dest (T (offHull (deltaMinus G A x y) vec)) = cleanMap dest (T vec) := by
    rw [grid_off_apply, map_sub, map_sub, hkill _ ((realHull _).starProjection_apply_mem vec), sub_zero]
  have hclean := grid_clean_small dest (T (offHull (deltaMinus G A x y) vec))
  rw [heq, one_mul] at hclean
  rw [LinearMap.comp_apply, mul_assoc]
  exact hclean.trans ((hsmall _).trans
    (mul_le_mul_of_nonneg_left (delta_conseq_angle hm G A x y hpair vec hv) ha₀))

structure GridLink {U : Finset ℕ} {P : ℕ} {V₁ V₂ : Type}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (G₁ : DigitGrid U P V₁) (G₂ : DigitGrid U P V₂) (a₀ : ℝ) (p : ℕ) where
  map : V₁ →ₗ[ℝ] V₂
  pos_mul : 1 ≤ p
  norm_le : smallMap map a₀
  same_retained : G₁.retained = G₂.retained
  step_eq : map G₁.stepVec = (p : ℝ) • G₂.stepVec
  graph_map : ∀ z v, (z, v) ∈ G₁.graph → ((p : ℤ) * z, map v) ∈ G₂.graph

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem comparison_small_mono {T : V →ₗ[ℝ] W} (hsmall : smallMap T a₀) (hle : a₀ ≤ a₁) :
    smallMap T a₁ := fun vec => (hsmall vec).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem comparison_small_scale {T : V →ₗ[ℝ] W} (hsmall : smallMap T a₀) (n : ℕ)
    (hle : (n : ℝ) * a₀ ≤ a₁) : smallMap ((n : ℝ) • T) a₁ := by
  apply comparison_small_mono _ hle
  intro vec
  rw [LinearMap.smul_apply, norm_smul, Real.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsmall vec) (Nat.cast_nonneg _)

theorem GridLink.freeGrid_map (link : GridLink G G' a₀ p) (A : Finset ℕ) :
    gridImage link.map (freeGrid G A) ≤ freeGrid G' A := by
  rintro _ ⟨vec, ⟨label, hgraph, hd⟩, rfl⟩
  rw [link.same_retained] at hd
  exact ⟨(p : ℤ) * label, link.graph_map label vec hgraph, dvd_mul_of_dvd_right hd _⟩

theorem GridLink.axis_eq (link : GridLink G G' a₀ p) : link.map (axisVec G) = (p : ℝ) • axisVec G' := by
  rw [axisVec, axisVec, map_smul, link.step_eq, smul_comm]

def GridLink.relax_norm (link : GridLink G G' a₀ p) (hle : a₀ ≤ a₁) : GridLink G G' a₁ p :=
  ⟨link.map, link.pos_mul, comparison_small_mono link.norm_le hle, link.same_retained,
    link.step_eq, link.graph_map⟩

def init_depth_link (Q : Finset ℕ) (c : ℕ → ℤ) {lam rad scale : ℝ}
    (hlam : 0 < lam) (_hrad : 0 < rad) (hscale : 0 < scale) (_htop : scale ≤ 1)
    (hU : ∀ digit ∈ U, 0 < digit) : GridLink (initDigitGrid Q U c lam rad hlam hU)
      (initDigitGrid Q U c (scale * lam) (scale * rad) (mul_pos hscale hlam) hU) scale 1 where
  map := scale • LinearMap.id
  pos_mul := le_rfl
  norm_le := by
    intro vec
    change ‖scale • vec‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
  same_retained := rfl
  step_eq := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_one, one_smul, init_stepVec, init_stepVec]
    apply PiLp.ext
    rintro (_ | digit)
    · rw [PiLp.smul_apply, blockAxis_none, blockAxis_none, smul_eq_mul, mul_div_assoc]
    · rw [PiLp.smul_apply, blockAxis_some, blockAxis_some, smul_zero]
  graph_map := by
    intro label vec hgraph
    obtain ⟨hfirst, hcols⟩ := init_graph_iff.mp hgraph
    rw [Nat.cast_one, one_mul, LinearMap.smul_apply, LinearMap.id_apply, init_graph_iff]
    constructor
    · rw [PiLp.smul_apply, smul_eq_mul, hfirst]
      ring
    · intro digit
      obtain ⟨coeff, hv, hcong⟩ := hcols digit
      refine ⟨coeff, ?_, hcong⟩
      rw [PiLp.smul_apply, smul_eq_mul, hv]
      ring

theorem init_depth_link_map (Q : Finset ℕ) (c : ℕ → ℤ) {lam rad scale : ℝ}
    (hlam : 0 < lam) (hrad : 0 < rad) (hscale : 0 < scale) (htop : scale ≤ 1)
    (hU : ∀ digit ∈ U, 0 < digit) :
    (init_depth_link Q c hlam hrad hscale htop hU).map = scale • LinearMap.id := rfl

theorem link_transfer_success (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hp : Nat.Coprime x P)
    (hA : A ⊆ U \ G.retained) (hx : x ∈ A) (hpos : 0 < x) (link : GridLink G G' a₀ p)
    (htop : a₀ ≤ 1) (hX : 0 < X) (hY : 0 < Y) (hsize : X * (p : ℝ) * Y ≤ x)
    (htest : bgTestPasses (freeGrid G' (A.erase x)) (axisVec G') r X Y x) : rowSuccess G A r X x :=
  transfer_success hpair hp hA hx hpos link.map (comparison_small_mono link.norm_le htop)
    (freeGrid_locallyFinite G' _) (axisVec_mem G' _) (link.freeGrid_map _) link.axis_eq
    link.pos_mul hX hY hsize htest

theorem delta_factor_split {T φ : V →ₗ[ℝ] W} {vec left right : V}
    (hφ : ∀ w ∈ realHull (bottomSlice (rowBase G A x)),
      φ (rowCleanMap G A y w) = rowCleanMap G' (A.erase x) y (T w))
    (hl : left ∈ bottomSlice (rowBase G A y)) (hr : right ∈ bottomSlice (rowBase G A x))
    (hsum : left + right = n • vec) :
    ((n : ℝ) • φ) (rowCleanMap G A y vec) = rowCleanMap G' (A.erase x) y (T right) := by
  have hzero : rowCleanMap G A y left = 0 :=
    (grid_off_eq_zero (bottomSlice (rowBase G A y))).mpr (grid_le_hull _ hl)
  rw [LinearMap.smul_apply, ← map_smul, ← map_smul, Nat.cast_smul_eq_nsmul, ← hsum,
    map_add, hzero, zero_add]
  exact hφ right (grid_le_hull _ hr)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem comparison_span_multiple {points : Set V} {H : Grid V} {vec : V}
    (hgen : ∀ point ∈ points, n • point ∈ H) (hv : vec ∈ Submodule.span ℤ points) : n • vec ∈ H := by
  refine Submodule.span_induction (p := fun point _ => n • point ∈ H) hgen ?_ ?_ ?_ hv
  · rw [smul_zero]
    exact H.zero_mem
  · intro left right _ _ hl hr
    rw [smul_add]
    exact H.add_mem hl hr
  · intro coeff point _ hp
    rw [smul_comm n coeff]
    exact H.smul_mem coeff hp

theorem delta_lift_split {T φ : V →ₗ[ℝ] W} (hsmall : smallMap ((n : ℝ) • φ) 1)
    (hφ : ∀ w ∈ realHull (bottomSlice (rowBase G A x)),
      φ (rowCleanMap G A y w) = rowCleanMap G' (A.erase x) y (T w))
    (hmap : gridImage T (freeGrid G (A.erase x)) ≤ freeGrid G' (A.erase x))
    (hmult : ∀ vec ∈ shortLiftGrid G A R0 y, n • vec ∈ deltaPlus G A x y)
    {vec : V} (hv : vec ∈ shortLiftGrid G A R0 y) :
    ∃ left ∈ bottomSlice (rowBase G A y), ∃ right ∈ bottomSlice (rowBase G A x),
      left + right = n • vec ∧ T right ∈ shortLiftGrid G' (A.erase x) R0 y := by
  let good := bottomSlice (rowBase G A x) ⊓
    (shortLiftGrid G' (A.erase x) R0 y).comap (T.restrictScalars ℤ)
  have hsum : n • vec ∈ bottomSlice (rowBase G A y) ⊔ good := by
    unfold shortLiftGrid at hv
    apply comparison_span_multiple _ hv
    rintro point ⟨hp, hnorm⟩
    have hpt : point ∈ shortLiftGrid G A R0 y := Submodule.subset_span ⟨hp, hnorm⟩
    obtain ⟨left, hl, right, hr, heq⟩ := Submodule.mem_sup.mp (hmult point hpt)
    have hfree : T right ∈ freeGrid G' (A.erase x) := by
      exact hmap ⟨right, (grid_min (rowBase_finite G A x)).1 hr, rfl⟩
    have hnorm' := hsmall (rowCleanMap G A y point)
    rw [delta_factor_split hφ hl hr heq, one_mul] at hnorm'
    have hshort : T right ∈ shortLiftGrid G' (A.erase x) R0 y :=
      Submodule.subset_span ⟨hfree, hnorm'.trans hnorm⟩
    exact Submodule.mem_sup.mpr ⟨left, hl, right, ⟨hr, hshort⟩, heq⟩
  obtain ⟨left, hl, right, hr, heq⟩ := Submodule.mem_sup.mp hsum
  exact ⟨left, hl, right, hr.1, heq, hr.2⟩

theorem delta_split_label (link : GridLink G G' a₀ p) (hA : A ⊆ U \ G.retained) (hy : y ∈ A)
    {label : ℤ} {vec left right : V} (hgraph : (label, vec) ∈ G.graph)
    (hl : left ∈ bottomSlice (rowBase G A y)) (hr : right ∈ bottomSlice (rowBase G A x))
    (hsum : left + right = n • vec) :
    ∃ other : ℤ, (other, link.map right) ∈ G'.graph ∧
      other ≡ (↑(p * n) : ℤ) * label [ZMOD (y : ℤ)] := by
  obtain ⟨first, hfirst, hd⟩ := (grid_min (rowBase_finite G A y)).1 hl
  obtain ⟨second, hsecond, _⟩ := (grid_min (rowBase_finite G A x)).1 hr
  have hsumGraph : (first + second, n • vec) ∈ G.graph := by
    rw [← hsum]
    exact G.graph.add_mem hfirst hsecond
  have hnGraph : ((n : ℤ) * label, n • vec) ∈ G.graph := by
    rw [← natCast_zsmul]
    exact G.graph.smul_mem (n : ℤ) hgraph
  have heq := G.unique_label _ _ _ hsumGraph hnGraph
  have hfree := Finset.mem_sdiff.mp (hA hy)
  have hout : y ∈ U \ (G.retained ∪ A.erase y) := by simp [hfree.1, hfree.2]
  have hmod : second ≡ (n : ℤ) * label [ZMOD (y : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← heq, add_sub_cancel_right]
    exact (dvd_prodOf hout).trans hd
  refine ⟨_, link.graph_map second right hsecond, ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact hmod.mul_left _

theorem delta_lift_map (link : GridLink G G' a₀ p) (hA : A ⊆ U \ G.retained) (hy : y ∈ A)
    {φ : V →ₗ[ℝ] W} (hsmall : smallMap ((n : ℝ) • φ) 1)
    (hφ : ∀ w ∈ realHull (bottomSlice (rowBase G A x)),
      φ (rowCleanMap G A y w) = rowCleanMap G' (A.erase x) y (link.map w))
    (hmult : ∀ vec ∈ shortLiftGrid G A R0 y, n • vec ∈ deltaPlus G A x y)
    {vec : V} {label : ℤ} (hgraph : (label, vec) ∈ G.graph) (hv : vec ∈ shortLiftGrid G A R0 y) :
    ∃ target other, (other, target) ∈ G'.graph ∧ target ∈ shortLiftGrid G' (A.erase x) R0 y ∧
      other ≡ (↑(p * n) : ℤ) * label [ZMOD (y : ℤ)] ∧
      ((n : ℝ) • φ) (rowCleanMap G A y vec) = rowCleanMap G' (A.erase x) y target := by
  obtain ⟨left, hl, right, hr, heq, hshort⟩ :=
    delta_lift_split hsmall hφ (link.freeGrid_map _) hmult hv
  obtain ⟨other, hother, hmod⟩ := delta_split_label link hA hy hgraph hl hr heq
  exact ⟨link.map right, other, hother, hshort, hmod, delta_factor_split hφ hl hr heq⟩

theorem delta_multiple (hm : 2 ≤ m) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hshort : deltaPower m G A x y * R0 < 1) (hdiv : deltaIndex G A x y ∣ n) :
    ∀ vec ∈ shortLiftGrid G A R0 y, n • vec ∈ deltaPlus G A x y := by
  have hsat := (delta_conseq_sat hm G A x y hpair).2.2.2.2.2 R0 hshort
  intro vec hv
  obtain ⟨mult, rfl⟩ := hdiv
  rw [mul_comm, mul_smul]
  exact (deltaPlus G A x y).toAddSubgroup.nsmul_mem (hsat vec hv).2 mult

theorem delta_product_bound (hm : 2 ≤ m) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hcharge : ∑ digit ∈ C, deltaCharge m G A x digit ≤ a) :
    let mult := ∏ digit ∈ C, deltaIndex G A x digit
    1 ≤ mult ∧ (mult : ℝ) ≤ (m : ℝ) ^ a ∧ ∀ digit ∈ C,
      deltaIndex G A x digit ∣ mult ∧ deltaPower m G A x digit ≤ (m : ℝ) ^ a := by
  have hbase := comparison_base hm
  have hsat := fun digit => delta_conseq_sat hm G A x digit hpair
  have hnonneg := fun digit => deltaCharge_nonneg hm G A x digit hpair
  refine ⟨Finset.prod_pos (fun digit _ => (hsat digit).2.2.2.1), ?_, ?_⟩
  · rw [Nat.cast_prod]
    calc
      _ ≤ ∏ digit ∈ C, deltaPower m G A x digit := Finset.prod_le_prod₀
        (fun _ _ => Nat.cast_nonneg _) (fun digit _ => (hsat digit).2.2.2.2.1)
      _ = (m : ℝ) ^ (∑ digit ∈ C, deltaCharge m G A x digit) :=
        (Real.rpow_sum_of_pos (zero_lt_one.trans hbase) (deltaCharge m G A x) C).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase.le hcharge
  · intro digit hd
    refine ⟨Finset.dvd_prod_of_mem (deltaIndex G A x) hd, ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le hbase.le
      ((Finset.single_le_sum (fun other _ => hnonneg other) hd).trans hcharge)

theorem comparison_scale_bound {u : ℝ} (ha₀ : 0 ≤ a₀) (hn : (n : ℝ) ≤ b)
    (hu : 0 ≤ u) (hub : u ≤ b) : (n : ℝ) * (a₀ * u) ≤ a₀ * b ^ 2 := by
  rw [mul_left_comm, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hn hub hu (hu.trans hub)) ha₀

theorem delta_column_map (hm : 2 ≤ m) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (link : GridLink G G' a₀ p) (hA : A ⊆ U \ G.retained) (hy : y ∈ A) (t : ℝ)
    (hradius : 0 < R0) (hsmall : b * R0 < 1) (ha₀ : 0 ≤ a₀) (htop : a₀ ≤ 1)
    (hcontract : a₀ * b ^ 2 ≤ 1) (hnpos : 1 ≤ n) (hn : (n : ℝ) ≤ b)
    (hdiv : deltaIndex G A x y ∣ n) (hu : deltaPower m G A x y ≤ b) :
    ∃ ψ : V →ₗ[ℝ] W, smallMap ψ (a₀ * b ^ 2) ∧ ∀ label coord,
      (label, coord) ∈ carryColumn G A t R0 y →
      ((↑(p * n) : ℤ) * label, ψ coord) ∈ carryColumn G' (A.erase x) t R0 y := by
  have hu0 := zero_le_one.trans (deltaPower_one_le hm G A x y hpair)
  have hscale := comparison_scale_bound ha₀ hn hu0 hu
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hprod : a₀ * deltaPower m G A x y ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg ha₀ hu0) hnreal).trans (hscale.trans hcontract)
  have hshort := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu hradius.le) hsmall
  have hmult := delta_multiple hm hpair hshort hdiv
  obtain ⟨φ, hnorm, hφ⟩ := delta_conseq_factor hm G A x y hpair link.map
    (rowBase_finite G' (A.erase x) y) ha₀ htop hprod link.norm_le (link.freeGrid_map _)
  have hscaled := comparison_small_scale hnorm n hscale
  refine ⟨(n : ℝ) • φ, hscaled, ?_⟩
  rintro label coord ⟨vec, old, hgraph, hv, hcong, hcoord⟩
  obtain ⟨target, other, hother, hlift, hmod, heq⟩ := delta_lift_map link hA hy
    (comparison_small_mono hscaled hcontract) hφ hmult hgraph hv
  refine ⟨target, other, hother, hlift, hmod.trans (hcong.mul_left _), ?_⟩
  change ((n : ℝ) • φ) coord = t • rowCleanMap G' (A.erase x) y target
  dsimp only at hcoord
  rw [hcoord, map_smul, heq]

def comparisonBlock (C : Finset ℕ) (maps : Option ↥C → V →ₗ[ℝ] W) :
    CarrySpace V C →ₗ[ℝ] CarrySpace W C where
  toFun := fun vec => WithLp.toLp 2 (fun idx => maps idx (vec idx))
  map_add' := by
    intro left right
    apply PiLp.ext
    intro idx
    exact map_add (maps idx) (left idx) (right idx)
  map_smul' := by
    intro coeff vec
    apply PiLp.ext
    intro idx
    exact map_smul (maps idx) coeff (vec idx)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem comparisonBlock_apply (maps : Option ↥C → V →ₗ[ℝ] W) (vec : CarrySpace V C) (idx : Option ↥C) :
    comparisonBlock C maps vec idx = maps idx (vec idx) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem comparisonBlock_small {maps : Option ↥C → V →ₗ[ℝ] W} (hbound : 0 ≤ a₁)
    (hmaps : ∀ idx, smallMap (maps idx) a₁) : smallMap (comparisonBlock C maps) a₁ := by
  intro vec
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro idx _
  rw [← mul_pow, comparisonBlock_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (hmaps idx (vec idx)) 2

def GridLink.carry_of_columns (link : GridLink G G' a₀ p) (A : Finset ℕ) (x : ℕ)
    (ht : 0 < t) (hpool : C ⊆ U) (hpos : 1 ≤ n) (hbound : 0 ≤ a₁) (hfirst : (n : ℝ) * a₀ ≤ a₁)
    (rows : ↥C → V →ₗ[ℝ] W) (hnorm : ∀ digit, smallMap (rows digit) a₁)
    (hcols : ∀ digit : ↥C, ∀ label coord, (label, coord) ∈ carryColumn G A t R0 digit.val →
      ((↑(p * n) : ℤ) * label, rows digit coord) ∈ carryColumn G' (A.erase x) t R0 digit.val) :
    GridLink (carryDigitGrid G A C t R0 ht hpool) (carryDigitGrid G' (A.erase x) C t R0 ht hpool)
      a₁ (p * n) := by
  let first := (n : ℝ) • link.map
  let maps : Option ↥C → V →ₗ[ℝ] W := fun idx => match idx with
    | none => first
    | some digit => rows digit
  have hstep : first (t • G.stepVec) = (↑(p * n) : ℝ) • (t • G'.stepVec) := by
    dsimp only [first]
    rw [LinearMap.smul_apply, map_smul, link.step_eq, Nat.cast_mul, smul_comm (n : ℝ) t,
      ← mul_smul (n : ℝ) (p : ℝ), mul_comm (n : ℝ) (p : ℝ), smul_comm t]
  refine ⟨comparisonBlock C maps, Nat.mul_pos link.pos_mul hpos, comparisonBlock_small hbound ?_,
    ?_, ?_, ?_⟩
  · rintro (_ | digit)
    · exact comparison_small_scale link.norm_le n hfirst
    · exact hnorm digit
  · rw [carry_retained, carry_retained, link.same_retained]
  · rw [carry_stepVec, carry_stepVec]
    apply PiLp.ext
    rintro (_ | digit)
    · rw [comparisonBlock_apply, PiLp.smul_apply, blockAxis_none, blockAxis_none]
      exact hstep
    · rw [comparisonBlock_apply, PiLp.smul_apply, blockAxis_some, blockAxis_some, map_zero, smul_zero]
  · intro label vec hgraph
    refine ⟨?_, fun digit => hcols digit label (vec (some digit)) (hgraph.2 digit)⟩
    have hval : vec none = (label : ℝ) • (t • G.stepVec) := hgraph.1
    change first (vec none) = (((↑(p * n) : ℤ) * label : ℤ) : ℝ) • (t • G'.stepVec)
    rw [hval, map_smul, hstep, Int.cast_mul, Int.cast_natCast, mul_smul, smul_comm (label : ℝ)]

theorem carry_step_link (hm : 2 ≤ m) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (link : GridLink G G' a₀ p) (_hx : x ∈ A) (hA : A ⊆ U \ G.retained) (hC : C ⊆ A.erase x)
    (ht : 0 < t) (hradius : 0 < R0) (ha : 0 < a)
    (hcharge : ∑ digit ∈ C, deltaCharge m G A x digit ≤ a) (hshort : (m : ℝ) ^ a * R0 < 1)
    (ha₀ : 0 ≤ a₀) (htop : a₀ ≤ 1) (hcontract : a₀ * ((m : ℝ) ^ a) ^ 2 ≤ 1) :
    let hpool : C ⊆ U := hC.trans ((Finset.erase_subset _ _).trans (hA.trans Finset.sdiff_subset))
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ (m : ℝ) ^ a ∧
      Nonempty (GridLink (carryDigitGrid G A C t R0 ht hpool)
        (carryDigitGrid G' (A.erase x) C t R0 ht hpool) (a₀ * ((m : ℝ) ^ a) ^ 2) (p * n)) := by
  intro hpool
  let mult := ∏ digit ∈ C, deltaIndex G A x digit
  let cap := (m : ℝ) ^ a
  have hb : 1 ≤ cap := Real.one_le_rpow (comparison_base hm).le ha.le
  obtain ⟨hpos, hle, hbudget⟩ := delta_product_bound hm hpair hcharge
  have hfirst : (mult : ℝ) * a₀ ≤ a₀ * cap ^ 2 := by
    simpa only [mul_one] using comparison_scale_bound ha₀ hle zero_le_one hb
  have hrows : ∀ digit : ↥C, ∃ ψ : V →ₗ[ℝ] W, smallMap ψ (a₀ * cap ^ 2) ∧
      ∀ label coord, (label, coord) ∈ carryColumn G A t R0 digit.val →
        ((↑(p * mult) : ℤ) * label, ψ coord) ∈ carryColumn G' (A.erase x) t R0 digit.val := by
    intro digit
    obtain ⟨hdiv, hu⟩ := hbudget digit.val digit.property
    have hy := (Finset.mem_erase.mp (hC digit.property)).2
    exact delta_column_map hm hpair link hA hy t hradius hshort ha₀ htop hcontract hpos hle hdiv hu
  choose rows hnorm hcols using hrows
  exact ⟨mult, hpos, hle, ⟨link.carry_of_columns A x ht hpool hpos (mul_nonneg ha₀ (sq_nonneg cap))
    hfirst rows hnorm hcols⟩⟩

end Conjectures.Erdos.P1101
