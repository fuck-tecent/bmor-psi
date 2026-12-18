import Mathlib
import Conjectures.Erdos.P1101.LatticeDet

noncomputable section
open scoped Classical
open Module

namespace Conjectures.Erdos.P1101

structure DigitGrid (U : Finset ℕ) (P : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] where
  retained : Finset ℕ
  subset_pool : retained ⊆ U
  stepVec : V
  step_ne : stepVec ≠ 0
  graph : Submodule ℤ (ℤ × V)
  unique_label : ∀ z w x, (z,x) ∈ graph → (w,x) ∈ graph → z = w
  step_bound : ∀ z x, (z,x) ∈ graph → |(z : ℝ)| * ‖stepVec‖ ≤ ‖x‖
  bounded_points : ∃ G : Grid V, locallyFiniteGrid G ∧ ∀ z x, (z,x) ∈ graph → x ∈ G
  full_turn : let n := P * ∏ y ∈ U, y; ((n : ℤ), (n : ℝ) • stepVec) ∈ graph
  free_turn : ∀ y ∈ U, y ∉ retained →
    let n := P * ∏ w ∈ U.erase y, w; ((n : ℤ), (n : ℝ) • stepVec) ∈ graph

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Q U A B C S : Finset ℕ} {P y r : ℕ} {z : ℤ} {x : V} {R0 X Y t : ℝ}

def prodOf (F : Finset ℕ) : ℕ := ∏ y ∈ F, y

theorem prodOf_pos (hU : ∀ w ∈ U, 0 < w) : 0 < prodOf U := Finset.prod_pos hU

theorem prodOf_dvd (hA : A ⊆ U) : (prodOf A : ℤ) ∣ (prodOf U : ℤ) :=
  Int.natCast_dvd_natCast.mpr (Finset.prod_dvd_prod_of_subset A U (fun w => w) hA)

theorem dvd_prodOf (hy : y ∈ U) : (y : ℤ) ∣ (prodOf U : ℤ) :=
  Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun w => w) hy)

theorem prodOf_sdiff (hA : A ⊆ U) : (prodOf (U \ A) : ℝ) * prodOf A = prodOf U := by
  exact_mod_cast (show prodOf (U \ A) * prodOf A = prodOf U from Finset.prod_sdiff hA)

theorem prodOf_dvd_label (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hA : A ⊆ U) (hd : ∀ w ∈ A, (w : ℤ) ∣ z) : (prodOf A : ℤ) ∣ z := by
  rw [prodOf, Nat.cast_prod]
  exact Finset.prod_dvd_of_coprime
    (fun _ ha _ hb hne => (hpair (hA ha) (hA hb) hne).isCoprime) hd

theorem prodOf_coprime (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B) : Nat.Coprime (prodOf A) (prodOf B) :=
  Nat.Coprime.prod_left fun _ ha => Nat.Coprime.prod_right fun _ hb =>
    hpair (hA ha) (hB hb) (fun heq => Finset.disjoint_left.mp hd ha (heq.symm ▸ hb))

def axisVec (G : DigitGrid U P V) := ((P * prodOf U : ℕ) : ℝ) • G.stepVec

def integerBlock {E : Type} [AddCommGroup E] (points : Set E) (hz : 0 ∈ points)
    (hplus : ∀ {left right}, left ∈ points → right ∈ points → left + right ∈ points)
    (hscale : ∀ coeff : ℤ, ∀ {vec}, vec ∈ points → coeff • vec ∈ points) : Grid E :=
  { carrier := points, zero_mem' := hz, add_mem' := hplus, smul_mem' := hscale }

def freeGrid (G : DigitGrid U P V) (A : Finset ℕ) : Grid V := by
  refine integerBlock {v | ∃ label : ℤ, (label, v) ∈ G.graph ∧ (prodOf (U \ (G.retained ∪ A)) : ℤ) ∣ label}
    ⟨0, G.graph.zero_mem, dvd_zero _⟩ ?_ ?_
  · rintro _ _ ⟨label, hl, hd⟩ ⟨other, ho, he⟩
    exact ⟨label + other, G.graph.add_mem hl ho, dvd_add hd he⟩
  · rintro coeff _ ⟨label, hl, hd⟩
    exact ⟨coeff * label, G.graph.smul_mem coeff hl, dvd_mul_of_dvd_right hd _⟩

variable {G : DigitGrid U P V}

theorem freeGrid_label (hx : (z,x) ∈ G.graph) (hfree : x ∈ freeGrid G A) :
    (prodOf (U \ (G.retained ∪ A)) : ℤ) ∣ z := by
  obtain ⟨label, hl, hd⟩ := hfree
  exact G.unique_label label z x hl hx ▸ hd

theorem freeGrid_locallyFinite (G : DigitGrid U P V) (A : Finset ℕ) :
    locallyFiniteGrid (freeGrid G A) := by
  obtain ⟨ambient, hfin, hbound⟩ := G.bounded_points
  exact grid_down hfin (by rintro point ⟨label, hl, _⟩; exact hbound label point hl)

theorem axisVec_mem (G : DigitGrid U P V) (A : Finset ℕ) : axisVec G ∈ freeGrid G A := by
  refine ⟨↑(P * prodOf U), G.full_turn, ?_⟩
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_right (prodOf_dvd Finset.sdiff_subset) _

theorem freeGrid_mono (G : DigitGrid U P V) (hsub : A ⊆ B) : freeGrid G A ≤ freeGrid G B := by
  rintro point ⟨label, hl, hd⟩
  refine ⟨label, hl, (prodOf_dvd ?_).trans hd⟩
  exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.union_subset_union_right hsub)

theorem freeGrid_inter (G : DigitGrid U P V) (A B : Finset ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) :
    freeGrid G A ⊓ freeGrid G B = freeGrid G (A ∩ B) := by
  refine le_antisymm ?_ (le_inf (freeGrid_mono G Finset.inter_subset_left)
    (freeGrid_mono G Finset.inter_subset_right))
  rintro point ⟨⟨label, hl, hd⟩, hb⟩
  refine ⟨label, hl, prodOf_dvd_label hpair Finset.sdiff_subset ?_⟩
  intro digit hmem
  by_cases ha : digit ∈ A
  · exact (dvd_prodOf (by grind)).trans (freeGrid_label hl hb)
  · exact (dvd_prodOf (by grind)).trans hd

theorem axisVec_fraction (G : DigitGrid U P V) (hy : y ∈ U) (hpos : 0 < y) :
    (y : ℝ)⁻¹ • axisVec G = ((P * prodOf (U.erase y) : ℕ) : ℝ) • G.stepVec := by
  have prodEq : y * prodOf (U.erase y) = prodOf U := Finset.mul_prod_erase U (fun w => w) hy
  rw [axisVec, ← prodEq, mul_left_comm P y, Nat.cast_mul, mul_smul,
    inv_smul_smul₀ (Nat.cast_pos.mpr hpos).ne']

theorem freeGrid_split (hx : (z,x) ∈ G.graph) (hfree : x ∈ freeGrid G (insert y A))
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hp : Nat.Coprime y P)
    (hy : y ∈ U) (hpos : 0 < y) (hn : y ∉ G.retained) :
    ∃ coeff : ℤ, x - coeff • ((y : ℝ)⁻¹ • axisVec G) ∈ freeGrid G A ∧
      (y : ℤ) ∣ z - coeff * ↑(P * prodOf (U.erase y)) := by
  let label := P * prodOf (U.erase y)
  have cop : Nat.Coprime y label := hp.mul_right (Nat.Coprime.prod_right fun digit hmem =>
    hpair hy (Finset.mem_erase.mp hmem).2 (Finset.mem_erase.mp hmem).1.symm)
  obtain ⟨first, second, hbez⟩ := cop.isCoprime
  have hd : (y : ℤ) ∣ z - (z * second) * (label : ℤ) := by
    refine ⟨z * first, ?_⟩
    linear_combination -z * hbez
  refine ⟨z * second, ?_, hd⟩
  rw [axisVec_fraction G hy hpos]
  refine ⟨z - (z * second) * (label : ℤ), G.graph.sub_mem hx
    (G.graph.smul_mem (z * second) (G.free_turn y hy hn)),
    prodOf_dvd_label hpair Finset.sdiff_subset ?_⟩
  intro digit hmem
  by_cases heq : digit = y
  · exact heq.symm ▸ hd
  have h1 : digit ∈ U \ (G.retained ∪ insert y A) := by grind
  have h2 : digit ∈ U.erase y := by grind
  apply dvd_sub ((dvd_prodOf h1).trans (freeGrid_label hx hfree))
  dsimp only [label]
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_prodOf h2) _) _

theorem freeGrid_insert (G : DigitGrid U P V) (A : Finset ℕ)
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hp : Nat.Coprime y P)
    (hy : y ∈ U) (hpos : 0 < y) (hn : y ∉ G.retained) (_ha : y ∉ A) :
    freeGrid G (insert y A) = addFraction (freeGrid G A) (axisVec G) y := by
  apply le_antisymm
  · intro point hpoint
    obtain ⟨label, hl, hd⟩ := hpoint
    obtain ⟨coeff, hc, _⟩ := freeGrid_split hl (A := A) ⟨label, hl, hd⟩ hpair hp hy hpos hn
    exact fraction_mem_iff.mpr ⟨_, hc, coeff, sub_add_cancel _ _⟩
  · refine sup_le (freeGrid_mono G (Finset.subset_insert _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem, axisVec_fraction G hy hpos]
    refine ⟨↑(P * prodOf (U.erase y)), G.free_turn y hy hn, ?_⟩
    rw [Nat.cast_mul]
    exact dvd_mul_of_dvd_right (prodOf_dvd (by intro digit hmem; grind)) _

def rowBase (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) := freeGrid G (A.erase y)

def rowCleanMap (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) := cleanMap (rowBase G A y)

def rowCleanGrid (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) := cleanGrid (rowBase G A y)

def rowExtGrid (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :=
  gridImage (rowCleanMap G A y) (freeGrid G A)

def rowOrder (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :=
  gridIndex (rowCleanGrid G A y) (rowExtGrid G A y)

def rowSuccess (G : DigitGrid U P V) (A : Finset ℕ) (r : ℕ) (X : ℝ) (y : ℕ) : Prop :=
  ∀ H ≤ rowExtGrid G A y, gridRank H ≤ r → X ≤ (rowOrder G A y : ℝ) * covol H

def shortLiftGrid (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (y : ℕ) : Grid V :=
  Submodule.span ℤ {v ∈ freeGrid G A | ‖rowCleanMap G A y v‖ ≤ R0}

def shortProjGrid (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (y : ℕ) : Grid V :=
  gridImage (rowCleanMap G A y) (shortLiftGrid G A R0 y)

theorem rowBase_finite (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :
    locallyFiniteGrid (rowBase G A y) := freeGrid_locallyFinite G _

theorem rowClean_axis (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :
    rowCleanMap G A y (axisVec G) ∈ rowCleanGrid G A y := ⟨_, axisVec_mem G _, rfl⟩

theorem shortLift_le (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (y : ℕ) :
    shortLiftGrid G A R0 y ≤ freeGrid G A := Submodule.span_le.mpr fun _ hp => hp.1

theorem shortProj_le (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (y : ℕ) :
    shortProjGrid G A R0 y ≤ rowExtGrid G A y := Submodule.map_mono (shortLift_le G A R0 y)

theorem shortLift_mem (hx : x ∈ freeGrid G A) (hnorm : ‖x‖ ≤ R0) (y : ℕ) :
    x ∈ shortLiftGrid G A R0 y := by
  refine Submodule.subset_span ⟨hx, le_trans ?_ hnorm⟩
  simpa only [one_mul, rowCleanMap] using grid_clean_small (rowBase G A y) x

theorem short_proj_eq_starProj (hx : x ∈ freeGrid G A) (hnorm : ‖x‖ ≤ R0) (y : ℕ) :
    rowCleanMap G A y x = (realHull (shortProjGrid G A R0 y)).starProjection (rowCleanMap G A y x) :=
  (Submodule.starProjection_eq_self_iff.mpr
    (grid_le_hull (shortProjGrid G A R0 y) ⟨x, shortLift_mem hx hnorm y, rfl⟩)).symm

theorem rowClean_short_zero (hx : x ∈ rowBase G A y) (hnorm : ‖x‖ < 1) :
    rowCleanMap G A y x = 0 := grid_short_zero (rowBase_finite G A y) hx hnorm

theorem rowExt_finite (G : DigitGrid U P V) (A : Finset ℕ) (y : ℕ) :
    locallyFiniteGrid (rowExtGrid G A y) :=
  grid_off_finite (freeGrid_locallyFinite G A) ((grid_min (rowBase_finite G A y)).1.trans
    (freeGrid_mono G (Finset.erase_subset y A)))

theorem shortProj_finite (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (y : ℕ) :
    locallyFiniteGrid (shortProjGrid G A R0 y) :=
  grid_down (rowExt_finite G A y) (shortProj_le G A R0 y)

theorem grid_short_generators {points : Set V} (hfin : locallyFiniteGrid (Submodule.span ℤ points))
    (hnorm : ∀ point ∈ points, ‖point‖ ≤ R0) (count : ℕ)
    (hrank : count ≤ gridRank (Submodule.span ℤ points)) :
    ∃ H ≤ Submodule.span ℤ points, gridRank H ≤ count ∧ covol H ≤ R0 ^ count := by
  induction count with
  | zero => exact ⟨⊥, bot_le, (grid_rank_zero_iff.mpr rfl).le, by rw [grid_empty, pow_zero]⟩
  | succ count ih =>
    obtain ⟨H, hH, hr, hvol⟩ := ih (Nat.le_of_succ_le hrank)
    have outside : ∃ point ∈ points, point ∉ realHull H := by
      by_contra! inside
      have hle : realHull (Submodule.span ℤ points) ≤ realHull H := by
        rw [realHull, Submodule.span_span_of_tower]
        exact Submodule.span_le.mpr (fun point hp => inside point hp)
      exact (Nat.not_succ_le_self count) (hrank.trans ((Submodule.finrank_mono hle).trans hr))
    obtain ⟨point, hp, hout⟩ := outside
    have hne : point ≠ 0 := fun heq => hout (heq.symm ▸ (realHull H).zero_mem)
    have hoff := mt (grid_off_eq_zero H).mp hout
    have hmem : point ∈ Submodule.span ℤ points := Submodule.subset_span hp
    let line := Submodule.span ℤ ({point} : Set V)
    refine ⟨H ⊔ line, sup_le hH ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem), ?_, ?_⟩
    · rw [gridRank, grid_hull_sup]
      apply (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      exact Nat.add_le_add hr (grid_line_rank hne).le
    · rw [pow_succ]
      have hsmall := grid_off_small H point
      rw [one_mul] at hsmall
      exact (grid_adjoin_volume hfin hH hmem hoff).trans
        (mul_le_mul hvol (hsmall.trans (hnorm point hp)) (norm_nonneg _)
          ((grid_pos (grid_down hfin hH)).le.trans hvol))

section Rows

variable (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hp : Nat.Coprime y P)
    (hA : A ⊆ U \ G.retained) (hy : y ∈ A) (hpos : 0 < y)
include hpair hp hA hy hpos

theorem row_fraction : freeGrid G A = addFraction (rowBase G A y) (axisVec G) y := by
  have mem := Finset.mem_sdiff.mp (hA hy)
  simpa only [Finset.insert_erase hy, rowBase] using
    freeGrid_insert G (A.erase y) hpair hp mem.1 hpos mem.2 (Finset.notMem_erase _ _)

theorem rowExtGrid_eq_addFraction :
    rowExtGrid G A y = addFraction (rowCleanGrid G A y) (rowCleanMap G A y (axisVec G)) y := by
  rw [rowExtGrid, row_fraction hpair hp hA hy hpos]
  exact fraction_clean_image _ _ _

theorem rowOrder_dvd : 0 < rowOrder G A y ∧ rowOrder G A y ∣ y := by
  rw [rowOrder, rowExtGrid_eq_addFraction hpair hp hA hy hpos]
  exact (fraction_grid (grid_clean_finite (rowBase_finite G A y)) (rowClean_axis G A y) hpos).2.2

theorem rowOrder_dvd_label_of_zero (hx : (z,x) ∈ G.graph) (hfree : x ∈ freeGrid G A)
    (hzero : rowCleanMap G A y x = 0) : (rowOrder G A y : ℤ) ∣ z := by
  have mem := Finset.mem_sdiff.mp (hA hy)
  obtain ⟨coeff, hbase, hd⟩ := freeGrid_split hx (A := A.erase y)
    (by rwa [Finset.insert_erase hy]) hpair hp mem.1 hpos mem.2
  have hcoeff : (rowOrder G A y : ℤ) ∣ coeff := by
    rw [rowOrder, rowExtGrid_eq_addFraction hpair hp hA hy hpos]
    apply (fraction_order (grid_clean_finite (rowBase_finite G A y)) (rowClean_axis G A y) hpos).mp
    have hmem : rowCleanMap G A y (x - coeff • ((y : ℝ)⁻¹ • axisVec G)) ∈ rowCleanGrid G A y :=
      ⟨_, hbase, rfl⟩
    rw [map_sub, map_zsmul, map_smul, hzero, zero_sub, neg_mem_iff] at hmem
    exact hmem
  have hdiv := (Int.natCast_dvd_natCast.mpr (rowOrder_dvd hpair hp hA hy hpos).2).trans hd
  exact (dvd_sub_left (dvd_mul_of_dvd_left hcoeff _)).mp hdiv

theorem rowOrder_dvd_label_of_short (hx : (z,x) ∈ G.graph) (hfree : x ∈ freeGrid G A)
    (hshort : (y : ℝ) * ‖x‖ < 1) : (rowOrder G A y : ℤ) ∣ z := by
  apply rowOrder_dvd_label_of_zero hpair hp hA hy hpos hx hfree
  rw [row_fraction hpair hp hA hy hpos] at hfree
  have scaled := fraction_scaled (axisVec_mem G (A.erase y)) hpos hfree
  have hz : rowCleanMap G A y ((y : ℝ) • x) = 0 := by
    apply rowClean_short_zero scaled
    rwa [norm_smul, Real.norm_natCast]
  rw [map_smul, smul_eq_zero] at hz
  exact hz.resolve_left (Nat.cast_pos.mpr hpos).ne'

theorem rowExt_covol_ge_one {H : Grid V} (hH : H ≤ rowExtGrid G A y) :
    1 ≤ (rowOrder G A y : ℝ) * covol H := by
  rw [rowOrder, rowExtGrid_eq_addFraction hpair hp hA hy hpos]
  rw [rowExtGrid_eq_addFraction hpair hp hA hy hpos] at hH
  obtain ⟨hfin, hstable⟩ := grid_clean (rowBase_finite G A y)
  exact fraction_stable_bound hfin hstable (rowClean_axis G A y) hpos hH

theorem shortProj_rank_le (hsmall : R0 ^ (r + 1) * (y : ℝ) < 1) :
    gridRank (shortProjGrid G A R0 y) ≤ r := by
  let points := (rowCleanMap G A y) '' {v ∈ freeGrid G A | ‖rowCleanMap G A y v‖ ≤ R0}
  have heq : shortProjGrid G A R0 y = Submodule.span ℤ points := by
    rw [shortProjGrid, gridImage, shortLiftGrid, Submodule.map_span]
    rfl
  have hnorm : ∀ point ∈ points, ‖point‖ ≤ R0 := by rintro _ ⟨_, hv, rfl⟩; exact hv.2
  by_contra! hrank
  have hfin := shortProj_finite G A R0 y
  rw [heq] at hfin hrank
  obtain ⟨H, hH, _, hvol⟩ := grid_short_generators hfin hnorm (r + 1) hrank
  have hlow := rowExt_covol_ge_one hpair hp hA hy hpos
    (hH.trans (heq.ge.trans (shortProj_le G A R0 y)))
  have hle : (rowOrder G A y : ℝ) ≤ y := Nat.cast_le.mpr
    (Nat.le_of_dvd hpos (rowOrder_dvd hpair hp hA hy hpos).2)
  rw [mul_comm] at hsmall
  exact hsmall.not_ge (hlow.trans (mul_le_mul hle hvol (grid_pos (grid_down hfin hH)).le
    (Nat.cast_nonneg _)))

end Rows

def bgTestPasses (A0 : Grid W) (f0 : W) (r : ℕ) (X Y : ℝ) (y : ℕ) : Prop :=
  ∀ divisor : ℕ, divisor ∣ y → Y ≤ (divisor : ℝ) →
    ¬ ∃ H ≤ cleanGrid A0, gridRank H ≤ r ∧ covol H ≤ X ∧
      ∃ shift ∈ cleanGrid A0, cleanMap A0 f0 + (divisor : ℝ) • shift ∈ realHull H

omit [FiniteDimensional ℝ W] in
theorem grid_reduce_residue {D H : Grid W} {point shift : W} {factor divisor : ℕ}
    (hfactor : 0 < factor) (hpoint : point ∈ D) (hshift : shift ∈ D)
    (hmem : (factor : ℝ) • point + (divisor : ℝ) • shift ∈ realHull H) :
    ∃ denom : ℕ, denom ∣ divisor ∧ (divisor : ℝ) ≤ (factor : ℝ) * denom ∧
      ∃ extra ∈ D, point + (denom : ℝ) • extra ∈ realHull H := by
  let common := Nat.gcd factor divisor
  let num := factor / common
  let denom := divisor / common
  have hpos : 0 < common := Nat.gcd_pos_of_pos_left divisor hfactor
  have hnum : common * num = factor := Nat.mul_div_cancel' (Nat.gcd_dvd_left factor divisor)
  have hden : common * denom = divisor := Nat.mul_div_cancel' (Nat.gcd_dvd_right factor divisor)
  have hcop : Nat.Coprime num denom := Nat.coprime_div_gcd_div_gcd hpos
  obtain ⟨first, second, hbez⟩ := hcop.isCoprime
  have hreal : (first : ℝ) * num + (second : ℝ) * denom = 1 := by exact_mod_cast hbez
  have hdiv : (num : ℝ) • point + (denom : ℝ) • shift ∈ realHull H := by
    have hmul : (common : ℝ) • ((num : ℝ) • point + (denom : ℝ) • shift) ∈ realHull H := by
      rwa [smul_add, smul_smul, smul_smul, ← Nat.cast_mul, ← Nat.cast_mul, hnum, hden]
    simpa only [inv_smul_smul₀ (show (common : ℝ) ≠ 0 from (Nat.cast_pos.mpr hpos).ne')] using
      (realHull H).smul_mem (common : ℝ)⁻¹ hmul
  refine ⟨denom, dvd_of_mul_left_eq _ hden, ?_,
    first • shift - second • point, D.sub_mem (D.smul_mem _ hshift) (D.smul_mem _ hpoint), ?_⟩
  · have hle : common ≤ factor := Nat.le_of_dvd hfactor (Nat.gcd_dvd_left _ _)
    exact_mod_cast (show divisor ≤ factor * denom from hden.ge.trans (Nat.mul_le_mul_right _ hle))
  · have hlin := (realHull H).smul_mem (first : ℝ) hdiv
    rw [smul_add, smul_smul, smul_smul, eq_sub_of_add_eq hreal, sub_smul, one_smul] at hlin
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_sub, smul_smul,
      smul_smul, mul_comm (denom : ℝ) (first : ℝ), mul_comm (denom : ℝ) (second : ℝ),
      ← add_sub_assoc, add_sub_right_comm]
    exact hlin

theorem grid_transfer_residue {L : Grid V} {D : Grid W} {point : V} {target : W}
    {factor : ℕ} (hL : locallyFiniteGrid L) (hD : locallyFiniteGrid D)
    (hpoint : point ∈ L) (htarget : target ∈ D) (T : V →ₗ[ℝ] W)
    (hsmall : smallMap T 1) (hmap : gridImage T L ≤ D)
    (haxis : T point = (factor : ℝ) • target) (hfactor : 1 ≤ factor)
    (hpos : 0 < y) (hX : 0 < X) (hsize : X * (factor : ℝ) * Y ≤ y)
    (htest : bgTestPasses D target r X Y y) {H : Grid V}
    (hH : H ≤ addFraction (cleanGrid L) (cleanMap L point) y) (hr : gridRank H ≤ r) :
    X ≤ (gridIndex (cleanGrid L) (addFraction (cleanGrid L) (cleanMap L point) y) : ℝ) *
      covol H := by
  by_contra! hfail
  obtain ⟨hfin, hstable⟩ := grid_clean hL
  have hmem : cleanMap L point ∈ cleanGrid L := ⟨point, hpoint, rfl⟩
  obtain ⟨mult, divisor, hm, _, hprod, hd, _, hvol, shift, hshift, hres⟩ :=
    fraction_intersection hfin hmem hpos hH
  let source := cleanGrid L ⊓ H
  have hsub : source ≤ cleanGrid L := inf_le_left
  have hsource := grid_down hfin hsub
  have sourceStable : isStable source := (grid_stable_iff hsource).mpr fun sub hs =>
    (grid_stable_iff hfin).mp hstable sub (hs.trans hsub)
  have hmin : 1 ≤ covol source := (grid_stable_iff hfin).mp hstable _ hsub
  have hcost : (mult : ℝ) * covol source < X := hvol.trans_lt hfail
  have hmreal : (1 : ℝ) ≤ mult := by exact_mod_cast hm
  have hmx : (mult : ℝ) ≤ X := (le_mul_of_one_le_right (Nat.cast_nonneg _) hmin).trans hcost.le
  let proj := (cleanMap D).comp T
  have hproj : smallMap proj 1 := by
    intro vec
    exact (grid_clean_small D (T vec)).trans (by rw [one_mul]; exact hsmall vec)
  have hclean : gridImage proj (cleanGrid L) ≤ cleanGrid D := by
    rintro _ ⟨_, ⟨vec, hvec, rfl⟩, rfl⟩
    change cleanMap D (T (cleanMap L vec)) ∈ cleanGrid D
    rw [grid_clean_factor T hL hD hmap hsmall]
    exact ⟨T vec, hmap ⟨vec, hvec, rfl⟩, rfl⟩
  have himage : gridImage proj source ≤ cleanGrid D := (Submodule.map_mono hsub).trans hclean
  have hbound := grid_image_bound proj hsource (grid_clean_finite hD) himage hproj sourceStable
  have hresMap : (factor : ℝ) • cleanMap D target + (divisor : ℝ) • proj shift ∈
      realHull (gridImage proj source) := by
    have hin : proj (cleanMap L point + (divisor : ℝ) • shift) ∈ gridImage proj source :=
      ⟨_, hres, rfl⟩
    have heq : proj (cleanMap L point) = (factor : ℝ) • cleanMap D target := by
      rw [show proj = (cleanMap D).comp T from rfl, LinearMap.comp_apply,
        grid_clean_factor T hL hD hmap hsmall, haxis, map_smul]
    rw [map_add, map_smul, heq] at hin
    exact grid_le_hull _ hin
  obtain ⟨denom, hden, hratio, hextra⟩ := grid_reduce_residue hfactor
    (show cleanMap D target ∈ cleanGrid D from ⟨target, htarget, rfl⟩)
    (hclean ⟨shift, hshift, rfl⟩) hresMap
  have hge : Y ≤ (denom : ℝ) := by
    apply (mul_le_mul_iff_right₀ (mul_pos hX (Nat.cast_pos.mpr hfactor))).mp
    calc
      X * factor * Y ≤ y := hsize
      _ = (mult : ℝ) * divisor := by rw [← Nat.cast_mul, hprod]
      _ ≤ X * ((factor : ℝ) * denom) := mul_le_mul hmx hratio (Nat.cast_nonneg _) hX.le
      _ = _ := (mul_assoc _ _ _).symm
  refine htest denom (hden.trans hd) hge ⟨_, himage, (grid_image_rank_le proj source).trans
    ((grid_rank_mono (show source ≤ H from inf_le_right)).trans hr), hbound.trans ?_, hextra⟩
  exact (le_mul_of_one_le_left (grid_pos hsource).le hmreal).trans hcost.le

theorem transfer_success {A0 : Grid W} {f0 : W} {p : ℕ}
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hp : Nat.Coprime y P)
    (hA : A ⊆ U \ G.retained) (hy : y ∈ A) (hpos : 0 < y)
    (T : V →ₗ[ℝ] W) (hsmall : smallMap T 1) (hA0 : locallyFiniteGrid A0) (hf0 : f0 ∈ A0)
    (hmap : gridImage T (rowBase G A y) ≤ A0) (haxis : T (axisVec G) = (p : ℝ) • f0)
    (hfactor : 1 ≤ p) (hX : 0 < X) (_hY : 0 < Y) (hsize : X * (p : ℝ) * Y ≤ y)
    (htest : bgTestPasses A0 f0 r X Y y) : rowSuccess G A r X y := by
  intro H hH hr
  rw [rowOrder, rowExtGrid_eq_addFraction hpair hp hA hy hpos]
  rw [rowExtGrid_eq_addFraction hpair hp hA hy hpos] at hH
  exact grid_transfer_residue (rowBase_finite G A y) hA0 (axisVec_mem G _) hf0 T hsmall hmap
    haxis hfactor hpos hX hsize htest hH hr

omit [FiniteDimensional ℝ V] in
theorem block_line_finite (point : V) : locallyFiniteGrid (Submodule.span ℤ ({point} : Set V)) := by
  by_cases hzero : point = 0
  · rw [hzero, Submodule.span_zero_singleton]
    exact grid_bot_finite
  intro radius
  let bound := radius / ‖point‖
  refine ((Set.finite_Icc ⌈-bound⌉ ⌊bound⌋).image (fun coeff : ℤ => coeff • point)).subset ?_
  rintro vec ⟨hvec, hnorm⟩
  obtain ⟨coeff, rfl⟩ := Submodule.mem_span_singleton.mp hvec
  rw [norm_zsmul ℝ, Real.norm_eq_abs] at hnorm
  have habs := abs_le.mp ((le_div_iff₀ (norm_pos_iff.mpr hzero)).mpr hnorm)
  exact ⟨coeff, ⟨Int.ceil_le.mpr habs.1, Int.le_floor.mpr habs.2⟩, rfl⟩

theorem block_line_lower {point : V} {H : Grid V} (hne : H ≠ ⊥)
    (hle : H ≤ Submodule.span ℤ ({point} : Set V)) : ‖point‖ ≤ covol H := by
  have hn : point ≠ 0 := by
    intro heq
    rw [heq, Submodule.span_zero_singleton] at hle
    exact hne (le_bot_iff.mp hle)
  have hrank : 0 < gridRank H := Nat.pos_of_ne_zero (mt grid_rank_zero_iff.mp hne)
  have heq := Submodule.eq_of_le_of_finrank_le (grid_hull_mono hle)
    ((grid_line_rank hn).le.trans hrank)
  have hfin := block_line_finite point
  obtain ⟨hi, hvol⟩ := grid_index_mul hfin hle heq
  rw [hvol, grid_line_covol hfin (Submodule.subset_span (Set.mem_singleton point)) hn]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hi)

abbrev CarrySpace (V : Type) (C : Finset ℕ) := PiLp 2 (fun _ : Option ↥C => V)

abbrev InitSpace (Q : Finset ℕ) := PiLp 2 (fun _ : Option ↥Q => ℝ)

def blockPoint (C : Finset ℕ) (first : V) (cols : ℕ → V) : CarrySpace V C :=
  WithLp.toLp 2 (fun idx => match idx with
    | none => first
    | some digit => cols digit.val)

def blockAxis (C : Finset ℕ) (step : V) : CarrySpace V C := PiLp.single 2 none step

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem blockAxis_none (C : Finset ℕ) (step : V) : blockAxis C step none = step :=
  PiLp.single_eq_same _ _ _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem blockAxis_some (step : V) (digit : ↥C) : blockAxis C step (some digit) = 0 :=
  PiLp.single_eq_of_ne _ (by simp) _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem blockAxis_norm (C : Finset ℕ) (step : V) : ‖blockAxis C step‖ = ‖step‖ :=
  PiLp.norm_single _ _ _ _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem blockPoint_norm (C : Finset ℕ) (first : V) (cols : ℕ → V) :
    ‖blockPoint C first cols‖ ^ 2 = ‖first‖ ^ 2 + ∑ digit ∈ C, ‖cols digit‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, ← Finset.sum_coe_sort C (fun digit => ‖cols digit‖ ^ 2)]
  rfl

def blockAmbient (C : Finset ℕ) (cells : Option ↥C → Grid V) : Grid (CarrySpace V C) :=
  integerBlock {vec | ∀ idx, vec idx ∈ cells idx} (fun idx => (cells idx).zero_mem)
    (fun ha hb idx => (cells idx).add_mem (ha idx) (hb idx))
    (fun coeff _ ha idx => (cells idx).smul_mem coeff (ha idx))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem blockAmbient_finite {cells : Option ↥C → Grid V}
    (hfin : ∀ idx, locallyFiniteGrid (cells idx)) : locallyFiniteGrid (blockAmbient C cells) := by
  intro radius
  apply Set.Finite.of_finite_image (f := WithLp.ofLp) _ (WithLp.ofLp_injective 2).injOn
  refine (Set.Finite.pi' (t := fun idx => {vec : V | vec ∈ cells idx ∧ ‖vec‖ ≤ radius})
    (fun idx => hfin idx radius)).subset ?_
  rintro _ ⟨vec, ⟨hvec, hnorm⟩, rfl⟩ idx
  exact ⟨hvec idx, (PiLp.norm_apply_le vec idx).trans hnorm⟩

def blockGraph (C : Finset ℕ) (step : V) (cols : ℕ → Grid (ℤ × V)) : Grid (ℤ × CarrySpace V C) := by
  refine integerBlock {entry | entry.2 none = (entry.1 : ℝ) • step ∧
    ∀ digit : ↥C, (entry.1, entry.2 (some digit)) ∈ cols digit.val} ?_ ?_ ?_
  · refine ⟨?_, fun digit => (cols digit.val).zero_mem⟩
    simp
  · rintro ⟨first, left⟩ ⟨second, right⟩ ⟨hl, hleft⟩ ⟨hr, hright⟩
    refine ⟨?_, fun digit => (cols digit.val).add_mem (hleft digit) (hright digit)⟩
    change left none + right none = ((first + second : ℤ) : ℝ) • step
    rw [Int.cast_add, add_smul, hl, hr]
  · rintro coeff ⟨label, vec⟩ ⟨hfirst, hcols⟩
    refine ⟨?_, fun digit => (cols digit.val).smul_mem coeff (hcols digit)⟩
    change coeff • vec none = ((coeff * label : ℤ) : ℝ) • step
    rw [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul, hfirst]

omit [FiniteDimensional ℝ V] in
theorem blockGraph_turn {step : V} {cols : ℕ → Grid (ℤ × V)} {label : ℕ}
    (hzero : ∀ digit ∈ C, ((label : ℤ), (0 : V)) ∈ cols digit) :
    ((label : ℤ), (label : ℝ) • blockAxis C step) ∈ blockGraph C step cols := by
  change ((label : ℝ) • blockAxis C step) none = ((label : ℤ) : ℝ) • step ∧
    ∀ digit : ↥C, ((label : ℤ), ((label : ℝ) • blockAxis C step) (some digit)) ∈ cols digit.val
  constructor
  · rw [PiLp.smul_apply, blockAxis_none, Int.cast_natCast]
  · intro digit
    rw [PiLp.smul_apply, blockAxis_some, smul_zero]
    exact hzero digit.val digit.property

def blockDigitGrid (U : Finset ℕ) (P : ℕ) (C retained : Finset ℕ) (step : V)
    (cols : ℕ → Grid (ℤ × V)) (cells : ℕ → Grid V) (hret : retained ⊆ U) (hne : step ≠ 0)
    (hfin : ∀ digit ∈ C, locallyFiniteGrid (cells digit))
    (hcol : ∀ digit ∈ C, ∀ label vec, (label, vec) ∈ cols digit → vec ∈ cells digit)
    (hfull : ∀ digit ∈ C, (↑(P * prodOf U), (0 : V)) ∈ cols digit)
    (hfree : ∀ w ∈ U, w ∉ retained → ∀ digit ∈ C, (↑(P * prodOf (U.erase w)), (0 : V)) ∈ cols digit) :
    DigitGrid U P (CarrySpace V C) where
  retained := retained
  subset_pool := hret
  stepVec := blockAxis C step
  step_ne := by
    apply norm_pos_iff.mp
    rw [blockAxis_norm]
    exact norm_pos_iff.mpr hne
  graph := blockGraph C step cols
  unique_label := by
    intro first second vec hfirst hsecond
    exact Int.cast_injective (α := ℝ) ((smul_left_inj hne).mp (hfirst.1.symm.trans hsecond.1))
  step_bound := by
    intro label vec hvec
    have eq : vec none = (label : ℝ) • step := hvec.1
    rw [blockAxis_norm, ← Real.norm_eq_abs, ← norm_smul, ← eq]
    exact PiLp.norm_apply_le vec none
  bounded_points := by
    let allCells : Option ↥C → Grid V := fun idx => match idx with
      | none => Submodule.span ℤ ({step} : Set V)
      | some digit => cells digit.val
    refine ⟨blockAmbient C allCells, blockAmbient_finite ?_, ?_⟩
    · rintro (_ | digit)
      · exact block_line_finite step
      · exact hfin digit.val digit.property
    · rintro label vec hvec (_ | digit)
      · refine Submodule.mem_span_singleton.mpr ⟨label, ?_⟩
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact hvec.1.symm
      · exact hcol digit.val digit.property label _ (hvec.2 digit)
  full_turn := blockGraph_turn hfull
  free_turn := fun w hw hn => blockGraph_turn (hfree w hw hn)

theorem block_product_cost {L : Grid (CarrySpace V C)} {axis : CarrySpace V C}
    (hfin : locallyFiniteGrid L) (haxis : ∀ digit : ↥C, axis (some digit) = 0)
    (cells : ℕ → Grid V) (cost : ℕ → ℝ) (base : ℝ)
    (hfinite : ∀ digit ∈ C, locallyFiniteGrid (cells digit))
    (hcols : ∀ vec ∈ L, ∀ digit : ↥C, vec (some digit) ∈ cells digit.val)
    (hcost : ∀ digit ∈ C, ∀ H ≤ cells digit, 0 ≤ cost digit ∧ cost digit ≤ covol H)
    (hbase : ∀ H ≤ L, axis ∈ realHull H → (∀ vec ∈ H, ∀ digit : ↥C, vec (some digit) = 0) →
      base ≤ covol H) : throughCost L axis (base * ∏ digit ∈ C, cost digit) := by
  have bound : ∀ active : Finset ↥C, ∀ H ≤ L, axis ∈ realHull H →
      (∀ vec ∈ H, ∀ digit : ↥C, digit ∉ active → vec (some digit) = 0) →
      base * ∏ digit ∈ active, cost digit.val ≤ covol H := by
    intro active
    induction active using Finset.induction_on with
    | empty =>
      intro H hH hmem hzero
      rw [Finset.prod_empty, mul_one]
      exact hbase H hH hmem (fun vec hv digit => hzero vec hv digit (Finset.notMem_empty _))
    | @insert digit rest hrest ih =>
      intro H hH hmem hzero
      let proj : CarrySpace V C →ₗ[ℝ] V := PiLp.projₗ 2 (fun _ : Option ↥C => V) (some digit)
      let kernel := H ⊓ proj.ker.restrictScalars ℤ
      have hsmall : smallMap proj 1 := by
        intro vec
        rw [one_mul]
        exact PiLp.norm_apply_le vec (some digit)
      have hsub : gridImage proj H ≤ cells digit.val := by
        rintro _ ⟨vec, hv, rfl⟩
        exact hcols vec (hH hv) digit
      have himage := grid_down (hfinite digit.val digit.property) hsub
      have hlocal := grid_down hfin hH
      have hker : locallyFiniteGrid kernel := grid_down hlocal inf_le_left
      have hax : axis ∈ realHull kernel := by
        rw [show kernel = H ⊓ proj.ker.restrictScalars ℤ from rfl, grid_hull_kernel proj hlocal himage]
        exact ⟨hmem, haxis digit⟩
      have hremain : ∀ vec ∈ kernel, ∀ idx : ↥C, idx ∉ rest → vec (some idx) = 0 := by
        intro vec hv idx hidx
        by_cases heq : idx = digit
        · subst idx
          exact hv.2
        · exact hzero vec hv.1 idx (by simp [heq, hidx])
      have hlower := ih kernel (le_trans inf_le_left hH) hax hremain
      have hvol := grid_image_volume proj hlocal himage hsmall
      rw [one_pow, one_mul, le_div_iff₀ (grid_pos hker)] at hvol
      obtain ⟨hc, hle⟩ := hcost digit.val digit.property _ hsub
      rw [Finset.prod_insert hrest, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hlower hc).trans
        ((mul_le_mul_of_nonneg_right hle (grid_pos hker).le).trans hvol)
  intro H hH hmem
  rw [← Finset.prod_coe_sort C cost]
  exact bound Finset.univ H hH hmem (by simp)

theorem axisVec_ne (G : DigitGrid U P V) (hP : 0 < P) (hU : ∀ w ∈ U, 0 < w) : axisVec G ≠ 0 :=
  smul_ne_zero (Nat.cast_pos.mpr (Nat.mul_pos hP (prodOf_pos hU))).ne' G.step_ne

theorem block_throughCost (state : DigitGrid U P (CarrySpace V C)) (A : Finset ℕ)
    (step : V) (factor : ℕ) (cells : ℕ → Grid V) (cost : ℕ → ℝ)
    (hP : 0 < P) (hU : ∀ w ∈ U, 0 < w) (hstep : state.stepVec = blockAxis C step)
    (hfirst : ∀ label vec, (label, vec) ∈ state.graph → vec none = (label : ℝ) • step)
    (hfinite : ∀ digit ∈ C, locallyFiniteGrid (cells digit))
    (hcols : ∀ label vec, (label, vec) ∈ state.graph →
      ∀ digit : ↥C, vec (some digit) ∈ cells digit.val)
    (hcost : ∀ digit ∈ C, ∀ H ≤ cells digit, 0 ≤ cost digit ∧ cost digit ≤ covol H)
    (hdiv : ∀ label vec, (label, vec) ∈ state.graph → vec ∈ freeGrid state A →
      (∀ digit : ↥C, vec (some digit) = 0) → (factor : ℤ) ∣ label) :
    throughCost (freeGrid state A) (axisVec state) ((factor : ℝ) * ‖step‖ * ∏ digit ∈ C, cost digit) := by
  have hzero : ∀ digit : ↥C, axisVec state (some digit) = 0 := by
    intro digit
    rw [axisVec, hstep, PiLp.smul_apply, blockAxis_some, smul_zero]
  refine block_product_cost (freeGrid_locallyFinite state A) hzero cells cost _ hfinite ?_ hcost ?_
  · rintro vec ⟨label, hl, _⟩ digit
    exact hcols label vec hl digit
  intro H hH hmem hbase
  have hne : H ≠ ⊥ := by
    intro heq
    rw [heq, grid_hull_bot, Submodule.mem_bot] at hmem
    exact axisVec_ne state hP hU hmem
  have hline : H ≤ Submodule.span ℤ ({(factor : ℝ) • blockAxis C step} : Set (CarrySpace V C)) := by
    intro vec hv
    obtain ⟨label, hl, hd⟩ := hH hv
    obtain ⟨coeff, heq⟩ := hdiv label vec hl ⟨label, hl, hd⟩ (hbase vec hv)
    refine Submodule.mem_span_singleton.mpr ⟨coeff, ?_⟩
    have hlabel : (coeff : ℝ) * factor = label := by rw [mul_comm, heq, Int.cast_mul, Int.cast_natCast]
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, hlabel]
    apply PiLp.ext
    rintro (_ | digit)
    · rw [PiLp.smul_apply, blockAxis_none, hfirst label vec hl]
    · rw [PiLp.smul_apply, blockAxis_some, smul_zero, hbase vec hv digit]
  have hlow := block_line_lower hne hline
  rwa [norm_smul, Real.norm_natCast, blockAxis_norm] at hlow

def initColumn (c : ℕ → ℤ) (rad : ℝ) (digit : ℕ) : Grid (ℤ × ℝ) := by
  refine integerBlock {entry | ∃ coeff : ℤ, entry.2 = rad * coeff / digit ∧
    entry.1 ≡ c digit * coeff [ZMOD (digit : ℤ)]}
    ⟨0, by simp, by simp⟩ ?_ ?_
  · rintro ⟨label, left⟩ ⟨other, right⟩ ⟨first, hl, hcong⟩ ⟨second, hr, heq⟩
    dsimp only at hl hr
    refine ⟨first + second, ?_, ?_⟩
    · change left + right = _
      rw [hl, hr, Int.cast_add, mul_add, add_div]
    · rw [mul_add]
      exact hcong.add heq
  · rintro mult ⟨label, val⟩ ⟨coeff, hv, hcong⟩
    dsimp only at hv
    refine ⟨mult * coeff, ?_, ?_⟩
    · change mult • val = _
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, hv, Int.cast_mul]
      ring
    · rw [mul_left_comm (c digit)]
      exact hcong.mul_left mult

def initCell (rad : ℝ) (digit : ℕ) : Grid ℝ := Submodule.span ℤ ({rad / digit} : Set ℝ)

theorem initColumn_mem {c : ℕ → ℤ} {rad val : ℝ}
    (hmem : (z, val) ∈ initColumn c rad y) : val ∈ initCell rad y := by
  obtain ⟨coeff, hv, _⟩ := hmem
  dsimp only at hv
  refine Submodule.mem_span_singleton.mpr ⟨coeff, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, hv]
  ring

theorem initColumn_turn (c : ℕ → ℤ) (rad : ℝ) (mult : ℕ) (hy : y ∈ Q) :
    (↑(prodOf Q * mult), (0 : ℝ)) ∈ initColumn c rad y := by
  refine ⟨0, by simp, ?_⟩
  rw [mul_zero, Int.modEq_zero_iff_dvd]
  change (y : ℤ) ∣ ↑(prodOf Q * mult)
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_left (dvd_prodOf hy) _

def initDigitGrid (Q U : Finset ℕ) (c : ℕ → ℤ) (lam rad : ℝ)
    (hlam : 0 < lam) (hU : ∀ w ∈ U, 0 < w) : DigitGrid U (prodOf Q) (InitSpace Q) :=
  blockDigitGrid U (prodOf Q) Q ∅ (lam / prodOf U) (initColumn c rad) (initCell rad)
    (Finset.empty_subset _) (div_pos hlam (Nat.cast_pos.mpr (prodOf_pos hU))).ne'
    (fun _ _ => block_line_finite _) (fun _ _ _ _ hmem => initColumn_mem hmem)
    (fun _ hd => initColumn_turn c rad _ hd) (fun _ _ _ _ hd => initColumn_turn c rad _ hd)

section Initial

variable {lam rad : ℝ} {c : ℕ → ℤ}

theorem init_retained (Q : Finset ℕ) (c : ℕ → ℤ) (rad : ℝ)
    (hlam : 0 < lam) (hU : ∀ w ∈ U, 0 < w) :
    (initDigitGrid Q U c lam rad hlam hU).retained = ∅ := rfl

theorem init_stepVec (Q : Finset ℕ) (c : ℕ → ℤ) (rad : ℝ)
    (hlam : 0 < lam) (hU : ∀ w ∈ U, 0 < w) :
    (initDigitGrid Q U c lam rad hlam hU).stepVec = blockAxis Q (lam / prodOf U) := rfl

theorem init_graph_iff {vec : InitSpace Q} {hlam : 0 < lam} {hU : ∀ w ∈ U, 0 < w} :
    (z, vec) ∈ (initDigitGrid Q U c lam rad hlam hU).graph ↔
      vec none = lam * z / prodOf U ∧ ∀ digit : ↥Q, ∃ coeff : ℤ,
        vec (some digit) = rad * coeff / digit.val ∧ z ≡ c digit.val * coeff [ZMOD (digit.val : ℤ)] := by
  rw [show lam * z / prodOf U = (z : ℝ) • (lam / prodOf U) by rw [smul_eq_mul]; ring]
  rfl

theorem init_axis_norm (Q : Finset ℕ) (c : ℕ → ℤ) (rad : ℝ)
    (hlam : 0 < lam) (hU : ∀ w ∈ U, 0 < w) :
    ‖axisVec (initDigitGrid Q U c lam rad hlam hU)‖ = (prodOf Q : ℝ) * lam := by
  have hpos : (0 : ℝ) < prodOf U := Nat.cast_pos.mpr (prodOf_pos hU)
  rw [axisVec, norm_smul, Real.norm_natCast, init_stepVec, blockAxis_norm, Real.norm_eq_abs,
    abs_of_pos (div_pos hlam hpos), Nat.cast_mul]
  field_simp

theorem init_horizontal {T : Finset ℕ} (hU : ∀ w ∈ U, 0 < w) (hT : T ⊆ U) (lam : ℝ) (l : ℕ) :
    lam * ((↑l * ↑(prodOf (U \ T)) : ℤ) : ℝ) / prodOf U = lam * l / prodOf T := by
  have hpos : (0 : ℝ) < prodOf (U \ T) := Nat.cast_pos.mpr
    (prodOf_pos fun _ hw => hU _ (Finset.sdiff_subset hw))
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← prodOf_sdiff hT, ← mul_assoc]
  rw [mul_comm (prodOf (U \ T) : ℝ), mul_div_mul_right _ _ hpos.ne']

theorem clue_short_vector {T : Finset ℕ} {l L m : ℕ} {v : ℕ → ℤ}
    (hlam : 0 < lam) (hrad : 0 < rad) (hU : ∀ w ∈ U, 0 < w) (hQ : ∀ w ∈ Q, 0 < w)
    (hT : T ⊆ U) (_hl : 1 ≤ l) (hL : l ≤ L)
    (hcong : ∀ q ∈ Q, (l : ℤ) * prodOf (U \ T) ≡ c q * v q [ZMOD (q : ℤ)])
    (hsmall : ∀ q ∈ Q, |(v q : ℝ)| ≤ (q : ℝ) * (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) :
    ∃ vec ∈ freeGrid (initDigitGrid Q U c lam rad hlam hU) T,
      ((l : ℤ) * prodOf (U \ T), vec) ∈ (initDigitGrid Q U c lam rad hlam hU).graph ∧
      ‖vec‖ ^ 2 ≤ (lam * L / prodOf T) ^ 2 + (Q.card : ℝ) * rad ^ 2 *
        ((m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 := by
  let scale := (m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)
  let cols := fun q : ℕ => rad * v q / q
  let vec := blockPoint Q (lam * l / prodOf T) cols
  have hgraph : ((l : ℤ) * prodOf (U \ T), vec) ∈ (initDigitGrid Q U c lam rad hlam hU).graph := by
    refine init_graph_iff.mpr ⟨(init_horizontal hU hT lam l).symm, ?_⟩
    exact fun digit => ⟨v digit.val, rfl, hcong digit.val digit.property⟩
  refine ⟨vec, ⟨_, hgraph, ?_⟩, hgraph, ?_⟩
  · rw [init_retained, Finset.empty_union]
    exact dvd_mul_left _ _
  have hcol : ∀ q ∈ Q, ‖cols q‖ ^ 2 ≤ rad ^ 2 * scale ^ 2 := by
    intro q hq
    have hpos : (0 : ℝ) < q := Nat.cast_pos.mpr (hQ q hq)
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp only [cols]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hrad, abs_of_pos hpos, div_le_iff₀ hpos,
      mul_assoc, mul_comm scale]
    exact mul_le_mul_of_nonneg_left (hsmall q hq) hrad.le
  dsimp only [vec]
  rw [blockPoint_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ lam * l / prodOf T)]
  apply add_le_add
  · gcongr
  · have hsum := Finset.sum_le_card_nsmul Q (fun q => ‖cols q‖ ^ 2) _ hcol
    rw [nsmul_eq_mul, ← mul_assoc] at hsum
    exact hsum

theorem initCell_cost (hrad : 0 < rad) (hy : 0 < y) (hbound : rad ≤ (y : ℝ))
    (H : Grid ℝ) (hH : H ≤ initCell rad y) : 0 ≤ rad / y ∧ rad / y ≤ covol H := by
  have hyreal : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hpos := div_pos hrad hyreal
  refine ⟨hpos.le, ?_⟩
  by_cases hzero : H = ⊥
  · rw [hzero, grid_empty, div_le_one hyreal]
    exact hbound
  · simpa only [Real.norm_eq_abs, abs_of_pos hpos] using block_line_lower hzero hH

theorem init_pure_label {vec : InitSpace Q} {hlam : 0 < lam} {hU : ∀ w ∈ U, 0 < w}
    (hrad : 0 < rad) (hQ : ∀ w ∈ Q, 0 < w) (hdisj : Disjoint Q U)
    (hpair : ((Q ∪ U : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime)
    (hgraph : (z, vec) ∈ (initDigitGrid Q U c lam rad hlam hU).graph)
    (hfree : vec ∈ freeGrid (initDigitGrid Q U c lam rad hlam hU) A)
    (hzero : ∀ digit : ↥Q, vec (some digit) = 0) : (↑(prodOf Q * prodOf (U \ A)) : ℤ) ∣ z := by
  have hd := freeGrid_label hgraph hfree
  rw [init_retained, Finset.empty_union] at hd
  have hcop := prodOf_coprime hpair (A := Q) (B := U \ A) Finset.subset_union_left
    (Finset.sdiff_subset.trans Finset.subset_union_right) (hdisj.mono_right Finset.sdiff_subset)
  rw [Nat.cast_mul]
  refine hcop.isCoprime.mul_dvd (prodOf_dvd_label hpair Finset.subset_union_left ?_) hd
  intro q hq
  obtain ⟨coeff, hval, hcong⟩ := (init_graph_iff.mp hgraph).2 ⟨q, hq⟩
  have heq : rad * (coeff : ℝ) / q = 0 := hval.symm.trans (hzero _)
  have hpos : (0 : ℝ) < q := Nat.cast_pos.mpr (hQ q hq)
  have hc : coeff = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp
    ((div_eq_zero_iff.mp heq).resolve_right hpos.ne')).resolve_left hrad.ne')
  rw [hc, mul_zero, Int.modEq_zero_iff_dvd] at hcong
  exact hcong

theorem init_throughCost (c : ℕ → ℤ) (hlam : 0 < lam) (hrad : 0 < rad)
    (hU : ∀ w ∈ U, 0 < w) (hQ : ∀ w ∈ Q, 0 < w) (hdisj : Disjoint Q U)
    (hpair : ((Q ∪ U : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime)
    (hbound : ∀ q ∈ Q, rad ≤ (q : ℝ)) (hA : A ⊆ U) :
    throughCost (freeGrid (initDigitGrid Q U c lam rad hlam hU) A)
      (axisVec (initDigitGrid Q U c lam rad hlam hU)) (lam * rad ^ Q.card / prodOf A) := by
  have hprod : (0 : ℝ) < prodOf Q := Nat.cast_pos.mpr (prodOf_pos hQ)
  have hout : (0 : ℝ) < prodOf (U \ A) := Nat.cast_pos.mpr
    (prodOf_pos fun _ hw => hU _ (Finset.sdiff_subset hw))
  have hpool : (0 : ℝ) < prodOf U := Nat.cast_pos.mpr (prodOf_pos hU)
  have heq : (↑(prodOf Q * prodOf (U \ A)) : ℝ) * ‖lam / (prodOf U : ℝ)‖ *
      (∏ digit ∈ Q, rad / (digit : ℝ)) = lam * rad ^ Q.card / prodOf A := by
    rw [Nat.cast_mul, Real.norm_eq_abs, abs_of_pos (div_pos hlam hpool), Finset.prod_div_distrib,
      Finset.prod_const, ← Nat.cast_prod, ← prodOf_sdiff hA]
    change (prodOf Q : ℝ) * prodOf (U \ A) * (lam / (prodOf (U \ A) * (prodOf A : ℝ))) *
      (rad ^ Q.card / prodOf Q) = _
    field_simp
  rw [← heq]
  exact block_throughCost (initDigitGrid Q U c lam rad hlam hU) A (lam / prodOf U)
    (prodOf Q * prodOf (U \ A)) (initCell rad) (fun digit => rad / digit) (prodOf_pos hQ) hU rfl
    (fun _ _ hgraph => hgraph.1) (fun _ _ => block_line_finite _)
    (fun _ _ hgraph digit => initColumn_mem (hgraph.2 digit))
    (fun digit hd => initCell_cost hrad (hQ digit hd) (hbound digit hd))
    (fun _ _ hgraph hfree hzero => init_pure_label hrad hQ hdisj hpair hgraph hfree hzero)

end Initial

def blockScaled (L : Grid V) (t : ℝ) : Grid V := gridImage (t • LinearMap.id) L

omit [FiniteDimensional ℝ V] in
theorem blockScaled_finite {L : Grid V} (hL : locallyFiniteGrid L) (ht : 0 < t) :
    locallyFiniteGrid (blockScaled L t) := by
  intro radius
  refine ((hL (radius / t)).image (fun vec => t • vec)).subset ?_
  rintro _ ⟨⟨vec, hv, rfl⟩, hnorm⟩
  refine ⟨vec, ⟨hv, ?_⟩, rfl⟩
  change ‖t • vec‖ ≤ radius at hnorm
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm, ← le_div_iff₀ ht] at hnorm

theorem blockScaled_cost {L H : Grid V} {cost : ℝ} (hL : locallyFiniteGrid L)
    (ht : 0 < t) (htop : t ≤ 1) (hrank : gridRank L ≤ r)
    (hlower : ∀ sub ≤ L, cost ≤ covol sub) (hH : H ≤ blockScaled L t) :
    t ^ r * cost ≤ covol H := by
  let back : V →ₗ[ℝ] V := t⁻¹ • LinearMap.id
  have hsmall : smallMap back t⁻¹ := by
    intro vec
    change ‖t⁻¹ • vec‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have hsub : gridImage back H ≤ L := by
    rintro _ ⟨vec, hv, rfl⟩
    obtain ⟨original, horig, rfl⟩ := hH hv
    change t⁻¹ • t • original ∈ L
    rwa [inv_smul_smul₀ ht.ne']
  have hker : H ⊓ back.ker.restrictScalars ℤ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun vec hv => ?_
    have heq : t⁻¹ • vec = 0 := hv.2
    exact (smul_eq_zero.mp heq).resolve_left (inv_pos.mpr ht).ne'
  have hfin := grid_down hL hsub
  have hvol := grid_image_volume back (grid_down (blockScaled_finite hL ht) hH) hfin hsmall
  rw [hker, grid_empty, div_one, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos ht _), mul_comm] at hvol
  exact (mul_le_mul_of_nonneg_left (hlower _ hsub) (pow_pos ht _).le).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le htop
      ((grid_rank_mono hsub).trans hrank)) (grid_pos hfin).le).trans hvol)

def carryColumn (G : DigitGrid U P V) (A : Finset ℕ) (t R0 : ℝ) (y : ℕ) : Grid (ℤ × V) := by
  refine integerBlock {entry | ∃ vec label, (label, vec) ∈ G.graph ∧ vec ∈ shortLiftGrid G A R0 y ∧
    label ≡ entry.1 [ZMOD (y : ℤ)] ∧ entry.2 = t • rowCleanMap G A y vec} ?_ ?_ ?_
  · exact ⟨0, 0, G.graph.zero_mem, (shortLiftGrid G A R0 y).zero_mem, Int.ModEq.refl _, by simp⟩
  · rintro ⟨first, left⟩ ⟨second, right⟩ ⟨vec, label, hvec, hv, hfirst, hl⟩
      ⟨other, digit, hother, ho, hsecond, hr⟩
    refine ⟨vec + other, label + digit, G.graph.add_mem hvec hother,
      (shortLiftGrid G A R0 y).add_mem hv ho, hfirst.add hsecond, ?_⟩
    dsimp only at hl hr
    change left + right = _
    rw [hl, hr, map_add, smul_add]
  · rintro coeff ⟨first, coord⟩ ⟨vec, label, hvec, hv, hfirst, hcoord⟩
    refine ⟨coeff • vec, coeff * label, G.graph.smul_mem coeff hvec,
      (shortLiftGrid G A R0 y).smul_mem coeff hv, hfirst.mul_left coeff, ?_⟩
    dsimp only at hcoord
    change coeff • coord = _
    rw [hcoord, map_zsmul, smul_comm]

theorem carryColumn_mem {coord : V} (hmem : (z, coord) ∈ carryColumn G A t R0 y) :
    coord ∈ blockScaled (shortProjGrid G A R0 y) t := by
  obtain ⟨vec, _, _, hv, _, hcoord⟩ := hmem
  exact ⟨rowCleanMap G A y vec, ⟨vec, hv, rfl⟩, hcoord.symm⟩

theorem carryColumn_turn (G : DigitGrid U P V) (A : Finset ℕ) (t R0 : ℝ)
    {pool : Finset ℕ} (hy : y ∈ pool) : (↑(P * prodOf pool), (0 : V)) ∈ carryColumn G A t R0 y := by
  refine ⟨0, 0, G.graph.zero_mem, (shortLiftGrid G A R0 y).zero_mem, ?_, by simp⟩
  apply Int.ModEq.symm
  rw [Int.modEq_zero_iff_dvd]
  change (y : ℤ) ∣ ↑(P * prodOf pool)
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_prodOf hy) _

def carryDigitGrid (G : DigitGrid U P V) (A C : Finset ℕ) (t R0 : ℝ) (ht : 0 < t) (hC : C ⊆ U) :
    DigitGrid U P (CarrySpace V C) :=
  blockDigitGrid U P C (G.retained ∪ C) (t • G.stepVec) (carryColumn G A t R0)
    (fun digit => blockScaled (shortProjGrid G A R0 digit) t) (Finset.union_subset G.subset_pool hC)
    (smul_ne_zero ht.ne' G.step_ne)
    (fun digit _ => blockScaled_finite (shortProj_finite G A R0 digit) ht)
    (fun _ _ _ _ hmem => carryColumn_mem hmem)
    (fun _ hd => carryColumn_turn G A t R0 (hC hd))
    (fun _ _ hn _ hd => carryColumn_turn G A t R0 (Finset.mem_erase.mpr
      ⟨fun heq => hn (Finset.mem_union_right _ (heq ▸ hd)), hC hd⟩))

theorem carry_retained (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (ht : 0 < t) (hC : C ⊆ U) :
    (carryDigitGrid G A C t R0 ht hC).retained = G.retained ∪ C := rfl

theorem carry_stepVec (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (ht : 0 < t) (hC : C ⊆ U) :
    (carryDigitGrid G A C t R0 ht hC).stepVec = blockAxis C (t • G.stepVec) := rfl

theorem carry_graph_iff {vec : CarrySpace V C} {ht : 0 < t} {hC : C ⊆ U} :
    (z, vec) ∈ (carryDigitGrid G A C t R0 ht hC).graph ↔
      vec none = (t * (z : ℝ)) • G.stepVec ∧ ∀ digit : ↥C, ∃ orig label,
        (label, orig) ∈ G.graph ∧ orig ∈ shortLiftGrid G A R0 digit.val ∧
        label ≡ z [ZMOD (digit.val : ℤ)] ∧ vec (some digit) = t • rowCleanMap G A digit.val orig := by
  rw [mul_comm t, mul_smul]
  rfl

theorem carry_axis_norm (G : DigitGrid U P V) (A : Finset ℕ) (R0 : ℝ) (ht : 0 < t) (hC : C ⊆ U) :
    ‖axisVec (carryDigitGrid G A C t R0 ht hC)‖ = t * ‖axisVec G‖ := by
  rw [axisVec, axisVec, norm_smul, carry_stepVec, blockAxis_norm, norm_smul, norm_smul,
    Real.norm_eq_abs t, abs_of_pos ht, mul_left_comm]

theorem carry_short_vector (ht : 0 < t) (hC : C ⊆ U) (hCS : C ⊆ S) (hS : S ⊆ A)
    (hgraph : (z,x) ∈ G.graph) (hfree : x ∈ freeGrid G S) (hnorm : ‖x‖ ≤ R0) :
    ∃ vec ∈ freeGrid (carryDigitGrid G A C t R0 ht hC) (S \ C),
      (z,vec) ∈ (carryDigitGrid G A C t R0 ht hC).graph ∧
      ‖vec‖ ^ 2 ≤ t ^ 2 * (‖x‖ ^ 2 + ∑ digit ∈ A, ‖rowCleanMap G A digit x‖ ^ 2) := by
  let first := (t * (z : ℝ)) • G.stepVec
  let cols := fun digit => t • rowCleanMap G A digit x
  let vec := blockPoint C first cols
  have hg : (z, vec) ∈ (carryDigitGrid G A C t R0 ht hC).graph := by
    refine carry_graph_iff.mpr ⟨rfl, ?_⟩
    exact fun digit => ⟨x, z, hgraph, shortLift_mem (freeGrid_mono G hS hfree) hnorm digit.val,
      Int.ModEq.refl _, rfl⟩
  refine ⟨vec, ⟨z, hg, ?_⟩, hg, ?_⟩
  · rw [carry_retained, Finset.union_assoc, Finset.union_sdiff_of_subset hCS]
    exact freeGrid_label hgraph hfree
  have hfirst : ‖first‖ ≤ t * ‖x‖ := by
    rw [show first = (t * (z : ℝ)) • G.stepVec from rfl, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.step_bound z x hgraph) ht.le
  have hsum : (∑ digit ∈ C, ‖rowCleanMap G A digit x‖ ^ 2) ≤
      ∑ digit ∈ A, ‖rowCleanMap G A digit x‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (hCS.trans hS) (fun _ _ _ => sq_nonneg _)
  dsimp only [vec, cols]
  rw [blockPoint_norm, mul_add]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hfirst 2
  · simp_rw [norm_smul, Real.norm_eq_abs t, abs_of_pos ht, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

theorem carryColumn_zero_order (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hp : Nat.Coprime y P)
    (hA : A ⊆ U \ G.retained) (hy : y ∈ A) (hpos : 0 < y) (ht : 0 < t)
    (hmem : (z, (0 : V)) ∈ carryColumn G A t R0 y) : (rowOrder G A y : ℤ) ∣ z := by
  obtain ⟨vec, label, hgraph, hlift, hcong, hzero⟩ := hmem
  have heq : rowCleanMap G A y vec = 0 := (smul_eq_zero.mp hzero.symm).resolve_left ht.ne'
  have hd := rowOrder_dvd_label_of_zero hpair hp hA hy hpos hgraph (shortLift_le G A R0 y hlift) heq
  have hdiv := Int.natCast_dvd_natCast.mpr (rowOrder_dvd hpair hp hA hy hpos).2
  exact (hcong.of_dvd hdiv).dvd_iff.mp hd

theorem block_coprime_product {outside : Finset ℕ} {orders : ℕ → ℕ}
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hout : outside ⊆ U) (hC : C ⊆ U)
    (hdisj : Disjoint outside C) (hord : ∀ digit ∈ C, orders digit ∣ digit)
    (hdiv : (prodOf outside : ℤ) ∣ z) (hcols : ∀ digit ∈ C, (orders digit : ℤ) ∣ z) :
    (↑(prodOf outside * ∏ digit ∈ C, orders digit) : ℤ) ∣ z := by
  have hprod : (∏ digit ∈ C, orders digit) ∣ prodOf C :=
    Finset.prod_dvd_prod_of_dvd orders (fun digit => digit) hord
  have hcop := Nat.Coprime.of_dvd_right hprod (prodOf_coprime hpair hout hC hdisj)
  rw [Nat.cast_mul]
  apply hcop.isCoprime.mul_dvd hdiv
  rw [Nat.cast_prod]
  exact Finset.prod_dvd_of_coprime (fun left hl right hr hne =>
    (Nat.Coprime.of_dvd (hord left hl) (hord right hr) (hpair (hC hl) (hC hr) hne)).isCoprime) hcols

theorem carry_pure_label {next : Finset ℕ} {vec : CarrySpace V C} {hpool : C ⊆ U}
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hU : ∀ w ∈ U, 0 < w)
    (hcop : ∀ digit ∈ C, Nat.Coprime digit P) (hA : A ⊆ U \ G.retained) (hC : C ⊆ A)
    (ht : 0 < t) (hgraph : (z,vec) ∈ (carryDigitGrid G A C t R0 ht hpool).graph)
    (hfree : vec ∈ freeGrid (carryDigitGrid G A C t R0 ht hpool) next)
    (hzero : ∀ digit : ↥C, vec (some digit) = 0) :
    (↑(prodOf (U \ (G.retained ∪ C ∪ next)) * ∏ digit ∈ C, rowOrder G A digit) : ℤ) ∣ z := by
  have hd := freeGrid_label hgraph hfree
  rw [carry_retained] at hd
  have hdisj : Disjoint (U \ (G.retained ∪ C ∪ next)) C := Finset.disjoint_left.mpr (by
    intro digit hmem hdigit
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hdigit)))
  refine block_coprime_product hpair Finset.sdiff_subset hpool hdisj (fun digit hmem =>
    (rowOrder_dvd hpair (hcop digit hmem) hA (hC hmem) (hU digit (hpool hmem))).2) hd ?_
  intro digit hmem
  have hcol : (z, vec (some ⟨digit, hmem⟩)) ∈ carryColumn G A t R0 digit := hgraph.2 ⟨digit, hmem⟩
  rw [hzero] at hcol
  exact carryColumn_zero_order hpair (hcop digit hmem) hA (hC hmem) (hU digit (hpool hmem)) ht hcol

theorem carryCell_cost (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hp : Nat.Coprime y P)
    (hA : A ⊆ U \ G.retained) (hy : y ∈ A) (hpos : 0 < y) (ht : 0 < t) (htop : t ≤ 1)
    (hX : 1 ≤ X) (hrank : gridRank (shortProjGrid G A R0 y) ≤ r) (H : Grid V)
    (hH : H ≤ blockScaled (shortProjGrid G A R0 y) t) :
    0 ≤ t ^ r * ((if rowSuccess G A r X y then X else 1) / (rowOrder G A y : ℝ)) ∧
    t ^ r * ((if rowSuccess G A r X y then X else 1) / (rowOrder G A y : ℝ)) ≤ covol H := by
  have hden : (0 : ℝ) < rowOrder G A y := Nat.cast_pos.mpr (rowOrder_dvd hpair hp hA hy hpos).1
  constructor
  · have hgain : 0 ≤ if rowSuccess G A r X y then X else 1 := by split <;> linarith
    exact mul_nonneg (pow_pos ht _).le (div_nonneg hgain hden.le)
  refine blockScaled_cost (shortProj_finite G A R0 y) ht htop hrank ?_ hH
  intro sub hsub
  have hext := hsub.trans (shortProj_le G A R0 y)
  rw [div_le_iff₀ hden, mul_comm]
  split
  · next success => exact success sub hext ((grid_rank_mono hsub).trans hrank)
  · exact rowExt_covol_ge_one hpair hp hA hy hpos hext

omit [FiniteDimensional ℝ V] in
theorem block_cancel_orders {kept : Finset ℕ} (step : V) (r : ℕ) (gain ordersReal : ℕ → ℝ)
    (ht : 0 < t) (hU : ∀ w ∈ U, 0 < w) (hkept : kept ⊆ U)
    (hpos : ∀ digit ∈ C, 0 < ordersReal digit) :
    ((prodOf (U \ kept) : ℝ) * (∏ digit ∈ C, ordersReal digit)) * ‖t • step‖ *
      (∏ digit ∈ C, t ^ r * (gain digit / ordersReal digit)) =
    (t * ‖step‖ * prodOf U / prodOf kept) * t ^ (r * C.card) * ∏ digit ∈ C, gain digit := by
  have hden : 0 < ∏ digit ∈ C, ordersReal digit := Finset.prod_pos hpos
  have hprod : (0 : ℝ) < prodOf kept := Nat.cast_pos.mpr (prodOf_pos fun _ hw => hU _ (hkept hw))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, Finset.prod_mul_distrib, Finset.prod_const,
    ← pow_mul, Finset.prod_div_distrib, ← prodOf_sdiff hkept]
  field_simp

theorem carry_throughCost {next : Finset ℕ}
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hP : 0 < P) (hU : ∀ w ∈ U, 0 < w)
    (hcop : ∀ digit ∈ C, Nat.Coprime digit P) (hA : A ⊆ U \ G.retained) (hC : C ⊆ A)
    (hnext : next ⊆ U \ (G.retained ∪ C)) (ht : 0 < t) (htop : t ≤ 1) (hX : 1 ≤ X)
    (hrank : ∀ digit ∈ C, gridRank (shortProjGrid G A R0 digit) ≤ r) :
    throughCost (freeGrid (carryDigitGrid G A C t R0 ht (hC.trans (hA.trans Finset.sdiff_subset))) next)
      (axisVec (carryDigitGrid G A C t R0 ht (hC.trans (hA.trans Finset.sdiff_subset))))
      ((t * ‖G.stepVec‖ * (prodOf U : ℝ) / prodOf (G.retained ∪ C ∪ next)) * t ^ (r * C.card) *
        ∏ digit ∈ C, if rowSuccess G A r X digit then X else 1) := by
  have hpool : C ⊆ U := hC.trans (hA.trans Finset.sdiff_subset)
  have hkept : G.retained ∪ C ∪ next ⊆ U := Finset.union_subset
    (Finset.union_subset G.subset_pool hpool) (hnext.trans Finset.sdiff_subset)
  let gain := fun digit => if rowSuccess G A r X digit then X else 1
  let orders := fun digit => rowOrder G A digit
  have hpos : ∀ digit ∈ C, (0 : ℝ) < orders digit := fun digit hd => Nat.cast_pos.mpr
    (rowOrder_dvd hpair (hcop digit hd) hA (hC hd) (hU digit (hpool hd))).1
  let factor := prodOf (U \ (G.retained ∪ C ∪ next)) * ∏ digit ∈ C, orders digit
  have heq : (factor : ℝ) * ‖t • G.stepVec‖ * (∏ digit ∈ C, t ^ r * (gain digit / orders digit)) =
      (t * ‖G.stepVec‖ * (prodOf U : ℝ) / prodOf (G.retained ∪ C ∪ next)) * t ^ (r * C.card) *
        ∏ digit ∈ C, gain digit := by
    dsimp only [factor]
    rw [Nat.cast_mul, Nat.cast_prod]
    exact block_cancel_orders G.stepVec r gain (fun digit => (orders digit : ℝ)) ht hU hkept hpos
  rw [← heq]
  exact block_throughCost (carryDigitGrid G A C t R0 ht hpool) next (t • G.stepVec) factor
    (fun digit => blockScaled (shortProjGrid G A R0 digit) t)
    (fun digit => t ^ r * (gain digit / orders digit)) hP hU rfl (fun _ _ hgraph => hgraph.1)
    (fun digit _ => blockScaled_finite (shortProj_finite G A R0 digit) ht)
    (fun _ _ hgraph digit => carryColumn_mem (hgraph.2 digit))
    (fun digit hd => carryCell_cost hpair (hcop digit hd) hA (hC hd) (hU digit (hpool hd)) ht htop
      hX (hrank digit hd))
    (fun _ _ hgraph hfree hzero => carry_pure_label hpair hU hcop hA hC ht hgraph hfree hzero)

end Conjectures.Erdos.P1101
