import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightAdaptedBasis
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightQuotientFubini
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightSuccessiveMinima
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.MinkowskiSecond
section

open Metric Module MeasureTheory Set

open scoped ENNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}

namespace ZLattice

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}

private noncomputable def crossPolytope {n : ℕ} (b : Basis (Fin n) ℝ E) : Set E :=
  b.equivFun ⁻¹' {x : Fin n → ℝ | ∑ i, |x i| < 1}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem crossPolytope_subset {n : ℕ} (b : Basis (Fin n) ℝ E) (hB₀ : Convex ℝ B)
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₁ : ∀ x ∈ B, -x ∈ B) (hb : ∀ j, gauge B (b j) = 1) :
    crossPolytope b ⊆ B := by
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  intro x hx
  have hx' : ∑ i, |b.repr x i| < 1 := hx
  have hg : gauge B x ≤ ∑ i, |b.repr x i| := by
    conv_lhs => rw [← b.sum_repr x]
    refine (gauge_sum_le hB₀ (absorbent_nhds_zero h₀) _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [gauge_smul hbal, hb i, mul_one, Real.norm_eq_abs]
  simpa using mem_smul_of_gauge_lt hB₀ h₀ (hg.trans_lt hx')

private theorem measure_crossPolytope {n : ℕ} (b : Basis (Fin n) ℝ E) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    μ (crossPolytope b) =
      ENNReal.ofReal (2 ^ n / Nat.factorial n) * μ (ZSpan.fundamentalDomain b) := by
  classical
  set K : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∑ i, |x i| < 1} with hK
  set Q : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 with hQ
  have hmK : MeasurableSet K := by
    have : Continuous fun x : Fin n → ℝ ↦ ∑ i, |x i| := by fun_prop
    exact this.measurable measurableSet_Iio
  have hmQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hmeas : Measurable (b.equivFun : E → (Fin n → ℝ)) :=
    (b.equivFun.toLinearMap.continuous_of_finiteDimensional).measurable
  obtain ⟨c, _, hc⟩ := b.equivFun.toLinearMap.exists_map_addHaar_eq_smul_addHaar μ volume
    b.equivFun.surjective
  have hpre : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      μ ((b.equivFun : E → (Fin n → ℝ)) ⁻¹' S) = c * volume S := by
    intro S hS
    rw [← Measure.map_apply hmeas hS]
    change (Measure.map (b.equivFun.toLinearMap : E → (Fin n → ℝ)) μ) S = _
    rw [hc, Measure.smul_apply, smul_eq_mul]
  have hfd : ZSpan.fundamentalDomain b = (b.equivFun : E → (Fin n → ℝ)) ⁻¹' Q := by
    ext x
    simp [ZSpan.fundamentalDomain, hQ, Basis.equivFun_apply]
  have hvolQ : volume Q = 1 := by
    rw [hQ, volume_pi_pi]
    simp
  have hvolK : volume K = ENNReal.ofReal (2 ^ n / Nat.factorial n) := by
    have hKeq : K = {x : Fin n → ℝ | ∑ i, |x i| ^ (1 : ℝ) < 1} := by
      simp only [hK, Real.rpow_one]
    have hΓ2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [hKeq, MeasureTheory.volume_sum_rpow_lt_one (Fin n) (p := 1) le_rfl]
    norm_num [hΓ2, Real.Gamma_nat_eq_factorial n]
  rw [crossPolytope, hpre _ hmK, hfd, hpre _ hmQ, hvolK, hvolQ, mul_one]
  ring

theorem covolume_le_prod_successiveMinimum_mul_measure (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    2 ^ finrank ℝ E / (Nat.factorial (finrank ℝ E)) * covolume L μ ≤
      (∏ i ∈ Finset.range (finrank ℝ E), successiveMinimum L B i) * (μ B).toReal := by
  classical
  set n := finrank ℝ E with hn
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  have hpos : ∀ j : Fin n, 0 < successiveMinimum L B (j : ℕ) :=
    fun j ↦ successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ j.isLt
  have hcard : Fintype.card (Fin n) = finrank ℝ E := by simp [hn]

  set w : Fin n → E := fun j ↦ (successiveMinimum L B (j : ℕ))⁻¹ • v j with hw
  have hwind : LinearIndependent ℝ w :=
    hvind.units_smul fun j : Fin n ↦
      Units.mk0 ((successiveMinimum L B (j : ℕ))⁻¹) (inv_ne_zero (hpos j).ne')
  set b₀ : Basis (Fin n) ℝ E := basisOfLinearIndependentOfCardEqFinrank' w hwind hcard with hb₀
  have hb₀c : ⇑b₀ = w := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hgw : ∀ j, gauge B (b₀ j) = 1 := by
    intro j
    rw [hb₀c, hw, gauge_smul_of_nonneg (inv_nonneg.2 (hpos j).le), hvg j, smul_eq_mul,
      inv_mul_cancel₀ (hpos j).ne']

  have hcardL : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hn]
  set bZ : Basis (Fin n) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcardL) with hbZ
  set bR : Basis (Fin n) ℝ E := bZ.ofZLatticeBasis ℝ L with hbR
  set bv : Basis (Fin n) ℝ E := basisOfLinearIndependentOfCardEqFinrank' v hvind hcard with hbv
  have hbvc : ⇑bv = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

  have hprod : b₀.det ⇑bv = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    have hsm : ⇑bv = fun j : Fin n ↦ successiveMinimum L B (j : ℕ) • b₀ j := by
      funext j
      rw [hbvc, hb₀c, hw, smul_smul, mul_inv_cancel₀ (hpos j).ne', one_smul]
    rw [hsm, b₀.det.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]

  have hint : ∃ m : ℤ, bR.det ⇑bv = (m : ℝ) := by
    refine ⟨bZ.det fun j ↦ (⟨v j, hvL j⟩ : L), ?_⟩
    have hmat : bR.toMatrix ⇑bv
        = (bZ.toMatrix fun j ↦ (⟨v j, hvL j⟩ : L)).map ((↑) : ℤ → ℝ) := by
      ext i j
      rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply, hbvc]
      exact bZ.ofZLatticeBasis_repr_apply ℝ L ⟨v j, hvL j⟩ i
    rw [Basis.det_apply, hmat, Basis.det_apply]
    exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  obtain ⟨m, hm⟩ := hint
  have hne : bR.det ⇑bv ≠ 0 := by
    intro h
    have := Basis.det_mul_det bR bv bR
    rw [h, zero_mul, Basis.det_self] at this
    exact one_ne_zero this.symm
  have hone : (1 : ℝ) ≤ |bR.det ⇑bv| := by
    rw [hm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by simpa [hm] using hne)

  have hchain : b₀.det ⇑bR * bR.det ⇑bv = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    rw [Basis.det_mul_det, hprod]
  have hprodpos : 0 < ∏ j : Fin n, successiveMinimum L B (j : ℕ) :=
    Finset.prod_pos fun j _ ↦ hpos j
  have hdetle : |b₀.det ⇑bR| ≤ ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    have h1 : |b₀.det ⇑bR| * |bR.det ⇑bv| = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
      rw [← abs_mul, hchain, abs_of_pos hprodpos]
    nlinarith [abs_nonneg (b₀.det ⇑bR)]

  have hcov : covolume L μ = |b₀.det ((↑) ∘ bZ)| * μ.real (ZSpan.fundamentalDomain b₀) :=
    covolume_eq_det_mul_measureReal L μ bZ b₀
  have hcoe : ((↑) ∘ bZ : Fin n → E) = ⇑bR := by
    funext j
    rw [hbR, Function.comp_apply, Basis.ofZLatticeBasis_apply]

  have hBfin : μ B ≠ ⊤ := hB₃.measure_lt_top.ne
  have hfdfin : μ (ZSpan.fundamentalDomain b₀) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b₀).measure_lt_top.ne
  have hCB : μ.real (crossPolytope b₀) ≤ μ.real B :=
    measureReal_mono (crossPolytope_subset b₀ hB₀ h₀ hB₁ hgw) hBfin
  have hCvol : μ.real (crossPolytope b₀)
      = 2 ^ n / (Nat.factorial n) * μ.real (ZSpan.fundamentalDomain b₀) := by
    rw [measureReal_def, measureReal_def, measure_crossPolytope b₀ μ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hfdnn : 0 ≤ μ.real (ZSpan.fundamentalDomain b₀) := measureReal_nonneg
  have hkey : 2 ^ n / (Nat.factorial n : ℝ) * μ.real (ZSpan.fundamentalDomain b₀) ≤ μ.real B := by
    rw [← hCvol]; exact hCB
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ successiveMinimum L B i) n] at hdetle hprodpos
  have hfac : (0 : ℝ) < 2 ^ n / (Nat.factorial n) := by positivity
  have hstep : |b₀.det ⇑bR| * (2 ^ n / (Nat.factorial n : ℝ) *
      μ.real (ZSpan.fundamentalDomain b₀)) ≤
      (∏ i ∈ Finset.range n, successiveMinimum L B i) * μ.real B :=
    le_trans (mul_le_mul_of_nonneg_right hdetle (mul_nonneg hfac.le hfdnn))
      (mul_le_mul_of_nonneg_left hkey hprodpos.le)
  rw [hcov, hcoe, ← measureReal_def]
  refine le_trans (le_of_eq ?_) hstep
  ring

theorem pow_successiveMinimum_zero_mul_measure_le [Nontrivial E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₅ : IsCompact B) :
    successiveMinimum L B 0 ^ finrank ℝ E * (μ B).toReal ≤
      2 ^ finrank ℝ E * covolume L μ := by
  set n := finrank ℝ E with hn
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hOpenPos : μ.IsOpenPosMeasure := inferInstance
  have hBpos : 0 < μ.real B := by
    obtain ⟨x, hx⟩ := hB₂
    have : 0 < μ (interior B) := (isOpen_interior).measure_pos μ ⟨x, hx⟩
    have hle : μ (interior B) ≤ μ B := measure_mono interior_subset
    have : 0 < μ B := lt_of_lt_of_le this hle
    rw [measureReal_def]
    exact ENNReal.toReal_pos this.ne' hB₅.measure_lt_top.ne
  have hcovpos : 0 < covolume L μ := covolume_pos L μ
  set c : ℝ := (2 ^ n * covolume L μ / μ.real B) ^ ((n : ℝ)⁻¹) with hc
  have hbase : 0 < 2 ^ n * covolume L μ / μ.real B := by positivity
  have hcpos : 0 < c := Real.rpow_pos_of_pos hbase _
  have hcn : c ^ n = 2 ^ n * covolume L μ / μ.real B :=
    Real.rpow_inv_natCast_pow hbase.le hn0

  have hmeas : μ.real (c • B) = c ^ n * μ.real B := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity), hn]
  have hle : 2 ^ n * covolume L μ ≤ (μ (c • B)).toReal := by
    rw [← measureReal_def, hmeas, hcn, div_mul_cancel₀ _ hBpos.ne']
  have hmin := successiveMinimum_zero_le_one L μ (hB₀.smul c)
    (fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨-y, hB₁ y hy, by simp⟩)
    (hB₅.smul c) (by rw [← hn]; exact hle)
  rw [successiveMinimum_smul L B 0 hcpos] at hmin
  have hlec : successiveMinimum L B 0 ≤ c := by
    rw [inv_mul_le_iff₀ hcpos] at hmin
    simpa using hmin
  have h0 : 0 ≤ successiveMinimum L B 0 :=
    le_of_lt (successiveMinimum_pos L hB₀ hB₁ hB₂ hB₅.isBounded Module.finrank_pos)
  calc successiveMinimum L B 0 ^ n * (μ B).toReal
      ≤ c ^ n * (μ B).toReal :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hlec n) ENNReal.toReal_nonneg
    _ = 2 ^ n * covolume L μ := by
        rw [hcn, ← measureReal_def, div_mul_cancel₀ _ hBpos.ne']

omit [MeasurableSpace E] [BorelSpace E] in

theorem exists_basis_mem_span_int_of_gauge_lt (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ (j : ℕ) (x : E), x ∈ L →
      gauge B x < successiveMinimum L B j →
        x ∈ Submodule.span ℤ
          ((fun i ↦ ((b i : L) : E)) '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  obtain ⟨b, hb⟩ := exists_basis_mem_span_int_of_mem_span_real L rfl (fun i ↦ hvL i) hvind
  exact ⟨b, fun j x hxL hgx ↦ hb j x hxL
    (mem_span_of_gauge_lt_successiveMinimum L hB₀ hB₁ hB₂ hvL hvind hvg hxL hgx)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem existsUnique_of_eq {M N : Submodule ℤ E} (h : M = N) {F : Set E} {x : E}
    (hM : ∃! v : M, (v : E) + x ∈ F) : ∃! v : N, (v : E) + x ∈ F := by
  obtain ⟨u, hu, huq⟩ := hM
  refine ⟨⟨(u : E), h ▸ u.2⟩, hu, fun w hw ↦ ?_⟩
  have hwm : (w : E) ∈ M := h ▸ w.2
  have hwu : (⟨(w : E), hwm⟩ : M) = u := huq _ hw
  exact Subtype.ext (congrArg (fun z : M ↦ (z : E)) hwu)

private theorem exists_fundamentalDomain (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ F : Set E, MeasurableSet F ∧ (∀ x : E, ∃! v : L, (v : E) + x ∈ F) ∧ μ F ≠ ⊤ ∧
      (μ F).toReal = covolume L μ := by
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  set bZ := Module.Free.chooseBasis ℤ L with hbZ
  set bR := bZ.ofZLatticeBasis ℝ L with hbR
  have key : ∀ x : E, ∃! w : L, (w : E) + x ∈ ZSpan.fundamentalDomain bR := fun x ↦
    existsUnique_of_eq (bZ.ofZLatticeBasis_span ℝ)
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR x)
  refine ⟨ZSpan.fundamentalDomain bR, ZSpan.fundamentalDomain_measurableSet bR, key,
    (ZSpan.fundamentalDomain_isBounded bR).measure_lt_top.ne, ?_⟩
  rw [covolume_eq_measure_fundamentalDomain L μ (F := ZSpan.fundamentalDomain bR)
    (MeasureTheory.IsAddFundamentalDomain.mk'
      (ZSpan.fundamentalDomain_measurableSet bR).nullMeasurableSet key), measureReal_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem finrank_span_image_lt_le {m : ℕ} (v : Fin m → E) (j : ℕ) :
    finrank ℝ (Submodule.span ℝ (v '' {i : Fin m | (i : ℕ) < j})) ≤ j := by
  classical
  have himg : v '' {i : Fin m | (i : ℕ) < j}
      = (((Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j)).image v : Finset E) : Set E) := by
    ext x
    simp [Set.mem_image]
  rw [himg]
  refine le_trans (finrank_span_finset_le_card _) (le_trans Finset.card_image_le ?_)
  refine le_trans (Finset.card_le_card_of_injOn (fun i : Fin m ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.2 (by simpa using hi)) Fin.val_injective.injOn) ?_
  simp

theorem prod_successiveMinimum_mul_measure_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (finrank ℝ E), successiveMinimum L B i) * (μ B).toReal ≤
      2 ^ finrank ℝ E * covolume L μ := by
  classical
  obtain ⟨FL, hFLm, hFLfd, hFLfin, hFLcov⟩ := exists_fundamentalDomain L μ
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  set lam : ℕ → ℝ := successiveMinimum L B
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hnpos
  ·
    have hsub : Subsingleton E := by
      rw [← Module.finrank_zero_iff (R := ℝ)]
      exact hn0
    obtain ⟨w, hw, -⟩ := hFLfd 0
    have h0F : (0 : E) ∈ FL := by
      rwa [show (w : E) + (0 : E) = 0 from Subsingleton.elim _ _] at hw
    have hBF : B ⊆ FL := fun x _ ↦ by
      rwa [show x = (0 : E) from Subsingleton.elim _ _]
    rw [hn0]
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero]
    rw [← hFLcov]
    exact ENNReal.toReal_mono hFLfin (measure_mono hBF)

  have hCm : MeasurableSet (interior B) := isOpen_interior.measurableSet
  have hCc : Convex ℝ (interior B) := hB₀.interior
  have hmemC : ∀ t : ℝ, 0 < t → ∀ x : E, x ∈ t • interior B ↔ gauge B x < t := by
    intro t ht x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', ← gauge_lt_one_iff_mem_interior hB₀ h₀,
      gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_lt_one₀ ht]
  have hvol : μ (interior B) = μ B := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc μ B ≤ μ (interior B ∪ frontier B) :=
          measure_mono fun x hx ↦ (em (x ∈ interior B)).imp id fun h ↦ ⟨subset_closure hx, h⟩
      _ ≤ μ (interior B) + μ (frontier B) := measure_union_le _ _
      _ = μ (interior B) := by rw [hB₀.addHaar_frontier μ, add_zero]
  have hAm : ∀ t : ℝ, MeasurableSet (t • interior B) := fun t ↦ hCm.const_smul₀ t

  have hpos : ∀ i, i < finrank ℝ E → 0 < lam i :=
    fun i hi ↦ successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ hi
  have hmono : ∀ i j : ℕ, i ≤ j → j < finrank ℝ E → lam i ≤ lam j :=
    fun i j hij hj ↦ successiveMinimum_le_of_le hij hj hB₀ hB₁ hB₂

  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → Submodule ℤ E, ∀ j, Λ j =
      L ⊓ (Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j})).restrictScalars ℤ :=
    ⟨_, fun _ ↦ rfl⟩
  have hΛle : ∀ j, Λ j ≤ L := fun j ↦ (hΛ j).le.trans inf_le_left
  have hΛdisc : ∀ j, DiscreteTopology (Λ j) := fun j ↦ discreteTopology_of_le (hΛle j)
  have hΛrank : ∀ j, finrank ℤ (Λ j) ≤ j := by
    intro j
    rw [finrank_int_eq_finrank_real (hΛle j)]
    refine le_trans (Submodule.finrank_mono ?_) (finrank_span_image_lt_le v j)
    refine Submodule.span_le.2 fun x hx ↦ ?_
    rw [hΛ j] at hx
    exact (Submodule.mem_inf.1 hx).2
  have hΛ0 : Λ 0 = ⊥ := by
    rw [hΛ 0]
    simp

  have hsep : ∀ (j : ℕ) (t : ℝ), 0 < t → 2 * t ≤ lam j →
      ∀ x ∈ t • interior B, ∀ y ∈ t • interior B, x - y ∈ L → x - y ∈ Λ j := by
    intro j t ht hlt x hx y hy hxy
    have hgx : gauge B x < t := (hmemC t ht x).1 hx
    have hgy : gauge B y < t := (hmemC t ht y).1 hy
    have hadd := gauge_add_le hB₀ (absorbent_nhds_zero h₀) x (-y)
    rw [gauge_neg hB₁] at hadd
    have hg : gauge B (x - y) < lam j := by
      rw [sub_eq_add_neg]
      linarith
    have hspan : x - y ∈ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) :=
      mem_span_of_gauge_lt_successiveMinimum L hB₀ hB₁ hB₂ hvL hvind hvg (j := j) hxy hg
    rw [hΛ j]
    exact Submodule.mem_inf.2 ⟨hxy, (Submodule.restrictScalars_mem ℤ _ _).2 hspan⟩

  have hLcount : Countable L := countable_of_discreteTopology L
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ≥0∞, ∀ j,
      M j = μ (FL ∩ ((lam j / 2) • interior B + (L : Set E))) := ⟨_, fun _ ↦ rfl⟩
  have hbotfd : ∀ x : E, ∃! w : (⊥ : Submodule ℤ E), (w : E) + x ∈ (univ : Set E) :=
    fun _ ↦ ⟨0, Set.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩

  have hbase : M 0 = ENNReal.ofReal ((lam 0 / 2) ^ finrank ℝ E) * μ (interior B) := by
    have h0 : 0 < lam 0 := hpos 0 hnpos
    have hsep0 : ∀ x ∈ (lam 0 / 2) • interior B, ∀ y ∈ (lam 0 / 2) • interior B,
        x - y ∈ L → x - y ∈ (⊥ : Submodule ℤ E) := by
      intro x hx y hy hxy
      rw [← hΛ0]
      exact hsep 0 (lam 0 / 2) (by positivity) (by linarith) x hx y hy hxy
    have heq := measure_inter_add_eq_of_separated μ (bot_le : (⊥ : Submodule ℤ E) ≤ L)
      hbotfd hFLfd MeasurableSet.univ hFLm hFLfin (hAm (lam 0 / 2)) hsep0
    have hz : (lam 0 / 2) • interior B + ((⊥ : Submodule ℤ E) : Set E)
        = (lam 0 / 2) • interior B := by simp
    rw [hM, ← heq, Set.univ_inter, hz, Measure.addHaar_smul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (lam 0 / 2) ^ finrank ℝ E)]

  have hstep : ∀ j, 1 ≤ j → j < finrank ℝ E →
      ENNReal.ofReal ((lam j / lam (j - 1)) ^ (finrank ℝ E - j)) * M (j - 1) ≤ M j := by
    intro j hj1 hjn
    have hjm : j - 1 < finrank ℝ E := by omega
    have hp1 : 0 < lam (j - 1) := hpos _ hjm
    have hpj : 0 < lam j := hpos _ hjn
    have hle : lam (j - 1) ≤ lam j := hmono _ _ (by omega) hjn
    have hs1 : 1 ≤ lam j / lam (j - 1) := (one_le_div hp1).2 hle
    have hsA : (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B)
        = (lam j / 2) • interior B := by
      rw [smul_smul]
      congr 1
      field_simp
    have hd : DiscreteTopology (Λ j) := hΛdisc j
    have hsepA : ∀ x ∈ (lam (j - 1) / 2) • interior B, ∀ y ∈ (lam (j - 1) / 2) • interior B,
        x - y ∈ L → x - y ∈ Λ j :=
      hsep j (lam (j - 1) / 2) (by positivity) (by linarith)
    have hsepB : ∀ x ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        ∀ y ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        x - y ∈ L → x - y ∈ Λ j := by
      rw [hsA]
      exact hsep j (lam j / 2) (by positivity) (by linarith)
    have hkey := pow_mul_measure_inter_add_le μ (hΛle j) hFLfd hFLm hFLfin
      (hAm (lam (j - 1) / 2)) (hCc.smul _) hs1 hsepA hsepB
    rw [hsA] at hkey
    rw [hM (j - 1), hM j]
    refine le_trans (mul_le_mul_left ?_ _) hkey
    have hrk := hΛrank j
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs1 (by omega))

  have hchain : ∀ j, j < finrank ℝ E →
      ENNReal.ofReal ((∏ i ∈ Finset.range (j + 1), lam i) * lam j ^ (finrank ℝ E - 1 - j)) *
          μ (interior B) ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M j := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : 0 < lam 0 := hpos 0 hnpos
      have hlhs : lam 0 * lam 0 ^ (finrank ℝ E - 1 - 0)
          = 2 ^ finrank ℝ E * (lam 0 / 2) ^ finrank ℝ E := by
        rw [Nat.sub_zero, ← pow_succ', show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega,
          div_pow]
        field_simp
      rw [hbase, Finset.prod_range_one, hlhs, ENNReal.ofReal_mul (by positivity), mul_assoc]
    | succ k ih =>
      intro hk
      have hkn : k < finrank ℝ E := by omega
      have hkpos : 0 < lam k := hpos k hkn
      have hk1pos : 0 < lam (k + 1) := hpos (k + 1) hk
      have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (k + 1), lam i :=
        Finset.prod_nonneg fun i hi ↦ (hpos i (by have := Finset.mem_range.1 hi; omega)).le
      have e2 : finrank ℝ E - 1 - (k + 1) + 1 = finrank ℝ E - (k + 1) := by omega
      have hL2 : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [Finset.prod_range_succ, mul_assoc, ← pow_succ', e2]
      have hR2 : ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [show finrank ℝ E - 1 - k = finrank ℝ E - (k + 1) from by omega, div_pow]
        field_simp
      have hQ : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1)) := hL2.trans hR2.symm
      have hstep' : ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k
          ≤ M (k + 1) := by simpa using hstep (k + 1) (by omega) hk
      calc ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1 + 1), lam i) *
              lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))) * μ (interior B)
          = ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1), lam i) *
                lam k ^ (finrank ℝ E - 1 - k)) * μ (interior B)) := by
            rw [hQ, ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal (2 ^ finrank ℝ E) * M k) := mul_le_mul_right (ih hkn) _
        _ = ENNReal.ofReal (2 ^ finrank ℝ E) *
              (ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k) := by ring
        _ ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M (k + 1) := mul_le_mul_right hstep' _

  have hfin := hchain (finrank ℝ E - 1) (by omega)
  rw [show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega, Nat.sub_self, pow_zero, mul_one] at hfin
  have hMle : M (finrank ℝ E - 1) ≤ μ FL := by
    rw [hM]
    exact measure_mono Set.inter_subset_left
  have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (finrank ℝ E), lam i :=
    Finset.prod_nonneg fun i hi ↦ (hpos i (Finset.mem_range.1 hi)).le
  have hle2 : ENNReal.ofReal (∏ i ∈ Finset.range (finrank ℝ E), lam i) * μ B
      ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * μ FL := by
    rw [← hvol]
    exact le_trans hfin (mul_le_mul_right hMle _)
  have hBfin : μ B ≠ ⊤ := hB₃.measure_lt_top.ne
  have hcalc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFLfin) hle2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hprodnn,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 ^ finrank ℝ E), hFLcov] at hcalc
  exact hcalc

end ZLattice

section Examples

example : ∃ (B : Set (ℝ × ℝ)) (x : ℝ × ℝ) (c : ℝ), Convex ℝ B ∧ (∀ y ∈ B, -y ∈ B) ∧
    Bornology.IsBounded B ∧ (interior B).Nonempty ∧ 0 < c ∧ c < 1 ∧ x ∈ B ∧
    ((c * x.1, x.2) : ℝ × ℝ) ∉ B := by
  have combo : ∀ {a b s t r : ℝ}, |a| ≤ r → |b| ≤ r → 0 ≤ s → 0 ≤ t → s + t = 1 →
      |s * a + t * b| ≤ r := by
    intro a b s t r ha hb hs ht hst
    calc |s * a + t * b| ≤ |s * a| + |t * b| := abs_add_le _ _
      _ = s * |a| + t * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * r + t * r := by nlinarith
      _ = r := by rw [← add_mul, hst, one_mul]
  refine ⟨{p : ℝ × ℝ | |p.1| ≤ 1 ∧ |19 * p.1 - 20 * p.2| ≤ 1}, (1, 19 / 20), 9 / 10, ?_, ?_, ?_,
    ?_, by norm_num, by norm_num, by norm_num, by norm_num [abs_le]⟩
  · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ s t hs ht hst
    refine ⟨?_, ?_⟩
    · change |s * x.1 + t * y.1| ≤ 1
      exact combo hx1 hy1 hs ht hst
    · change |19 * (s * x.1 + t * y.1) - 20 * (s * x.2 + t * y.2)| ≤ 1
      have h : 19 * (s * x.1 + t * y.1) - 20 * (s * x.2 + t * y.2)
          = s * (19 * x.1 - 20 * x.2) + t * (19 * y.1 - 20 * y.2) := by ring
      rw [h]
      exact combo hx2 hy2 hs ht hst
  · rintro y ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · change |(-y.1 : ℝ)| ≤ 1
      simpa using hy1
    · change |19 * (-y.1) - 20 * (-y.2)| ≤ 1
      have h : 19 * (-y.1) - 20 * (-y.2) = -(19 * y.1 - 20 * y.2) := by ring
      rw [h, abs_neg]
      exact hy2
  · refine Bornology.IsBounded.subset
      (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)) ?_
    rintro p ⟨h1, h2⟩
    rw [abs_le] at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff,
      abs_le, abs_le]
    refine ⟨⟨h1a, h1b⟩, ?_, ?_⟩ <;> linarith
  · refine ⟨0, ?_⟩
    have hsub : ∀ p : ℝ × ℝ, p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 39) →
        p ∈ {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |19 * p.1 - 20 * p.2| ≤ 1} := by
      intro p hp
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hp
      obtain ⟨hp1, hp2⟩ := hp
      rw [abs_lt] at hp1 hp2
      obtain ⟨h1a, h1b⟩ := hp1
      obtain ⟨h2a, h2b⟩ := hp2
      exact ⟨by rw [abs_le]; constructor <;> linarith,
        by rw [abs_le]; constructor <;> linarith⟩
    exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))

end Examples
