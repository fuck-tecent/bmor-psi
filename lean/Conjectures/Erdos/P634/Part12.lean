import Mathlib
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part11

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_12_01
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSC

open Erdos634.LemmaS (saw relSpace mem_relSpace)

theorem saw_neg (t : ℚ) : saw (-t) = -saw t := by
  unfold saw
  by_cases h : Int.fract t = 0
  · rw [if_pos (Int.fract_neg_eq_zero.2 h), if_pos h, neg_zero]
  · rw [if_neg (fun h' => h (Int.fract_neg_eq_zero.1 h')), if_neg h, Int.fract_neg h]
    ring

theorem sN_neg {M x y : ℕ} (hM : 0 < M) (h : M ∣ x + y) : sN M y = -sN M x := by
  obtain ⟨m, hm⟩ := h
  unfold sN
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hy : (y : ℚ) / M = -((x : ℚ) / M) + (m : ℕ) := by
    have : (y : ℚ) = M * m - x := by
      have h2 : ((x + y : ℕ) : ℚ) = ((M * m : ℕ) : ℚ) := by rw [hm]
      push_cast at h2; linarith
    rw [this]; field_simp; ring
  rw [hy, saw_add_nat, saw_neg]
  push_cast; ring

theorem fourier_zero {n : ℕ} [NeZero n] (F : (ZMod n)ˣ → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ n, ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * F k = 0)
    (k0 : (ZMod n)ˣ) : F k0 = 0 := by
  have h1 : ∑ χ : DirichletCharacter ℂ n, χ (k0 : ZMod n) *
      ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * F k = 0 := by simp [h]
  simp_rw [mul_sum] at h1
  rw [sum_comm] at h1
  have h2 : ∀ k : (ZMod n)ˣ, ∑ χ : DirichletCharacter ℂ n, χ (k0 : ZMod n) * (χ⁻¹ (k : ZMod n) * F k)
      = (if (k : ZMod n) = k0 then (n.totient : ℂ) else 0) * F k := by
    intro k
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit k) (k0 : ZMod n), sum_mul]
    refine sum_congr rfl (fun χ _ => ?_)
    rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    ring
  rw [sum_congr rfl (fun k _ => h2 k)] at h1
  simp_rw [Units.val_inj] at h1
  rw [sum_eq_single k0 (fun k _ hk => by rw [if_neg hk, zero_mul])
    (fun h => absurd (mem_univ k0) h), if_pos rfl] at h1
  have hφ : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))).ne'
  exact (mul_eq_zero.1 h1).resolve_left hφ

noncomputable def bracket {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : ℕ) : ℂ :=
  if χ.conductor ∣ n / n.gcd a then
    ((n.totient : ℂ) / (n / n.gcd a).totient)
      * χ.primitiveCharacter ((a / n.gcd a : ℕ) : ZMod χ.conductor)
      * ∏ ℓ ∈ eulerPrimes (n / n.gcd a) χ.conductor,
          (1 - χ.primitiveCharacter⁻¹ (ℓ : ZMod χ.conductor))
  else 0

noncomputable def LHSC {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : ℕ) : ℂ :=
  ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * sN n ((k : ZMod n).val * a)

theorem LHSC_eq {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : ℕ) :
    LHSC χ a = B χ.primitiveCharacter⁻¹ * bracket χ a := by
  have := lemmaC χ a
  unfold LHSC bracket
  change ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * ((saw ((((k : ZMod n).val * a : ℕ) : ℚ) / n) : ℚ) : ℂ) = _
  rw [this]
  split_ifs <;> ring

theorem primitiveCharacter_odd {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n} (ho : χ.Odd) :
    χ.primitiveCharacter.Odd := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
    χ.conductor_dvd_level (-1)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  simp only [Units.val_neg, Units.val_one] at h
  rw [ZMod.cast_neg χ.conductor_dvd_level, ZMod.cast_one χ.conductor_dvd_level] at h
  show χ.primitiveCharacter (-1) = -1
  rw [← h]; exact ho

theorem B_ne_zero {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n} (ho : χ.Odd) :
    B χ.primitiveCharacter⁻¹ ≠ 0 := by
  have hp : (χ.primitiveCharacter⁻¹).IsPrimitive := by
    show (χ.primitiveCharacter⁻¹).conductor = χ.conductor
    rw [DirichletCharacter.conductor_inv]
    exact DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hodd : (χ.primitiveCharacter⁻¹).Odd :=
    Erdos634.LemmaSB1.inv_odd (primitiveCharacter_odd ho)
  exact Erdos634.LemmaSB1H.B1 hp hodd

theorem even_sum_zero {n : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n} (he : χ.Even) (a : ℕ) :
    LHSC χ a = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hinv : ∀ k : (ZMod n)ˣ, χ⁻¹ ((-k : (ZMod n)ˣ) : ZMod n) = χ⁻¹ (k : ZMod n) := by
    intro k
    have hev : χ (-(k : ZMod n)) = χ (k : ZMod n) := DirichletCharacter.Even.to_fun he (k : ZMod n)
    rw [Units.val_neg, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hev]
  have hs : ∀ k : (ZMod n)ˣ, sN n (((-k : (ZMod n)ˣ) : ZMod n).val * a)
      = -sN n ((k : ZMod n).val * a) := by
    intro k
    apply sN_neg hn
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val, Units.val_neg]; ring
  set S := LHSC χ a with hS
  have hSS : S = -S := by
    rw [hS]; unfold LHSC
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod n)ˣ)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [Equiv.neg_apply, hinv, hs]; ring
  have : (2 : ℂ) * S = 0 := by linear_combination hSS
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem key_sum {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ) :
    ∑ i, (e i : ℂ) * LHSC χ (a i)
      = ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * ∑ i, (e i : ℂ) * sN n ((k : ZMod n).val * a i) := by
  unfold LHSC
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => by ring))

theorem inner_cast {n : ℕ} (k : ℕ) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ) :
    (((∑ i, saw ((k * a i : ℕ) / (n : ℚ)) * e i : ℚ)) : ℂ) = ∑ i, (e i : ℂ) * sN n (k * a i) := by
  rw [Rat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Rat.cast_mul, mul_comm]; rfl

theorem mem_relSpace_iff_odd {n : ℕ} [NeZero n] (a : Fin 3 → ℕ) (e : Fin 3 → ℚ) :
    e ∈ relSpace n a ↔
      ∀ χ : DirichletCharacter ℂ n, χ.Odd → ∑ i, (e i : ℂ) * bracket χ (a i) = 0 := by
  constructor
  · intro he χ ho
    have hin : ∀ k : (ZMod n)ˣ, ∑ i, (e i : ℂ) * sN n ((k : ZMod n).val * a i) = 0 := by
      intro k
      rw [← inner_cast, (mem_relSpace.1 he) _ (ZMod.val_coe_unit_coprime k), Rat.cast_zero]
    have h1 := key_sum χ a e
    simp only [hin, mul_zero, sum_const_zero, LHSC_eq] at h1
    have h2 : B χ.primitiveCharacter⁻¹ * ∑ i, (e i : ℂ) * bracket χ (a i) = 0 := by
      rw [mul_sum, ← h1]; refine sum_congr rfl (fun i _ => by ring)
    exact (mul_eq_zero.1 h2).resolve_left (B_ne_zero ho)
  · intro h
    set F : (ZMod n)ˣ → ℂ := fun k => ∑ i, (e i : ℂ) * sN n ((k : ZMod n).val * a i) with hF
    have hall : ∀ χ : DirichletCharacter ℂ n, ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * F k = 0 := by
      intro χ
      simp only [hF]
      rw [← key_sum]
      rcases χ.even_or_odd with he | ho
      · simp [even_sum_zero he]
      · simp_rw [LHSC_eq]
        have : ∑ i, (e i : ℂ) * (B χ.primitiveCharacter⁻¹ * bracket χ (a i))
            = B χ.primitiveCharacter⁻¹ * ∑ i, (e i : ℂ) * bracket χ (a i) := by
          rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
        rw [this, h χ ho, mul_zero]
    rw [mem_relSpace]
    intro k hk
    have hF0 := fourier_zero F hall (ZMod.unitOfCoprime k hk)
    have : (((∑ i, saw ((k * a i : ℕ) / (n : ℚ)) * e i : ℚ)) : ℂ) = 0 := by
      rw [inner_cast, ← hF0]
      refine sum_congr rfl (fun i _ => ?_)
      congr 1
      apply sN_congr
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
    exact_mod_cast this

theorem crit_witness_14 : ∀ χ : DirichletCharacter ℂ 14, χ.Odd → bracket χ 7 = 0 := by
  intro χ ho
  have hmem : (Pi.single 2 1 : Fin 3 → ℚ) ∈ relSpace 14 ![2, 5, 7] := by
    have := Erdos634.LemmaS.half_mem (n := 14) (a := ![2, 5, 7]) (i := 2) (by rfl) 1
    rw [one_smul] at this
    exact Erdos634.LemmaS.trivSpace_le _ _ this
  have := (mem_relSpace_iff_odd ![2, 5, 7] _).1 hmem χ ho
  simpa [Fin.sum_univ_three] using this

end Erdos634.LemmaSC
end PackMod_12_01

section PackMod_12_02
open scoped Classical

namespace Erdos634.Geometry

open MeasureTheory Set

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem unit_smul_of_pos {u v : Plane} {c : ℝ} (hc : 0 < c) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = ‖u‖⁻¹ • u := by
  have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hcne : c ≠ 0 := ne_of_gt hc
  have hune : ‖u‖ ≠ 0 := ne_of_gt hun
  subst hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp

theorem Dissection.eDir_of_side (D : Dissection N) {e : Fin N × Fin 3} {j : Fin 3}
    (h : D.eSet e ⊆ D.target.edge j) : D.eDir e = D.target.leftUnit j := by
  have hsucc : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hshift : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  have hab : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun hh =>
    hsucc e.2 ((D.tile e.1).indep.injective hh)
  have ha : (D.tile e.1).pts e.2 ∈ (D.tile e.1).edge e.2 := left_mem_segment ℝ _ _
  have hb : (D.tile e.1).pts (e.2 + 1) ∈ (D.tile e.1).edge e.2 := right_mem_segment ℝ _ _
  obtain ⟨hxT, hxa, hxb⟩ := mem_ne_ends_of_avg hab ha hb
  obtain ⟨hzT, hpT⟩ := (D.tile e.1).onEdge_param (k := e.2) hxT hxa hxb
  have haS : (D.tile e.1).pts e.2 ∈ D.target.edge j := h ha
  have hbS : (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge j := h hb
  obtain ⟨hxS, hxA, hxB⟩ := mem_ne_ends_of_avg hab haS hbS
  obtain ⟨hzS, hpS⟩ := D.target.onEdge_param (k := j) hxS hxA hxB
  obtain ⟨g, c, hg, hle, hj, hj1, hj2⟩ := exists_supporting D.target j
  have hgx : g (((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1))
      = c := by
    have hS := target_contact_side D.target g c hle hj hj1 hj2
    have hmem : ((1:ℝ)/2) • (D.tile e.1).pts e.2 + ((1:ℝ)/2) • (D.tile e.1).pts (e.2 + 1)
        ∈ {y ∈ D.target.carrier | g y = c} := by
      rw [hS]; exact hxS
    exact hmem.2
  have hleT : ∀ y ∈ (D.tile e.1).carrier, g y ≤ c := fun y hy =>
    hle y (tile_subset_target D e.1 hy)
  have hinT : ∀ v, g v < 0 → 0 < cross ((D.tile e.1).leftDir e.2) v := by
    intro v hv
    have := (D.tile e.1).edge_inward g c hg hleT hzT hpT hgx hv
    rwa [hshift] at this
  have hinS : ∀ v, g v < 0 → 0 < cross (D.target.leftDir j) v := by
    intro v hv
    have := D.target.edge_inward g c hg hle hzS hpS hgx hv
    rwa [hshift] at this
  have hnegcross : ∀ w v : Plane, cross w (-v) = - cross w v := by
    intro w v; simp only [cross, PiLp.neg_apply]; ring
  have hdisjT : ∀ v, ¬ (0 < crossL ((D.tile e.1).leftDir e.2) v ∧ 0 < g v) := by
    rintro v ⟨h1, h2⟩
    have h3 := hinT (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [hnegcross] at h3
    linarith
  have hdisjS : ∀ v, ¬ (0 < crossL (D.target.leftDir j) v ∧ 0 < g v) := by
    rintro v ⟨h1, h2⟩
    have h3 := hinS (-v) (by rw [map_neg]; linarith)
    rw [crossL_apply] at h1
    rw [hnegcross] at h3
    linarith
  obtain ⟨c₁, hc₁, hgT⟩ := proportional_of_disjoint_pos (crossL ((D.tile e.1).leftDir e.2)) g
    (crossL_ne_zero ((D.tile e.1).leftDir_ne_zero e.2)) hg hdisjT
  obtain ⟨c₂, hc₂, hgS⟩ := proportional_of_disjoint_pos (crossL (D.target.leftDir j)) g
    (crossL_ne_zero (D.target.leftDir_ne_zero j)) hg hdisjS
  have hc₂ne : c₂ ≠ 0 := ne_of_lt hc₂
  have hprop : D.target.leftDir j = (c₁ / c₂) • (D.tile e.1).leftDir e.2 := by
    have hzero : ∀ v, cross (D.target.leftDir j - (c₁ / c₂) • (D.tile e.1).leftDir e.2) v = 0 := by
      intro v
      have e1 := hgT v
      have e2 := hgS v
      rw [crossL_apply] at e1 e2
      have hrel : cross (D.target.leftDir j) v = (c₁ / c₂) * cross ((D.tile e.1).leftDir e.2) v := by
        rw [div_mul_eq_mul_div, eq_div_iff hc₂ne]
        linear_combination e1 - e2
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hrel ⊢
      linear_combination hrel
    exact sub_eq_zero.mp (eq_zero_of_cross_eq_zero hzero)
  have hpos : 0 < c₁ / c₂ := div_pos_of_neg_of_neg hc₁ hc₂
  have hunit := unit_smul_of_pos hpos ((D.tile e.1).leftDir_ne_zero e.2) hprop
  apply Subtype.ext
  show ‖(D.tile e.1).leftDir e.2‖⁻¹ • (D.tile e.1).leftDir e.2
    = ‖D.target.leftDir j‖⁻¹ • D.target.leftDir j
  exact hunit.symm

theorem Dissection.side_len_sum (D : Dissection N) (j : Fin 3) :
    ∑ e ∈ D.sideEdges j, D.eLen e = dist (D.target.pts j) (D.target.pts (j + 1)) := by
  obtain ⟨g, c, hg, hle, hj, hj1, hj2⟩ := exists_supporting D.target j
  have hS : {x ∈ D.target.carrier | g x = c} = D.target.edge j :=
    target_contact_side D.target g c hle hj hj1 hj2
  have hmemS : ∀ e ∈ D.sideEdges j, D.eSet e ⊆ D.target.edge j := fun e he => by
    unfold Dissection.sideEdges at he
    exact (Finset.mem_filter.mp he).2
  have hon : ∀ e ∈ D.sideEdges j, ∀ y ∈ (D.tile e.1).edge e.2, g y = c := by
    intro e he y hy
    have hy' : y ∈ {x ∈ D.target.carrier | g x = c} := by rw [hS]; exact hmemS e he hy
    exact hy'.2
  have hleT : ∀ e : Fin N × Fin 3, ∀ y ∈ (D.tile e.1).carrier, g y ≤ c :=
    fun e y hy => hle y (tile_subset_target D e.1 hy)
  have hcov : D.target.edge j \ ∅ ⊆ ⋃ e ∈ D.sideEdges j, D.eSet e := by
    rintro y ⟨hy, -⟩
    obtain ⟨part, hpart⟩ := hasEdgeChains_edge D j
    have hy' := (Set.ext_iff.mp hpart y).mpr hy
    obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.mp hy'
    refine Set.mem_iUnion₂.mpr ⟨e, ?_, hye⟩
    unfold Dissection.sideEdges
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun z hz => ?_⟩
    exact (Set.ext_iff.mp hpart z).mp (Set.mem_iUnion₂.mpr ⟨e, he, hz⟩)
  have hsum := sum_hausdorff_of_partition (D.sideEdges j) D.eSet (D.target.edge j) ∅
    Set.finite_empty
    (fun e _ => ((D.tile e.1).isClosed_edge e.2).measurableSet)
    (fun e₁ h₁ e₂ h₂ hne => D.sameside_edges_subsingleton g c hg hne (hleT e₁) (hleT e₂)
      (hon e₁ h₁) (hon e₂ h₂))
    hmemS hcov
  have hfin : ∀ e ∈ D.sideEdges j,
      (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e) ≠ ⊤ := by
    intro e _
    rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge]
    exact edist_ne_top _ _
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum hfin, Tri.hausdorff_edge, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at hreal
  rw [← hreal]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]
  rfl

theorem Dissection.side_flux (D : Dissection N) (f : Dir → E) :
    ∑ j : Fin 3, ∑ e ∈ D.sideEdges j, D.eLen e • f (D.eDir e) = D.target.flux f := by
  unfold Tri.flux
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ e ∈ D.sideEdges j, D.eLen e • f (D.eDir e)
      = ∑ e ∈ D.sideEdges j, D.eLen e • f (D.target.leftUnit j) := by
    refine Finset.sum_congr rfl fun e he => ?_
    unfold Dissection.sideEdges at he
    rw [D.eDir_of_side (Finset.mem_filter.mp he).2]
  rw [h1, ← Finset.sum_smul, D.side_len_sum j]

end Erdos634.Geometry
end PackMod_12_02

section PackMod_12_03
open scoped Classical

namespace Erdos634.Geometry

noncomputable def toC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem toC_apply (v : Plane) : toC v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

theorem toC_re (v : Plane) : (toC v).re = v 0 := by simp [toC_apply]

theorem toC_im (v : Plane) : (toC v).im = v 1 := by simp [toC_apply]

theorem toC_ne_zero {v : Plane} (hv : v ≠ 0) : toC v ≠ 0 := by
  intro h
  apply hv
  exact toC.injective (h.trans (map_zero toC).symm)

theorem toC_div_im (u v : Plane) :
    (toC v / toC u).im = cross u v / Complex.normSq (toC u) := by
  rw [Complex.div_im, toC_re, toC_re, toC_im, toC_im]
  unfold cross
  ring

theorem arg_turn {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) (hc : 0 < cross u v) :
    ((Complex.arg (toC v) : ℝ) : Real.Angle)
      = (Complex.arg (toC u) : Real.Angle)
        + ((InnerProductGeometry.angle u v : ℝ) : Real.Angle) := by
  have hu' := toC_ne_zero hu
  have hv' := toC_ne_zero hv
  have him : 0 ≤ (toC v / toC u).im := by
    rw [toC_div_im]
    exact div_nonneg hc.le (Complex.normSq_nonneg _)
  have h1 : InnerProductGeometry.angle (toC u) (toC v) = InnerProductGeometry.angle u v :=
    toC.toLinearIsometry.angle_map u v
  have hang : InnerProductGeometry.angle u v = Complex.arg (toC v / toC u) := by
    rw [← h1, InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hv' hu',
      abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)]
  rw [hang, Complex.arg_div_coe_angle hv' hu']
  abel

noncomputable def Dir.angle (d : Dir) : Real.Angle := (Complex.arg (toC d.1) : Real.Angle)

theorem Dir.ne_zero (d : Dir) : d.1 ≠ 0 := by
  intro h
  have h2 := d.2
  rw [h, norm_zero] at h2
  norm_num at h2

theorem Dir.angle_neg (d : Dir) :
    (Dir.neg d).angle = d.angle + ((Real.pi : ℝ) : Real.Angle) := by
  unfold Dir.angle
  have h : toC (Dir.neg d).1 = - toC d.1 := map_neg toC d.1
  rw [h, Complex.arg_neg_coe_angle (toC_ne_zero d.ne_zero)]

theorem Tri.leftUnit_angle (T : Tri) (k : Fin 3) :
    (T.leftUnit k).angle = (Complex.arg (toC (T.leftDir k)) : Real.Angle) := by
  unfold Dir.angle
  show ((Complex.arg (toC (‖T.leftDir k‖⁻¹ • T.leftDir k)) : ℝ) : Real.Angle) = _
  rw [map_smul, Complex.real_smul,
    Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr (T.leftDir_ne_zero k)))]

noncomputable def Tri.angleAt (T : Tri) (k : Fin 3) : ℝ :=
  cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))

noncomputable def Tri.oppLen (T : Tri) (k : Fin 3) : ℝ := dist (T.pts (k + 1)) (T.pts (k + 2))

theorem Tri.angleAt_sum (T : Tri) : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi := by
  have h := cornerAngle_sum T
  unfold Tri.angleAt
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  exact h

theorem Tri.pi_sub_angleAt (T : Tri) (k : Fin 3) :
    Real.pi - T.angleAt (k + 1)
      = InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have h2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  unfold Tri.angleAt cornerAngle EuclideanGeometry.angle
  rw [h1, h2]
  simp only [vsub_eq_sub]
  rw [InnerProductGeometry.angle_comm,
    show T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k) by abel,
    InnerProductGeometry.angle_neg_left]
  ring

theorem Tri.cross_consecutive (T : Tri) (k : Fin 3) :
    cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) = T.det := by
  have h := T.det_cyclic k
  have e : T.pts (k + 2) - T.pts (k + 1) = (T.pts (k + 2) - T.pts k) - (T.pts (k + 1) - T.pts k) := by
    abel
  rw [e, cross_sub_right, h, cross_self, sub_zero]

theorem Tri.leftUnit_turn_of_pos (T : Tri) (hT : 0 < T.det) (k : Fin 3) :
    (T.leftUnit (k + 1)).angle
      = (T.leftUnit k).angle + ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have hk : T.leftDir k = T.pts (k + 1) - T.pts k := by unfold Tri.leftDir; rw [if_pos hT]
  have hk1 : T.leftDir (k + 1) = T.pts (k + 2) - T.pts (k + 1) := by
    unfold Tri.leftDir; rw [if_pos hT, h1]
  rw [Tri.leftUnit_angle, Tri.leftUnit_angle, T.pi_sub_angleAt k, hk, hk1]
  refine arg_turn ?_ ?_ ?_
  · rw [← hk]; exact T.leftDir_ne_zero k
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [T.cross_consecutive k]; exact hT

theorem Tri.leftUnit_turn_of_neg (T : Tri) (hT : T.det < 0) (k : Fin 3) :
    (T.leftUnit k).angle
      = (T.leftUnit (k + 1)).angle + ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) := by
  have h1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have hn : ¬ 0 < T.det := not_lt.mpr hT.le
  have hk : T.leftDir k = -(T.pts (k + 1) - T.pts k) := by
    unfold Tri.leftDir; rw [if_neg hn]; abel
  have hk1 : T.leftDir (k + 1) = -(T.pts (k + 2) - T.pts (k + 1)) := by
    unfold Tri.leftDir; rw [if_neg hn, h1]; abel
  have hang : InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1))
      = InnerProductGeometry.angle (-(T.pts (k + 2) - T.pts (k + 1))) (-(T.pts (k + 1) - T.pts k)) := by
    rw [InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]
  rw [Tri.leftUnit_angle, Tri.leftUnit_angle, T.pi_sub_angleAt k, hk, hk1, hang]
  refine arg_turn ?_ ?_ ?_
  · rw [← hk1]; exact T.leftDir_ne_zero (k + 1)
  · rw [← hk]; exact T.leftDir_ne_zero k
  · have hc := T.cross_consecutive k
    simp only [cross, PiLp.neg_apply] at hc ⊢
    linarith

end Erdos634.Geometry
end PackMod_12_03

section PackMod_12_04
namespace Erdos634.MarchKill

open Erdos634.Geometry Erdos634.MarchCoords

noncomputable def vert : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem bg_gb_dies {N : ℕ} (D : Dissection N) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    {k₁ k₂ : Fin 3} (hshare : (D.tile i₁).pts k₁ = (D.tile i₂).pts k₂)
    (f h : ℝ) (hf : 1 < f) (hh : 0 < h)
    (hA0 : ((D.tile i₁).pts (k₁ + 1) - (D.tile i₁).pts k₁) 0 = -f)
    (hA1 : ((D.tile i₁).pts (k₁ + 1) - (D.tile i₁).pts k₁) 1 = 0)
    (hC0 : ((D.tile i₁).pts (k₁ + 2) - (D.tile i₁).pts k₁) 0 = dBG f - f)
    (hC1 : ((D.tile i₁).pts (k₁ + 2) - (D.tile i₁).pts k₁) 1 = h)
    (hD0 : ((D.tile i₂).pts (k₂ + 1) - (D.tile i₂).pts k₂) 0 = f)
    (hD1 : ((D.tile i₂).pts (k₂ + 1) - (D.tile i₂).pts k₂) 1 = 0)
    (hE0 : ((D.tile i₂).pts (k₂ + 2) - (D.tile i₂).pts k₂) 0 = dGB f)
    (hE1 : ((D.tile i₂).pts (k₂ + 2) - (D.tile i₂).pts k₂) 1 = h) :
    False := by
  obtain ⟨⟨α₁, β₁, hα₁, hβ₁, hs₁, hb₁⟩, ⟨α₂, β₂, hα₂, hβ₂, hs₂, hb₂⟩⟩ :=
    vertical_in_bg_gb_wedges f h hf hh
  set u₁ := (D.tile i₁).pts (k₁ + 1) - (D.tile i₁).pts k₁ with hu₁
  set w₁ := (D.tile i₁).pts (k₁ + 2) - (D.tile i₁).pts k₁ with hw₁
  set u₂ := (D.tile i₂).pts (k₂ + 1) - (D.tile i₂).pts k₂ with hu₂
  set w₂ := (D.tile i₂).pts (k₂ + 2) - (D.tile i₂).pts k₂ with hw₂
  have happ : ∀ (a b : ℝ) (u w : Plane) (j : Fin 2),
      (a • u + b • w) j = a * u j + b * w j := fun a b u w j => rfl
  have hv0 : vert (0 : Fin 2) = 0 := by
    simp [vert, PiLp.single_apply]
  have hv1 : vert (1 : Fin 2) = 1 := by
    simp [vert, PiLp.single_apply]
  refine Erdos634.MarchOverlap.Dissection.wedge_disjoint_combo D hne hshare
    (v := vert) hα₁ hβ₁ hα₂ hβ₂ ?_ ?_
  · ext j
    fin_cases j
    · show vert (0 : Fin 2) = (α₁ • u₁ + β₁ • w₁) (0 : Fin 2)
      rw [hv0, happ, hA0, hC0]; linarith [hs₁]
    · show vert (1 : Fin 2) = (α₁ • u₁ + β₁ • w₁) (1 : Fin 2)
      rw [hv1, happ, hA1, hC1]; linarith [hb₁]
  · ext j
    fin_cases j
    · show vert (0 : Fin 2) = (α₂ • u₂ + β₂ • w₂) (0 : Fin 2)
      rw [hv0, happ, hD0, hE0]; linarith [hs₂]
    · show vert (1 : Fin 2) = (α₂ • u₂ + β₂ • w₂) (1 : Fin 2)
      rw [hv1, happ, hD1, hE1]; linarith [hb₂]

end Erdos634.MarchKill
end PackMod_12_04

section PackMod_12_05
namespace Erdos634.ChordChart

theorem abscissa_of_distances (a b c x y : ℝ)
    (h1 : x ^ 2 + y ^ 2 = b ^ 2) (h2 : (x - a) ^ 2 + y ^ 2 = c ^ 2) :
    2 * a * x = a ^ 2 + b ^ 2 - c ^ 2 := by linear_combination h1 - h2

theorem reflected_numerator (e f : ℝ) :
    (e * f) ^ 2 + (f ^ 2 - e ^ 2) ^ 2 - (f ^ 2) ^ 2 = e ^ 2 * (e ^ 2 - f ^ 2) := by ring

theorem unreflected_numerator (e f : ℝ) :
    (e * f) ^ 2 + (f ^ 2) ^ 2 - (f ^ 2 - e ^ 2) ^ 2 = e ^ 2 * (3 * f ^ 2 - e ^ 2) := by ring

theorem reflected_apex_left_of_mast (e f x y : ℝ) (he : 0 < e) (hef : e < f)
    (h1 : x ^ 2 + y ^ 2 = (f ^ 2 - e ^ 2) ^ 2) (h2 : (x - e * f) ^ 2 + y ^ 2 = (f ^ 2) ^ 2) :
    x < 0 := by
  have hf : 0 < f := lt_trans he hef
  have ha : 0 < e * f := mul_pos he hf
  have hx : 2 * (e * f) * x = e ^ 2 * (e ^ 2 - f ^ 2) := by
    rw [abscissa_of_distances (e * f) (f ^ 2 - e ^ 2) (f ^ 2) x y h1 h2]
    exact reflected_numerator e f
  have hsq : e ^ 2 < f ^ 2 := by nlinarith
  have hneg : e ^ 2 * (e ^ 2 - f ^ 2) < 0 := by nlinarith [mul_pos he he]
  by_contra hc
  push_neg at hc
  have : 0 ≤ 2 * (e * f) * x := mul_nonneg (by linarith) hc
  linarith

theorem predecessor_apex_right_of_foot (e f : ℤ) (he : 0 < e) (hef : e < f) :
    2 * (e * f) * f < e * (3 * f ^ 2 - e ^ 2) :=
  Erdos634.StripRigid.shift_gt_two_a e f he hef

theorem straddle_of_opposite_signs (a xu xr : ℝ) (ha : 0 < a) (hu : a < xu) (hr : xr < 0) :
    xr < a ∧ a < xu := ⟨lt_trans hr ha, hu⟩

theorem upward_in_cone (xB xA yA : ℝ) (hB : xB < 0) (hA : 0 < xA) (hyA : 0 < yA) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s * xB + t * xA = 0 ∧ t * yA = 1 := by
  have hxB : xB ≠ 0 := ne_of_lt hB
  have hyA' : yA ≠ 0 := ne_of_gt hyA
  have hprod : yA * xB < 0 := mul_neg_of_pos_of_neg hyA hB
  refine ⟨-xA / (yA * xB), 1 / yA, ?_, by positivity, ?_, by field_simp⟩
  · rw [div_pos_iff]
    exact Or.inr ⟨by linarith, hprod⟩
  · field_simp
    ring

theorem shared_segment_pos (h₁ h₂ : ℝ) (p₁ : 0 < h₁) (p₂ : 0 < h₂) : 0 < min h₁ h₂ :=
  lt_min p₁ p₂

end Erdos634.ChordChart
end PackMod_12_05

section PackMod_12_06
namespace Erdos634.PinPlumbing

open Erdos634.Geometry

theorem pin_angle_sum {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ frontier D.target.carrier) (hv : p ∉ Set.range D.target.pts) :
    ∑ i, (D.tile i).localAngle p = Real.pi := by
  rw [D.sum_localAngle_eq p, D.target.localAngle_frontier hp hv]

theorem localAngle_cases (T : Tri) (p : Plane) :
    (∃ j : Fin 3, p = T.pts j ∧
        T.localAngle p = cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) ∨
    T.localAngle p = 2 * Real.pi ∨ T.localAngle p = Real.pi ∨ T.localAngle p = 0 := by
  classical
  by_cases h : ∃ j, p = T.pts j
  · left
    exact ⟨h.choose, h.choose_spec, by rw [Tri.localAngle, dif_pos h]⟩
  · by_cases h2 : ∀ j, 0 < T.basis.coord j p
    · right; left
      rw [Tri.localAngle, dif_neg h, if_pos h2]
    · by_cases h3 : ∃ k, T.basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j p
      · right; right; left
        rw [Tri.localAngle, dif_neg h, if_neg h2, if_pos h3]
      · right; right; right
        rw [Tri.localAngle, dif_neg h, if_neg h2, if_neg h3]

theorem no_interior_tile_at_pin {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ frontier D.target.carrier) (hv : p ∉ Set.range D.target.pts)
    (i : Fin N) (hi : (D.tile i).localAngle p = 2 * Real.pi) : False := by
  have hsum := pin_angle_sum D hp hv
  have hle : (D.tile i).localAngle p ≤ ∑ j, (D.tile j).localAngle p :=
    Finset.single_le_sum (fun j _ => (D.tile j).localAngle_nonneg p) (Finset.mem_univ i)
  rw [hsum, hi] at hle
  nlinarith [Real.pi_pos]

theorem wall_partition_length {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {u₁ u₂ : Plane} (hu : u₁ ≠ u₂)
    (hS : segment ℝ u₁ u₂ ⊆ {y | f y = c})
    (hint : openSegment ℝ u₁ u₂ ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u₁ u₂, ∀ i, y ∉ interior (D.tile i).carrier) :
    ∑ e ∈ D.lineChain f c,
        (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ u₁ u₂)
      = edist u₁ u₂ := by
  rw [D.wall_partition f c hf hu hS hint hwall]
  exact MeasureTheory.hausdorffMeasure_segment u₁ u₂

theorem convex_compact_in_segment {u₁ u₂ : Plane} {K : Set Plane}
    (hK : Convex ℝ K) (hc : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ segment ℝ u₁ u₂) (hu : u₁ ≠ u₂) :
    ∃ v₁ v₂ : Plane, K = segment ℝ v₁ v₂ := by
  set γ : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap u₁ u₂ with hγ
  have hinj : Function.Injective γ := AffineMap.lineMap_injective ℝ hu
  have hseg : segment ℝ u₁ u₂ = γ '' Set.Icc 0 1 := by
    rw [hγ, segment_eq_image_lineMap]
  set T : Set ℝ := γ ⁻¹' K with hT
  have hTsub : T ⊆ Set.Icc 0 1 := by
    intro t ht
    have : γ t ∈ γ '' Set.Icc 0 1 := hseg ▸ hsub ht
    obtain ⟨t', ht', he⟩ := this
    rwa [← hinj he]
  have hTconv : Convex ℝ T := hK.affine_preimage γ
  have hTcl : IsClosed T := hc.isClosed.preimage AffineMap.lineMap_continuous
  have hTcomp : IsCompact T := (isCompact_Icc).of_isClosed_subset hTcl hTsub
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have : x ∈ γ '' Set.Icc 0 1 := hseg ▸ hsub hx
    obtain ⟨t, _, he⟩ := this
    exact ⟨t, by rw [hT]; simp only [Set.mem_preimage, he]; exact hx⟩
  have hTconn : IsConnected T := ⟨hTne, hTconv.isPreconnected⟩
  have hIcc := eq_Icc_of_connected_compact hTconn hTcomp
  have hKrange : K ⊆ Set.range γ := fun x hx => by
    have : x ∈ γ '' Set.Icc 0 1 := hseg ▸ hsub hx
    exact ⟨this.choose, this.choose_spec.2⟩
  have hKT : K = γ '' T := by
    rw [hT, Set.image_preimage_eq_inter_range]
    exact (Set.inter_eq_left.mpr hKrange).symm
  have hle : sInf T ≤ sSup T := by
    obtain ⟨t, ht⟩ := hTne
    rw [hIcc] at ht
    exact le_trans ht.1 ht.2
  have himg : γ '' T = segment ℝ (γ (sInf T)) (γ (sSup T)) := by
    conv_lhs => rw [hIcc]
    rw [← segment_eq_Icc hle]
    exact image_segment ℝ γ (sInf T) (sSup T)
  exact ⟨γ (sInf T), γ (sSup T), hKT.trans himg⟩

theorem inter_measure_is_dist {u₁ u₂ : Plane} (hu : u₁ ≠ u₂) (T : Tri) (k : Fin 3)
    (hne : (T.edge k ∩ segment ℝ u₁ u₂).Nonempty) :
    ∃ v₁ v₂ : Plane,
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
        (T.edge k ∩ segment ℝ u₁ u₂) = edist v₁ v₂ := by
  have hconv : Convex ℝ (T.edge k ∩ segment ℝ u₁ u₂) := by
    rw [Tri.edge]
    exact (convex_segment _ _).inter (convex_segment u₁ u₂)
  have hsegcomp : IsCompact (segment ℝ u₁ u₂) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hcomp : IsCompact (T.edge k ∩ segment ℝ u₁ u₂) :=
    hsegcomp.of_isClosed_subset ((T.isClosed_edge k).inter hsegcomp.isClosed)
      Set.inter_subset_right
  obtain ⟨v₁, v₂, hv⟩ := convex_compact_in_segment hconv hcomp hne
    Set.inter_subset_right hu
  exact ⟨v₁, v₂, by rw [hv]; exact MeasureTheory.hausdorffMeasure_segment v₁ v₂⟩

theorem model_three_lengths (T : Tri) (i i' : Fin 3) (h : i ≠ i') :
    edist (T.pts i) (T.pts i') = edist (T.pts 0) (T.pts 1) ∨
    edist (T.pts i) (T.pts i') = edist (T.pts 1) (T.pts 2) ∨
    edist (T.pts i) (T.pts i') = edist (T.pts 0) (T.pts 2) := by
  fin_cases i <;> fin_cases i' <;>
    first
      | (exfalso; exact h rfl)
      | (left; rfl)
      | (right; left; rfl)
      | (right; right; rfl)
      | (left; exact edist_comm _ _)
      | (right; left; exact edist_comm _ _)
      | (right; right; exact edist_comm _ _)

theorem sum_of_three_valued {ι : Type*} (S : Finset ι) (g : ι → ENNReal) (A B C : ENNReal)
    (h : ∀ e ∈ S, g e = A ∨ g e = B ∨ g e = C) :
    ∃ x y z : ℕ, x + y + z = S.card ∧ ∑ e ∈ S, g e = x * A + y * B + z * C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, y, z, hcard, hsum⟩ := ih (fun e he => h e (Finset.mem_insert_of_mem he))
    rcases h a (Finset.mem_insert_self a s) with hA | hB | hC
    · exact ⟨x + 1, y, z, by rw [Finset.card_insert_of_notMem ha]; omega,
        by rw [Finset.sum_insert ha, hsum, hA]; push_cast; ring⟩
    · exact ⟨x, y + 1, z, by rw [Finset.card_insert_of_notMem ha]; omega,
        by rw [Finset.sum_insert ha, hsum, hB]; push_cast; ring⟩
    · exact ⟨x, y, z + 1, by rw [Finset.card_insert_of_notMem ha]; omega,
        by rw [Finset.sum_insert ha, hsum, hC]; push_cast; ring⟩

theorem wall_run_equation {N : ℕ} (D : Dissection N) (model : Tri)
    (hcong : ∀ i, model.Congruent (D.tile i))
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {u₁ u₂ : Plane} (hu : u₁ ≠ u₂)
    (hS : segment ℝ u₁ u₂ ⊆ {y | f y = c})
    (hint : openSegment ℝ u₁ u₂ ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u₁ u₂, ∀ i, y ∉ interior (D.tile i).carrier)
    (hwhole : ∀ e ∈ D.lineChain f c, (D.tile e.1).edge e.2 ⊆ segment ℝ u₁ u₂) :
    ∃ x y z : ℕ,
      (x : ENNReal) * edist (model.pts 0) (model.pts 1)
        + y * edist (model.pts 1) (model.pts 2)
        + z * edist (model.pts 0) (model.pts 2) = edist u₁ u₂ := by
  classical
  set g : Fin N × Fin 3 → ENNReal := fun e =>
    (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
      ((D.tile e.1).edge e.2 ∩ segment ℝ u₁ u₂) with hg
  have hval : ∀ e ∈ D.lineChain f c,
      g e = edist (model.pts 0) (model.pts 1) ∨
      g e = edist (model.pts 1) (model.pts 2) ∨
      g e = edist (model.pts 0) (model.pts 2) := by
    intro e he
    have hinter : (D.tile e.1).edge e.2 ∩ segment ℝ u₁ u₂ = (D.tile e.1).edge e.2 :=
      Set.inter_eq_left.mpr (hwhole e he)
    have hne : e.2 ≠ e.2 + 1 := by
      intro hcontra
      have hv := congrArg Fin.val hcontra
      have hlt := (e.2).isLt
      simp [Fin.val_add] at hv
      omega
    obtain ⟨i, i', hii, hd⟩ := congruent_corner_angles_aux (hcong e.1) e.2 (e.2 + 1) hne
    have hedge : g e = edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
      rw [hg]; simp only
      rw [hinter, Tri.edge]
      exact MeasureTheory.hausdorffMeasure_segment _ _
    have hde : edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
        = edist (model.pts i) (model.pts i') := by
      rw [edist_dist, edist_dist, hd]
    rw [hedge, hde]
    exact model_three_lengths model i i' hii
  obtain ⟨x, y, z, _, hsum⟩ := sum_of_three_valued (D.lineChain f c) g
    (edist (model.pts 0) (model.pts 1)) (edist (model.pts 1) (model.pts 2))
    (edist (model.pts 0) (model.pts 2)) hval
  refine ⟨x, y, z, ?_⟩
  rw [← hsum]
  exact wall_partition_length D f c hf hu hS hint hwall

theorem pin_angle_sum_interior {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ interior D.target.carrier) :
    ∑ i, (D.tile i).localAngle p = 2 * Real.pi := by
  rw [D.sum_localAngle_eq p, D.target.localAngle_interior hp]

theorem at_most_two_through {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ interior D.target.carrier) (i j k : Fin N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (D.tile i).localAngle p = Real.pi)
    (hj : (D.tile j).localAngle p = Real.pi)
    (hk : (D.tile k).localAngle p = Real.pi) : False := by
  have hsum := pin_angle_sum_interior D hp
  have hle : (D.tile i).localAngle p + (D.tile j).localAngle p + (D.tile k).localAngle p
      ≤ ∑ m, (D.tile m).localAngle p := by
    have h1 : ({i, j, k} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : ∑ m ∈ ({i, j, k} : Finset (Fin N)), (D.tile m).localAngle p
        ≤ ∑ m, (D.tile m).localAngle p :=
      Finset.sum_le_sum_of_subset_of_nonneg h1
        (fun m _ _ => (D.tile m).localAngle_nonneg p)
    rw [Finset.sum_insert (by simp [hij, hik]),
        Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at h2
    linarith
  rw [hsum, hi, hj, hk] at hle
  nlinarith [Real.pi_pos]

theorem sum_of_values_real {ι : Type*} (S : Finset ι) (g : ι → ℝ) (A B C : ℝ)
    (h : ∀ e ∈ S, g e = 0 ∨ g e = A ∨ g e = B ∨ g e = C) :
    ∃ x y z : ℕ, ∑ e ∈ S, g e = x * A + y * B + z * C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, y, z, hsum⟩ := ih (fun e he => h e (Finset.mem_insert_of_mem he))
    rcases h a (Finset.mem_insert_self a s) with h0 | hA | hB | hC
    · exact ⟨x, y, z, by rw [Finset.sum_insert ha, hsum, h0]; ring⟩
    · exact ⟨x + 1, y, z, by rw [Finset.sum_insert ha, hsum, hA]; push_cast; ring⟩
    · exact ⟨x, y + 1, z, by rw [Finset.sum_insert ha, hsum, hB]; push_cast; ring⟩
    · exact ⟨x, y, z + 1, by rw [Finset.sum_insert ha, hsum, hC]; push_cast; ring⟩

theorem junction_equation {N : ℕ} (D : Dissection N) (model : Tri)
    (hcong : ∀ i, model.Congruent (D.tile i))
    {p : Plane} (hp : p ∈ frontier D.target.carrier) (hv : p ∉ Set.range D.target.pts)
    (iW iE : Fin N) (hWE : iW ≠ iE)
    (hAW : 0 < (D.tile iW).localAngle p) (hAE : 0 < (D.tile iE).localAngle p) :
    ∃ x y z : ℕ,
      (x : ℝ) * cornerAngle (model.pts 1) (model.pts 0) (model.pts 2)
        + y * cornerAngle (model.pts 2) (model.pts 1) (model.pts 0)
        + z * cornerAngle (model.pts 0) (model.pts 2) (model.pts 1)
      = Real.pi - (D.tile iW).localAngle p - (D.tile iE).localAngle p := by
  classical
  have hsum := pin_angle_sum D hp hv
  set S : Finset (Fin N) := (Finset.univ.erase iW).erase iE with hS
  have hsplit : ∑ i ∈ S, (D.tile i).localAngle p
      = Real.pi - (D.tile iW).localAngle p - (D.tile iE).localAngle p := by
    have h1 : ∑ i ∈ Finset.univ.erase iW, (D.tile i).localAngle p
        = Real.pi - (D.tile iW).localAngle p := by
      have := Finset.add_sum_erase Finset.univ (fun i => (D.tile i).localAngle p)
        (Finset.mem_univ iW)
      linarith [hsum, this]
    have h2 : ∑ i ∈ S, (D.tile i).localAngle p
        = (∑ i ∈ Finset.univ.erase iW, (D.tile i).localAngle p)
          - (D.tile iE).localAngle p := by
      have hmem : iE ∈ Finset.univ.erase iW :=
        Finset.mem_erase.mpr ⟨Ne.symm hWE, Finset.mem_univ iE⟩
      have := Finset.add_sum_erase (Finset.univ.erase iW)
        (fun i => (D.tile i).localAngle p) hmem
      rw [hS]; linarith [this]
    rw [h2, h1]
  
  have hcases : ∀ i ∈ S, (D.tile i).localAngle p = 0 ∨
      (D.tile i).localAngle p = cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) ∨
      (D.tile i).localAngle p = cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) ∨
      (D.tile i).localAngle p = cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) := by
    intro i hi
    rcases localAngle_cases (D.tile i) p with ⟨j, hj, hval⟩ | h2pi | hpi | h0
    · 
      
      obtain ⟨k, hk⟩ := congruent_corner_angles (hcong i) j
      right
      rw [hval, hk]
      fin_cases k
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · exact absurd h2pi.symm (by
        intro hcontra
        exact no_interior_tile_at_pin D hp hv i hcontra.symm)
    · 
      exfalso
      have hnneg : ∀ m ∈ S.erase i, 0 ≤ (D.tile m).localAngle p :=
        fun m _ => (D.tile m).localAngle_nonneg p
      have hge : (D.tile i).localAngle p ≤ ∑ m ∈ S, (D.tile m).localAngle p := by
        have := Finset.add_sum_erase S (fun m => (D.tile m).localAngle p) hi
        have hrest : 0 ≤ ∑ m ∈ S.erase i, (D.tile m).localAngle p :=
          Finset.sum_nonneg hnneg
        linarith [this]
      rw [hpi] at hge
      rw [hsplit] at hge
      linarith
    · exact Or.inl h0
  obtain ⟨x, y, z, hxyz⟩ := sum_of_values_real S (fun i => (D.tile i).localAngle p) _ _ _ hcases
  exact ⟨x, y, z, by rw [← hxyz, hsplit]⟩

end Erdos634.PinPlumbing
end PackMod_12_06

section PackMod_12_07
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSN

theorem pred_dvd (p r : ℕ) : p ^ (r - 1) ∣ p ^ r := pow_dvd_pow p (Nat.sub_le r 1)

theorem isPrimitive_iff_not_factorsThrough {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    (ψ : DirichletCharacter ℂ (p ^ r)) :
    ψ.IsPrimitive ↔ ¬ ψ.FactorsThrough (p ^ (r - 1)) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hlt : p ^ (r - 1) < p ^ r := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  constructor
  · intro hprim hf
    have h1 := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ (pred_dvd p r)).1 hf
    rw [show ψ.conductor = p ^ r from hprim] at h1
    exact absurd (Nat.le_of_dvd (pow_pos hp.out.pos _) h1) (not_le.2 hlt)
  · intro hnf
    show ψ.conductor = p ^ r
    obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp.out).1 ψ.conductor_dvd_level
    by_contra hne
    have hir : i ≤ r - 1 := by
      rcases Nat.lt_or_ge i r with h | h
      · omega
      · exact absurd (by rw [hci, show i = r by omega]) hne
    apply hnf
    exact (DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ (pred_dvd p r)).2
      (by rw [hci]; exact pow_dvd_pow p hir)

theorem lemmaN {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) (Φ : (ZMod (p ^ r))ˣ → ℂ) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1)
    (h : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = ε →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Φ u = 0)
    (u n0 : (ZMod (p ^ r))ˣ) (hn0 : ZMod.unitsMap (pred_dvd p r) n0 = 1) :
    Φ (u * n0) + ε * Φ (-(u * n0)) = Φ u + ε * Φ (-u) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set Ψ : (ZMod (p ^ r))ˣ → ℂ := fun v => Φ v + ε * Φ (-v) with hΨ
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hann : ∀ ω : DirichletCharacter ℂ (p ^ r), ω.IsPrimitive →
      ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Ψ v = 0 := by
    intro ω hω
    have hneg : ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Φ (-v)
        = ω (-1) * ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Φ v := by
      rw [← Equiv.sum_comp (Equiv.neg _), mul_sum]
      refine sum_congr rfl (fun v _ => ?_)
      simp only [Equiv.neg_apply, neg_neg, Units.val_neg]
      rw [neg_eq_neg_one_mul (v : ZMod (p ^ r)), map_mul]; ring
    have hsplit : ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Ψ v
        = (1 + ε * ω (-1)) * ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Φ v := by
      simp only [hΨ, mul_add, sum_add_distrib]
      rw [show ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * (ε * Φ (-v))
          = ε * ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Φ (-v) by
            rw [mul_sum]; exact sum_congr rfl (fun v _ => by ring), hneg]
      ring
    rw [hsplit]
    by_cases hpar : ω (-1) = ε
    · rw [h ω hω hpar, mul_zero]
    · have hm : ω (-1) = -ε := by
        rcases ω.even_or_odd with h1 | h1 <;> rcases hε with rfl | rfl
        · exact absurd h1 hpar
        · exact (by rw [show ω (-1) = 1 from h1]; try norm_num)
        · exact (by rw [show ω (-1) = -1 from h1]; try norm_num)
        · exact absurd h1 hpar
      rw [hm, show 1 + ε * -ε = 1 - ε * ε by ring, hε2, sub_self, zero_mul]
  have hall : ∀ ψ : DirichletCharacter ℂ (p ^ r),
      ∑ v : (ZMod (p ^ r))ˣ, ψ⁻¹ (v : ZMod (p ^ r)) * (Ψ (v * n0) - Ψ v) = 0 := by
    intro ψ
    set ω := ψ⁻¹ with hωdef
    have hshift : ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Ψ (v * n0)
        = ω ((n0⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) *
            ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Ψ v := by
      rw [← Equiv.sum_comp (Equiv.mulRight n0⁻¹), mul_sum]
      refine sum_congr rfl (fun v _ => ?_)
      simp only [Equiv.coe_mulRight, Units.val_mul, map_mul, inv_mul_cancel_right]
      ring
    have hdiff : ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * (Ψ (v * n0) - Ψ v)
        = (ω ((n0⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) - 1) *
            ∑ v : (ZMod (p ^ r))ˣ, ω (v : ZMod (p ^ r)) * Ψ v := by
      rw [sub_mul, one_mul, ← hshift, ← sum_sub_distrib]
      exact sum_congr rfl (fun v _ => by ring)
    rw [hdiff]
    by_cases hω : ω.IsPrimitive
    · rw [hann ω hω, mul_zero]
    · have hf : ω.FactorsThrough (p ^ (r - 1)) :=
        not_not.1 (fun h' => hω ((isPrimitive_iff_not_factorsThrough hr ω).2 h'))
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := ω) (pred_dvd p r)] at hf
      have hmem : n0⁻¹ ∈ (ZMod.unitsMap (pred_dvd p r)).ker := by
        rw [MonoidHom.mem_ker, map_inv, hn0, inv_one]
      have h1 := hf hmem
      rw [MonoidHom.mem_ker] at h1
      have h2 : ω ((n0⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = 1 := by
        rw [← MulChar.coe_toUnitHom, h1, Units.val_one]
      rw [h2, sub_self, zero_mul]
  have := Erdos634.LemmaSC.fourier_zero (fun v => Ψ (v * n0) - Ψ v) hall u
  simp only [hΨ] at this
  linear_combination this

theorem lemmaN_a {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) (Φ : (ZMod (p ^ r))ˣ → ℂ) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1)
    (h : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = ε →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Φ u = 0)
    (hcount : ∀ u : (ZMod (p ^ r))ˣ,
      (univ.filter (fun v => ZMod.unitsMap (pred_dvd p r) v = ZMod.unitsMap (pred_dvd p r) u ∧
        (Φ v ≠ 0 ∨ Φ (-v) ≠ 0))).card
        < (univ.filter (fun v => ZMod.unitsMap (pred_dvd p r) v = 1)).card) :
    ∀ u, Φ u = -ε * Φ (-u) := by
  intro u
  by_contra hne
  have hΨ : Φ u + ε * Φ (-u) ≠ 0 := fun h0 => hne (by linear_combination h0)
  apply absurd (hcount u)
  apply not_lt.2
  apply Finset.card_le_card_of_injOn (fun n => u * n)
  · intro n hn
    have hn' := (mem_filter.1 hn).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [map_mul, hn', mul_one]
    · have hinv := lemmaN hr Φ hε h u n hn'
      by_contra hboth
      push Not at hboth
      apply hΨ
      rw [← hinv, hboth.1, hboth.2, mul_zero, add_zero]
  · intro x _ y _ hxy
    exact mul_left_cancel hxy

theorem unitsMap_one_trivial {p : ℕ} (n0 : (ZMod (p ^ 1))ˣ) : ZMod.unitsMap (pred_dvd p 1) n0 = 1 := by
  apply Units.ext
  show (_ : ZMod 1) = _
  exact Subsingleton.elim _ _

theorem lemmaN_b {p : ℕ} [hp : Fact p.Prime] (Φ : (ZMod (p ^ 1))ˣ → ℂ)
    (h : ∀ ψ : DirichletCharacter ℂ (p ^ 1), ψ.IsPrimitive → ψ (-1) = -1 →
      ∑ u : (ZMod (p ^ 1))ˣ, ψ (u : ZMod (p ^ 1)) * Φ u = 0) :
    ∀ u, Φ u = Φ (-u) := by
  intro u
  have h1 := lemmaN le_rfl Φ (Or.inr rfl) h u (-1) (unitsMap_one_trivial _)
  rw [mul_neg_one, neg_neg] at h1
  linear_combination (-1/2 : ℂ) * h1

theorem lemmaN_c_const {p : ℕ} [hp : Fact p.Prime] (Φ : (ZMod (p ^ 1))ˣ → ℂ)
    (h : ∀ ψ : DirichletCharacter ℂ (p ^ 1), ψ.IsPrimitive → ψ (-1) = 1 →
      ∑ u : (ZMod (p ^ 1))ˣ, ψ (u : ZMod (p ^ 1)) * Φ u = 0) :
    ∀ u, Φ u + Φ (-u) = Φ 1 + Φ (-1) := by
  intro u
  have h1 := lemmaN le_rfl Φ (Or.inl rfl) h 1 u (unitsMap_one_trivial _)
  rw [one_mul, one_mul] at h1
  linear_combination h1

theorem lemmaN_c {p : ℕ} [hp : Fact p.Prime] (Φ : (ZMod (p ^ 1))ˣ → ℂ)
    (h : ∀ ψ : DirichletCharacter ℂ (p ^ 1), ψ.IsPrimitive → ψ (-1) = 1 →
      ∑ u : (ZMod (p ^ 1))ˣ, ψ (u : ZMod (p ^ 1)) * Φ u = 0)
    (hcard : (univ.filter (fun v : (ZMod (p ^ 1))ˣ => Φ v + Φ (-v) ≠ 0)).card < p - 1) :
    ∀ u, Φ u = -Φ (-u) := by
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hc := lemmaN_c_const Φ h
  have hzero : Φ 1 + Φ (-1) = 0 := by
    by_contra hne
    have hall : univ.filter (fun v : (ZMod (p ^ 1))ˣ => Φ v + Φ (-v) ≠ 0) = univ := by
      ext v; simp only [mem_filter, mem_univ, true_and, iff_true]; rw [hc v]; exact hne
    rw [hall, card_univ, ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp.out] at hcard
    exact lt_irrefl _ hcard
  intro u
  have := hc u
  rw [hzero] at this
  linear_combination this

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem ne_one_of_primitive7 {ψ : DirichletCharacter ℂ (7 ^ 1)} (hψ : ψ.IsPrimitive) : ψ ≠ 1 := by
  rintro rfl
  have : (1 : DirichletCharacter ℂ (7 ^ 1)).conductor = 7 ^ 1 := hψ
  rw [DirichletCharacter.conductor_one] at this
  norm_num at this

theorem sum_units_eq_zero7 {χ : DirichletCharacter ℂ (7 ^ 1)} (hχ : χ ≠ 1) :
    ∑ u : (ZMod (7 ^ 1))ˣ, χ (u : ZMod (7 ^ 1)) = 0 := by
  have := Erdos634.LemmaSC.sum_units_eq_sum χ (fun _ => (1 : ℂ))
  simp only [mul_one] at this
  rw [this]
  exact MulChar.sum_eq_zero_of_ne_one hχ

theorem lemmaN_c_witness : ∃ Φ : (ZMod (7 ^ 1))ˣ → ℂ, Φ 1 ≠ 0 ∧
    (∀ ψ : DirichletCharacter ℂ (7 ^ 1), ψ.IsPrimitive → ψ (-1) = 1 →
      ∑ u : (ZMod (7 ^ 1))ˣ, ψ (u : ZMod (7 ^ 1)) * Φ u = 0) ∧
    (univ.filter (fun v : (ZMod (7 ^ 1))ˣ => Φ v + Φ (-v) ≠ 0)).card < 7 - 1 := by
  have hm1 : (-1 : ZMod (7 ^ 1)) ≠ 1 := by decide
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hm1
  have ho : χ (-1) = -1 := χ.even_or_odd.resolve_left hχ
  refine ⟨fun u => χ (u : ZMod (7 ^ 1)), by simp, ?_, ?_⟩
  · intro ψ _ hψe
    have hne : ψ * χ ≠ 1 := by
      intro h1
      have := congrArg (fun φ : DirichletCharacter ℂ (7 ^ 1) => φ (-1)) h1
      simp only [MulChar.coeToFun_mul, Pi.mul_apply, hψe, ho] at this
      rw [MulChar.one_apply (isUnit_one.neg)] at this
      norm_num at this
    have := sum_units_eq_zero7 hne
    simpa only [MulChar.coeToFun_mul, Pi.mul_apply] using this
  · have : univ.filter (fun v : (ZMod (7 ^ 1))ˣ =>
        χ (v : ZMod (7 ^ 1)) + χ ((-v : (ZMod (7 ^ 1))ˣ) : ZMod (7 ^ 1)) ≠ 0) = ∅ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
      rw [Units.val_neg, neg_eq_neg_one_mul (v : ZMod (7 ^ 1)), map_mul, ho]; ring
    rw [this]; simp

theorem lemmaN_c_control :
    (∀ ψ : DirichletCharacter ℂ (7 ^ 1), ψ.IsPrimitive → ψ (-1) = 1 →
      ∑ u : (ZMod (7 ^ 1))ˣ, ψ (u : ZMod (7 ^ 1)) * (fun _ => (1 : ℂ)) u = 0) ∧
    ¬ (∀ u : (ZMod (7 ^ 1))ˣ, (fun _ => (1 : ℂ)) u = -(fun _ => (1 : ℂ)) (-u)) := by
  refine ⟨fun ψ hψ _ => ?_, fun hall => ?_⟩
  · simp only [mul_one]; exact sum_units_eq_zero7 (ne_one_of_primitive7 hψ)
  · have := hall 1; norm_num at this

theorem card_N_49 : (univ.filter (fun v : (ZMod (7 ^ 2))ˣ =>
    ZMod.unitsMap (pred_dvd 7 2) v = 1)).card = 7 := by
  haveI : NeZero (7 ^ (2 - 1)) := ⟨by norm_num⟩
  have h := Erdos634.LemmaSC.fiber_card (n := 7 ^ 2) (d := 7 ^ (2 - 1)) (pred_dvd 7 2)
  have ht1 : (7 ^ 2 : ℕ).totient = 42 := by
    rw [Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num
  have ht2 : (7 ^ (2 - 1) : ℕ).totient = 6 := by
    rw [show 2 - 1 = 1 from rfl, pow_one, Nat.totient_prime (by norm_num)]
  rw [ht1, ht2] at h
  have : ((univ.filter (fun v : (ZMod (7 ^ 2))ˣ => ZMod.unitsMap (pred_dvd 7 2) v = 1)).card : ℂ)
      = ((7 : ℕ) : ℂ) := by rw [h]; norm_num
  exact_mod_cast this

theorem lemmaN_a_witness : ∃ Φ : (ZMod (7 ^ 2))ˣ → ℂ, Φ 1 ≠ 0 ∧
    (∀ ψ : DirichletCharacter ℂ (7 ^ 2), ψ.IsPrimitive → ψ (-1) = 1 →
      ∑ u : (ZMod (7 ^ 2))ˣ, ψ (u : ZMod (7 ^ 2)) * Φ u = 0) ∧
    (∀ u : (ZMod (7 ^ 2))ˣ,
      (univ.filter (fun v => ZMod.unitsMap (pred_dvd 7 2) v = ZMod.unitsMap (pred_dvd 7 2) u ∧
        (Φ v ≠ 0 ∨ Φ (-v) ≠ 0))).card
        < (univ.filter (fun v => ZMod.unitsMap (pred_dvd 7 2) v = 1)).card) := by
  have h1m : (1 : (ZMod (7 ^ 2))ˣ) ≠ -1 := by decide
  refine ⟨fun u => (if u = 1 then 1 else 0) - (if u = -1 then 1 else 0), ?_, ?_, ?_⟩
  · simp [h1m]
  · intro ψ _ hψ
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ,
      if_true, Units.val_one, Units.val_neg, MulChar.map_one, hψ, sub_self]
  · intro u
    rw [card_N_49]
    have hsub : univ.filter (fun v : (ZMod (7 ^ 2))ˣ =>
        ZMod.unitsMap (pred_dvd 7 2) v = ZMod.unitsMap (pred_dvd 7 2) u ∧
        (((if v = 1 then (1 : ℂ) else 0) - (if v = -1 then 1 else 0)) ≠ 0 ∨
         ((if -v = 1 then (1 : ℂ) else 0) - (if -v = -1 then 1 else 0)) ≠ 0))
        ⊆ {1, -1} := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_insert, mem_singleton]
      by_contra hne
      push Not at hne
      have h1 : -v ≠ 1 := fun h => hne.2 (by rw [← h, neg_neg])
      have h2 : -v ≠ -1 := fun h => hne.1 (neg_injective h)
      simp [hne.1, hne.2, h1, h2] at hv
    calc _ ≤ ({1, -1} : Finset (ZMod (7 ^ 2))ˣ).card := card_le_card hsub
      _ ≤ 2 := card_le_two
      _ < 7 := by norm_num

end Erdos634.LemmaSN
end PackMod_12_07

section PackMod_12_08
open scoped Classical

namespace Erdos634.Geometry

structure GridChar (R : Type*) [CommRing R] where
  L : AddSubgroup Real.Angle
  pi_mem : ((Real.pi : ℝ) : Real.Angle) ∈ L
  ψ : AddChar L R
  ψ_pi : ψ ⟨((Real.pi : ℝ) : Real.Angle), pi_mem⟩ = -1
  anchor : Real.Angle

namespace GridChar

variable {R : Type*} [CommRing R] (G : GridChar R)

noncomputable def chi (θ : Real.Angle) : R := if h : θ ∈ G.L then G.ψ ⟨θ, h⟩ else 0

theorem chi_of_mem {θ : Real.Angle} (h : θ ∈ G.L) : G.chi θ = G.ψ ⟨θ, h⟩ := dif_pos h

theorem chi_add {l l' : Real.Angle} (hl : l ∈ G.L) (hl' : l' ∈ G.L) :
    G.chi (l + l') = G.chi l * G.chi l' := by
  rw [G.chi_of_mem (G.L.add_mem hl hl'), G.chi_of_mem hl, G.chi_of_mem hl']
  exact AddChar.map_add_eq_mul G.ψ ⟨l, hl⟩ ⟨l', hl'⟩

theorem chi_zero : G.chi 0 = 1 := by
  rw [G.chi_of_mem G.L.zero_mem]
  exact AddChar.map_zero_eq_one G.ψ

theorem chi_pi : G.chi ((Real.pi : ℝ) : Real.Angle) = -1 := by
  rw [G.chi_of_mem G.pi_mem]
  exact G.ψ_pi

noncomputable def rep (θ : Real.Angle) : Real.Angle :=
  if θ - G.anchor ∈ G.L then G.anchor else (QuotientAddGroup.mk θ : Real.Angle ⧸ G.L).out

theorem sub_rep_mem (θ : Real.Angle) : θ - G.rep θ ∈ G.L := by
  unfold rep
  split_ifs with h
  · exact h
  · obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_mul G.L θ
    rw [hl, show θ - (θ + (l : Real.Angle)) = -(l : Real.Angle) by abel]
    exact G.L.neg_mem l.2

theorem rep_add (θ : Real.Angle) {l : Real.Angle} (hl : l ∈ G.L) : G.rep (θ + l) = G.rep θ := by
  unfold rep
  have hiff : (θ + l - G.anchor ∈ G.L) ↔ (θ - G.anchor ∈ G.L) := by
    rw [show θ + l - G.anchor = (θ - G.anchor) + l by abel]
    exact G.L.add_mem_cancel_right hl
  have hmk : (QuotientAddGroup.mk (θ + l) : Real.Angle ⧸ G.L) = QuotientAddGroup.mk θ :=
    QuotientAddGroup.mk_add_of_mem θ hl
  by_cases h : θ - G.anchor ∈ G.L
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, hmk]

noncomputable def val (θ : Real.Angle) : R := G.chi (θ - G.rep θ)

theorem val_add (θ : Real.Angle) {l : Real.Angle} (hl : l ∈ G.L) :
    G.val (θ + l) = G.chi l * G.val θ := by
  unfold val
  rw [G.rep_add θ hl, show θ + l - G.rep θ = (θ - G.rep θ) + l by abel,
    G.chi_add (G.sub_rep_mem θ) hl, mul_comm]

theorem val_anchor : G.val G.anchor = 1 := by
  have h : G.rep G.anchor = G.anchor := by
    unfold rep
    rw [if_pos (by rw [sub_self]; exact G.L.zero_mem)]
  unfold val
  rw [h, sub_self, G.chi_zero]

noncomputable def weight (d : Dir) : R := G.val d.angle

theorem weight_odd (d : Dir) : G.weight (Dir.neg d) = - G.weight d := by
  unfold weight
  rw [Dir.angle_neg, G.val_add _ G.pi_mem, G.chi_pi, neg_one_mul]

theorem val_sq (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) (θ : Real.Angle) :
    G.val θ * G.val θ = 1 :=
  hsq _ (G.sub_rep_mem θ)

end GridChar

def signChar {A : Type*} [AddCommGroup A] (χ : A →+ ZMod 2) : AddChar A ℝ where
  toFun x := if χ x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro a b
    simp only [map_add]
    have hcase : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases hcase (χ a) with h1 | h1 <;> rcases hcase (χ b) with h2 | h2 <;>
      simp [h1, h2, h11, h10]

theorem signChar_apply {A : Type*} [AddCommGroup A] (χ : A →+ ZMod 2) (x : A) :
    signChar χ x = if χ x = 0 then 1 else -1 := rfl

noncomputable def rangePre {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle) (x : φ.range) : A :=
  Classical.choose (AddMonoidHom.mem_range.mp x.2)

theorem rangePre_spec {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle) (x : φ.range) :
    φ (rangePre φ x) = x :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp x.2)

noncomputable def rangeChar {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ ZMod 2) (hker : ∀ a, φ a = 0 → χ a = 0) : φ.range →+ ZMod 2 where
  toFun x := χ (rangePre φ x)
  map_zero' := by
    have h := rangePre_spec φ 0
    exact hker _ (by rw [h]; rfl)
  map_add' := by
    intro x y
    have hx := rangePre_spec φ x
    have hy := rangePre_spec φ y
    have hxy := rangePre_spec φ (x + y)
    have h0 : φ (rangePre φ (x + y) - rangePre φ x - rangePre φ y) = 0 := by
      rw [map_sub, map_sub, hxy, hx, hy, AddSubgroup.coe_add]
      abel
    have h1 := hker _ h0
    rw [map_sub, map_sub] at h1
    linear_combination h1

theorem rangeChar_apply {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ ZMod 2) (hker : ∀ a, φ a = 0 → χ a = 0) (a : A) :
    rangeChar φ χ hker ⟨φ a, AddMonoidHom.mem_range.mpr ⟨a, rfl⟩⟩ = χ a := by
  show χ (rangePre φ ⟨φ a, _⟩) = χ a
  have hs := rangePre_spec φ ⟨φ a, AddMonoidHom.mem_range.mpr ⟨a, rfl⟩⟩
  have h0 : φ (rangePre φ ⟨φ a, AddMonoidHom.mem_range.mpr ⟨a, rfl⟩⟩ - a) = 0 := by
    rw [map_sub, hs]; exact sub_self _
  have h1 := hker _ h0
  rw [map_sub] at h1
  linear_combination h1

noncomputable def GridChar.ofHom {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ ZMod 2) (hker : ∀ a, φ a = 0 → χ a = 0) (a₀ : A)
    (hπ : φ a₀ = ((Real.pi : ℝ) : Real.Angle)) (hχ : χ a₀ = 1) (anchor : Real.Angle) :
    GridChar ℝ where
  L := φ.range
  pi_mem := AddMonoidHom.mem_range.mpr ⟨a₀, hπ⟩
  ψ := signChar (rangeChar φ χ hker)
  ψ_pi := by
    have h := rangeChar_apply φ χ hker a₀
    have e : (⟨((Real.pi : ℝ) : Real.Angle), AddMonoidHom.mem_range.mpr ⟨a₀, hπ⟩⟩ : φ.range)
        = ⟨φ a₀, AddMonoidHom.mem_range.mpr ⟨a₀, rfl⟩⟩ := Subtype.ext hπ.symm
    rw [e, signChar_apply, h, hχ]
    simp
  anchor := anchor

theorem GridChar.ofHom_chi {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ ZMod 2) (hker : ∀ a, φ a = 0 → χ a = 0) (a₀ : A)
    (hπ : φ a₀ = ((Real.pi : ℝ) : Real.Angle)) (hχ : χ a₀ = 1) (anchor : Real.Angle) (a : A) :
    (GridChar.ofHom φ χ hker a₀ hπ hχ anchor).chi (φ a) = if χ a = 0 then 1 else -1 := by
  rw [GridChar.chi_of_mem _ (AddMonoidHom.mem_range.mpr ⟨a, rfl⟩)]
  show signChar (rangeChar φ χ hker) ⟨φ a, _⟩ = _
  rw [signChar_apply, rangeChar_apply]

theorem GridChar.ofHom_sq {A : Type*} [AddCommGroup A] (φ : A →+ Real.Angle)
    (χ : A →+ ZMod 2) (hker : ∀ a, φ a = 0 → χ a = 0) (a₀ : A)
    (hπ : φ a₀ = ((Real.pi : ℝ) : Real.Angle)) (hχ : χ a₀ = 1) (anchor : Real.Angle) :
    ∀ l ∈ (GridChar.ofHom φ χ hker a₀ hπ hχ anchor).L,
      (GridChar.ofHom φ χ hker a₀ hπ hχ anchor).chi l
        * (GridChar.ofHom φ χ hker a₀ hπ hχ anchor).chi l = 1 := by
  intro l hl
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.mp hl
  rw [GridChar.ofHom_chi]
  split_ifs <;> norm_num

end Erdos634.Geometry
end PackMod_12_08

section PackMod_12_09
namespace Erdos634.Geometry

variable {N : ℕ}

def HasStraightEdgeSums (above below : Plane → ℝ) (E : Set Plane) : Prop :=
  ∀ v ∈ E, above v = Real.pi ∧ below v = Real.pi

theorem below_is_pi_of_straight (above below : Plane → ℝ) (E : Set Plane)
    (h : HasStraightEdgeSums above below E) {v : Plane} (hv : v ∈ E) :
    below v = Real.pi := (h v hv).2

theorem straight_sums_to_two_pi (above below : Plane → ℝ) (E : Set Plane)
    (h : HasStraightEdgeSums above below E) {v : Plane} (hv : v ∈ E) :
    above v + below v = 2 * Real.pi := by
  obtain ⟨ha, hb⟩ := h v hv
  rw [ha, hb]; ring

theorem angle_sum_of_half_disc (S r : ℝ) (hr : 0 < r)
    (h : S / 2 * r ^ 2 = Real.pi / 2 * r ^ 2) : S = Real.pi := by
  have hr2 : (0:ℝ) < r ^ 2 := by positivity
  have : S / 2 = Real.pi / 2 := by
    field_simp at h
    nlinarith [h, hr2]
  linarith

theorem half_split (above below : ℝ) (htot : above + below = 2 * Real.pi)
    (habove : above = Real.pi) : below = Real.pi := by
  rw [habove] at htot; linarith

theorem half_ball_area (g : Plane →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0)
    {x : Plane} (hx : g x = 0) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r)
      = ENNReal.ofReal (Real.pi / 2 * r ^ 2) := by
  have h := volume_halfplane_inter_ball_at g hL hx r
  rw [volume_ball_plane x hr] at h
  have hsplit : ENNReal.ofReal (Real.pi * r ^ 2)
      = (2 : ENNReal) * ENNReal.ofReal (Real.pi / 2 * r ^ 2) := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [hsplit] at h
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h

theorem below_angle_sum_of_area {N : ℕ} (D : Dissection N) (p : Plane)
    (below : Finset (Fin N)) (r : ℝ) (hr : 0 < r)
    (hcontrib : ∀ i ∈ below, MeasureTheory.volume ((D.tile i).carrier ∩ Metric.ball p r)
        = ENNReal.ofReal ((D.tile i).localAngle p / 2 * r ^ 2))
    (harea : ∑ i ∈ below, MeasureTheory.volume ((D.tile i).carrier ∩ Metric.ball p r)
        = ENNReal.ofReal (Real.pi / 2 * r ^ 2)) :
    ∑ i ∈ below, (D.tile i).localAngle p = Real.pi := by
  rw [Finset.sum_congr rfl hcontrib,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
        have := (D.tile i).localAngle_nonneg p; positivity)] at harea
  have hnn : (0:ℝ) ≤ ∑ i ∈ below, (D.tile i).localAngle p / 2 * r ^ 2 :=
    Finset.sum_nonneg (fun i _ => by have := (D.tile i).localAngle_nonneg p; positivity)
  have heq := (ENNReal.ofReal_eq_ofReal_iff hnn (by positivity)).mp harea
  have hpull : ∑ i ∈ below, (D.tile i).localAngle p / 2 * r ^ 2
      = (∑ i ∈ below, (D.tile i).localAngle p) * (r ^ 2 / 2) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have key : (∑ i ∈ below, (D.tile i).localAngle p) * (r ^ 2 / 2) = Real.pi * (r ^ 2 / 2) := by
    rw [← hpull, heq]; ring
  exact mul_right_cancel₀ (by positivity) key

theorem harea_of_covering {N : ℕ} (D : Dissection N) (below : Finset (Fin N)) (p : Plane)
    {r : ℝ} (hr : 0 ≤ r) (g : Plane →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0) (hx : g p = 0)
    (hcov : (⋃ i ∈ below, ((D.tile i).carrier ∩ Metric.ball p r))
            = {y : Plane | 0 ≤ g y} ∩ Metric.ball p r) :
    ∑ i ∈ below, MeasureTheory.volume ((D.tile i).carrier ∩ Metric.ball p r)
      = ENNReal.ofReal (Real.pi / 2 * r ^ 2) := by
  have hsum : MeasureTheory.volume (⋃ i ∈ below, ((D.tile i).carrier ∩ Metric.ball p r))
      = ∑ i ∈ below, MeasureTheory.volume ((D.tile i).carrier ∩ Metric.ball p r) := by
    refine MeasureTheory.measure_biUnion_finset₀ ?_ ?_
    · intro i _ j _ hij
      exact MeasureTheory.measure_mono_null
        (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (D.aedisjoint hij)
    · intro i _
      exact ((D.tile i).nullMeasurableSet).inter
        Metric.isOpen_ball.measurableSet.nullMeasurableSet
  rw [← hsum, hcov, half_ball_area g hL hx hr]

theorem below_angle_sum_of_covering {N : ℕ} (D : Dissection N) (below : Finset (Fin N))
    (p : Plane) {r : ℝ} (hr : 0 < r) (g : Plane →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0) (hx : g p = 0)
    (hcontrib : ∀ i ∈ below, MeasureTheory.volume ((D.tile i).carrier ∩ Metric.ball p r)
        = ENNReal.ofReal ((D.tile i).localAngle p / 2 * r ^ 2))
    (hcov : (⋃ i ∈ below, ((D.tile i).carrier ∩ Metric.ball p r))
            = {y : Plane | 0 ≤ g y} ∩ Metric.ball p r) :
    ∑ i ∈ below, (D.tile i).localAngle p = Real.pi :=
  below_angle_sum_of_area D p below r hr hcontrib
    (harea_of_covering D below p hr.le g hL hx hcov)

theorem Tri.carrier_subset_halfplane_affine (T : Tri) (g : Plane →ᵃ[ℝ] ℝ)
    (h : ∀ i, 0 ≤ g (T.pts i)) : ∀ y ∈ T.carrier, 0 ≤ g y := by
  have hlin : ∀ y z : Plane, g y - g z = g.linear y - g.linear z := by
    intro y z
    have := g.map_vadd z (y - z)
    simp [vadd_eq_add, map_sub] at this
    linarith [this]
  intro y hy
  have key := T.carrier_subset_halfplane (-g.linear) (-(g.linear (T.pts 0)) + g (T.pts 0)) ?_ y hy
  · simp only [LinearMap.neg_apply] at key
    linarith [h 0, key, hlin y (T.pts 0)]
  · intro i
    simp only [LinearMap.neg_apply]
    linarith [h i, hlin (T.pts i) (T.pts 0)]

end Erdos634.Geometry
end PackMod_12_09

section PackMod_12_10
namespace Erdos634.MarchRunStep

open Erdos634.Geometry Erdos634.MarchCoords

theorem circle_x (u0 u1 b c f : ℝ) (hf : 0 < f)
    (h1 : u0 ^ 2 + u1 ^ 2 = c ^ 2) (h2 : (u0 - f) ^ 2 + u1 ^ 2 = b ^ 2) :
    u0 = (c ^ 2 - b ^ 2 + f ^ 2) / (2 * f) := by
  have key : 2 * f * u0 = c ^ 2 - b ^ 2 + f ^ 2 := by nlinarith [h1, h2]
  field_simp
  linarith [key]

theorem bg_abscissa (u0 u1 f : ℝ) (hf : 1 < f)
    (h1 : u0 ^ 2 + u1 ^ 2 = (f ^ 2) ^ 2)
    (h2 : (u0 - f) ^ 2 + u1 ^ 2 = (f ^ 2 - 1) ^ 2) :
    u0 = dBG f := by
  have hf0 : 0 < f := lt_trans zero_lt_one hf
  rw [circle_x u0 u1 (f ^ 2 - 1) (f ^ 2) f hf0 h1 h2]
  unfold dBG; field_simp; ring

theorem gb_abscissa (v0 v1 f : ℝ) (hf : 1 < f)
    (h1 : v0 ^ 2 + v1 ^ 2 = (f ^ 2 - 1) ^ 2)
    (h2 : (v0 - f) ^ 2 + v1 ^ 2 = (f ^ 2) ^ 2) :
    v0 = dGB f := by
  have hf0 : 0 < f := lt_trans zero_lt_one hf
  rw [circle_x v0 v1 (f ^ 2) (f ^ 2 - 1) f hf0 h1 h2]
  unfold dGB; field_simp; ring

theorem heights_agree (u0 u1 v0 v1 f : ℝ) (hf : 1 < f)
    (hu : u0 ^ 2 + u1 ^ 2 = (f ^ 2) ^ 2) (hu0 : u0 = dBG f)
    (hv : v0 ^ 2 + v1 ^ 2 = (f ^ 2 - 1) ^ 2) (hv0 : v0 = dGB f)
    (hup : 0 < u1) (hvp : 0 < v1) : u1 = v1 := by
  have hf0 : (0:ℝ) < f := lt_trans zero_lt_one hf
  have hfne : f ≠ 0 := ne_of_gt hf0
  have hq1 : u1 ^ 2 = (f ^ 2) ^ 2 - dBG f ^ 2 := by rw [← hu0]; linarith [hu]
  have hq2 : v1 ^ 2 = (f ^ 2 - 1) ^ 2 - dGB f ^ 2 := by rw [← hv0]; linarith [hv]
  have hbgc : dBG f ^ 2 + Erdos634.MarchCoords.h2 f = (f ^ 2) ^ 2 := bg_left f hfne
  have hgbb : dGB f ^ 2 + Erdos634.MarchCoords.h2 f = (f ^ 2 - 1) ^ 2 := gb_left f hfne
  have hsq : u1 ^ 2 = v1 ^ 2 := by rw [hq1, hq2]; linarith [hbgc, hgbb]
  nlinarith [hsq, hup, hvp]

theorem run_step_bg_gb_dies {N : ℕ} (D : Dissection N) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    {k₁ k₂ : Fin 3} (f : ℝ) (hf : 1 < f)
    (A B Dd X₁ X₂ : Plane)
    (hp₁ : (D.tile i₁).pts k₁ = B) (hp₁A : (D.tile i₁).pts (k₁ + 1) = A)
    (hp₁X : (D.tile i₁).pts (k₁ + 2) = X₁)
    (hp₂ : (D.tile i₂).pts k₂ = B) (hp₂D : (D.tile i₂).pts (k₂ + 1) = Dd)
    (hp₂X : (D.tile i₂).pts (k₂ + 2) = X₂)
    (hAB0 : B 0 - A 0 = f) (hAB1 : B 1 - A 1 = 0)
    (hBD0 : Dd 0 - B 0 = f) (hBD1 : Dd 1 - B 1 = 0)
    (hX1A : (X₁ 0 - A 0) ^ 2 + (X₁ 1 - A 1) ^ 2 = (f ^ 2) ^ 2)
    (hX1B : (X₁ 0 - B 0) ^ 2 + (X₁ 1 - B 1) ^ 2 = (f ^ 2 - 1) ^ 2)
    (hX2B : (X₂ 0 - B 0) ^ 2 + (X₂ 1 - B 1) ^ 2 = (f ^ 2 - 1) ^ 2)
    (hX2D : (X₂ 0 - Dd 0) ^ 2 + (X₂ 1 - Dd 1) ^ 2 = (f ^ 2) ^ 2)
    (hup1 : 0 < X₁ 1 - B 1) (hup2 : 0 < X₂ 1 - B 1) :
    False := by
  have hsub : ∀ (x y : Plane) (j : Fin 2), (x - y) j = x j - y j := fun _ _ _ => rfl
  
  have hA1B : A 1 = B 1 := by linarith [hAB1]
  have hu1 : X₁ 1 - A 1 = X₁ 1 - B 1 := by rw [hA1B]
  have hu0eq : X₁ 0 - A 0 = dBG f := by
    refine bg_abscissa _ _ f hf hX1A ?_
    have : X₁ 0 - A 0 - f = X₁ 0 - B 0 := by linarith [hAB0]
    rw [this, hu1]; exact hX1B
  
  have hv0eq : X₂ 0 - B 0 = dGB f := by
    refine gb_abscissa _ _ f hf hX2B ?_
    have : X₂ 0 - B 0 - f = X₂ 0 - Dd 0 := by linarith [hBD0]
    have h2' : X₂ 1 - B 1 = X₂ 1 - Dd 1 := by linarith [hBD1]
    rw [this, h2']; exact hX2D
  
  have hX1Arw : (X₁ 0 - A 0) ^ 2 + (X₁ 1 - B 1) ^ 2 = (f ^ 2) ^ 2 := by
    rw [← hu1]; exact hX1A
  have hh : X₁ 1 - B 1 = X₂ 1 - B 1 :=
    heights_agree _ _ _ _ f hf hX1Arw hu0eq hX2B hv0eq hup1 hup2
  
  refine Erdos634.MarchKill.bg_gb_dies D hne (hp₁.trans hp₂.symm) f (X₁ 1 - B 1) hf hup1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hp₁A, hp₁, hsub]; linarith [hAB0]
  · rw [hp₁A, hp₁, hsub]; linarith [hAB1]
  · rw [hp₁X, hp₁, hsub]
    have : X₁ 0 - B 0 = (X₁ 0 - A 0) - f := by linarith [hAB0]
    rw [this, hu0eq]
  · rw [hp₁X, hp₁, hsub]
  · rw [hp₂D, hp₂, hsub]; linarith [hBD0]
  · rw [hp₂D, hp₂, hsub]; linarith [hBD1]
  · rw [hp₂X, hp₂, hsub, hv0eq]
  · rw [hp₂X, hp₂, hsub]; linarith [hh]

theorem dist_sq_plane (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem run_step_bg_gb_dies_of_dist {N : ℕ} (D : Dissection N) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    {k₁ k₂ : Fin 3} (f : ℝ) (hf : 1 < f)
    (A B Dd X₁ X₂ : Plane)
    (hp₁ : (D.tile i₁).pts k₁ = B) (hp₁A : (D.tile i₁).pts (k₁ + 1) = A)
    (hp₁X : (D.tile i₁).pts (k₁ + 2) = X₁)
    (hp₂ : (D.tile i₂).pts k₂ = B) (hp₂D : (D.tile i₂).pts (k₂ + 1) = Dd)
    (hp₂X : (D.tile i₂).pts (k₂ + 2) = X₂)
    (hAB0 : B 0 - A 0 = f) (hAB1 : B 1 - A 1 = 0)
    (hBD0 : Dd 0 - B 0 = f) (hBD1 : Dd 1 - B 1 = 0)
    (hd1A : dist X₁ A = f ^ 2) (hd1B : dist X₁ B = f ^ 2 - 1)
    (hd2B : dist X₂ B = f ^ 2 - 1) (hd2D : dist X₂ Dd = f ^ 2)
    (hup1 : 0 < X₁ 1 - B 1) (hup2 : 0 < X₂ 1 - B 1) :
    False := by
  refine run_step_bg_gb_dies D hne f hf A B Dd X₁ X₂ hp₁ hp₁A hp₁X hp₂ hp₂D hp₂X
    hAB0 hAB1 hBD0 hBD1 ?_ ?_ ?_ ?_ hup1 hup2
  · rw [← dist_sq_plane, hd1A]
  · rw [← dist_sq_plane, hd1B]
  · rw [← dist_sq_plane, hd2B]
  · rw [← dist_sq_plane, hd2D]

end Erdos634.MarchRunStep
end PackMod_12_10

section PackMod_12_11
open MeasureTheory Set

namespace Erdos634.KMoment

open Erdos634.Geometry Erdos634.AreaDet

def qstd (i j : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (j + 2), ((j + 1).choose l : ℚ) * (-1) ^ l / (((j : ℚ) + 1) * ((i : ℚ) + l + 1))

noncomputable def E2 : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem E2_mp : MeasurePreserving E2 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

theorem E2_apply (x : Plane) : E2 x = (x 0, x 1) := rfl

def Tset : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem stdCarrier_eq : stdCarrier = E2 ⁻¹' Tset := by
  ext x; rw [mem_stdCarrier_iff]; rfl

theorem Tset_closed : IsClosed Tset := by
  have h : Tset = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}) := by
    ext p; simp [Tset, Set.mem_inter_iff]
  rw [h]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem Tset_compact : IsCompact Tset := by
  apply ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset Tset_closed
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

theorem inner_int (i j : ℕ) (x : ℝ) :
    ∫ y, Tset.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) (x, y)
      = (Icc (0 : ℝ) 1).indicator (fun x => x ^ i * ((1 - x) ^ (j + 1) / (j + 1))) x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx]
    have e : (fun y => Tset.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) (x, y))
        = (Icc (0 : ℝ) (1 - x)).indicator (fun y => x ^ i * y ^ j) := by
      funext y
      by_cases hy : y ∈ Icc (0 : ℝ) (1 - x)
      · rw [indicator_of_mem hy, indicator_of_mem]
        exact ⟨hx.1, hy.1, by linarith [hy.2]⟩
      · rw [indicator_of_notMem hy, indicator_of_notMem]
        rintro ⟨_, h2, h3⟩; exact hy ⟨h2, by simp only at h3; linarith⟩
    rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hx.2]), intervalIntegral.integral_const_mul,
      integral_pow]
    congr 1; ring
  · rw [indicator_of_notMem hx]
    have e : (fun y => Tset.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) (x, y)) = fun _ => 0 := by
      funext y
      rw [indicator_of_notMem]
      rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by simp only at h2 h3; linarith⟩
    rw [e, integral_zero]

theorem outer_int (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ i * ((1 - x) ^ (j + 1) / (j + 1)) = (qstd i j : ℝ) := by
  have hexp : ∀ x : ℝ, x ^ i * ((1 - x) ^ (j + 1) / (j + 1))
      = ∑ l ∈ Finset.range (j + 2),
          (((j + 1).choose l : ℝ) * (-1) ^ l / ((j : ℝ) + 1)) * x ^ (i + l) := by
    intro x
    have hb : (1 - x) ^ (j + 1) = ∑ l ∈ Finset.range (j + 1 + 1),
        (-x) ^ l * 1 ^ (j + 1 - l) * ((j + 1).choose l : ℝ) := by
      rw [← add_pow]; ring
    rw [hb, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [neg_pow, one_pow, pow_add]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun l _ => by
    exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
  unfold qstd; push_cast
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i : ℝ) + l + 1 ≠ 0 := by positivity
  field_simp
  simp

theorem integral_std (i j : ℕ) :
    ∫ x in stdCarrier, (x 0) ^ i * (x 1) ^ j = (qstd i j : ℝ) := by
  rw [stdCarrier_eq]
  have h := E2_mp.setIntegral_preimage_emb E2.measurableEmbedding
    (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) Tset
  simp only [E2_apply] at h
  rw [h, ← integral_indicator Tset_closed.measurableSet]
  have hint : Integrable (Tset.indicator (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j)) volume := by
    rw [integrable_indicator_iff Tset_closed.measurableSet]
    exact ((continuous_fst.pow i).mul (continuous_snd.pow j)).continuousOn.integrableOn_compact
      Tset_compact
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [inner_int]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, outer_int]

end Erdos634.KMoment
end PackMod_12_11

section PackMod_12_12
namespace Erdos634.CertGeom

open Erdos634.Geometry Metric

theorem carrier_subset_of_pts_mem {t T : Tri} (h : ∀ k, t.pts k ∈ T.carrier) :
    t.carrier ⊆ T.carrier :=
  convexHull_min (Set.range_subset_iff.mpr h) T.convex

theorem le_of_forall_pts_le {t : Tri} (f : Plane →ᵃ[ℝ] ℝ) {c : ℝ} (h : ∀ k, f (t.pts k) ≤ c) :
    ∀ x ∈ t.carrier, f x ≤ c := by
  have hconv : Convex ℝ (f ⁻¹' Set.Iic c) := (convex_Iic c).affine_preimage f
  have hsub : t.carrier ⊆ f ⁻¹' Set.Iic c :=
    convexHull_min (Set.range_subset_iff.mpr h) hconv
  exact fun x hx => hsub hx

theorem mem_carrier_of_combo (T : Tri) (x : Plane) (w : Fin 3 → ℝ)
    (hsum : w 0 + w 1 + w 2 = 1) (hnn : ∀ k, 0 ≤ w k)
    (hx : x = w 0 • T.pts 0 + w 1 • T.pts 1 + w 2 • T.pts 2) :
    x ∈ T.carrier := by
  rw [T.carrier_eq_nonneg_coord]
  intro k
  rw [Erdos634.Subdivision.Tri.coord_eq_of_combo T x w hsum hx k]
  exact hnn k

theorem interiors_disjoint_of_separating {t u : Tri} (f : Plane →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0)
    (c : ℝ) (h1 : ∀ x ∈ t.carrier, f x ≤ c) (h2 : ∀ x ∈ u.carrier, c ≤ f x) :
    Disjoint (interior t.carrier) (interior u.carrier) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hxt : x ∈ t.carrier := interior_subset hx1
  have hxu : x ∈ u.carrier := interior_subset hx2
  have hxc : f x = c := le_antisymm (h1 x hxt) (h2 x hxu)
  
  set g : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ Plane c - f with hg
  have hglin : g.linear ≠ 0 := by
    intro hcon
    apply hf
    have : (AffineMap.const ℝ Plane c).linear - f.linear = 0 := hcon
    have hzero : (AffineMap.const ℝ Plane c).linear = 0 := rfl
    rw [hzero, zero_sub, neg_eq_zero] at this
    exact this
  have hgx : g x = 0 := by simp [hg, hxc]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx1)
  obtain ⟨y, hy, hyneg⟩ := Erdos634.Geometry.exists_neg_near_of_affine_zero g hglin hgx hr
  have hyt : y ∈ t.carrier := hball hy
  have : c < f y := by
    have hgy : g y = c - f y := rfl
    rw [hgy] at hyneg
    linarith
  exact absurd (h1 y hyt) (not_le.mpr this)

theorem pairwise_disjoint_of_separating {N : ℕ} (tile : Fin N → Tri)
    (sep : ∀ i j, i ≠ j → ∃ (f : Plane →ᵃ[ℝ] ℝ) (_ : f.linear ≠ 0) (c : ℝ),
      (∀ x ∈ (tile i).carrier, f x ≤ c) ∧ (∀ x ∈ (tile j).carrier, c ≤ f x)) :
    Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier) := by
  intro i j hij
  obtain ⟨f, hf, c, h1, h2⟩ := sep i j hij
  exact interiors_disjoint_of_separating f hf c h1 h2

noncomputable def lineFun (px py qx qy : ℝ) : Plane →ᵃ[ℝ] ℝ where
  toFun v := (qx - px) * (v 1 - py) - (v 0 - px) * (qy - py)
  linear :=
    { toFun := fun w => (qx - px) * w 1 - w 0 * (qy - py)
      map_add' := by intro w z; simp only [PiLp.add_apply]; ring
      map_smul' := by intro c w; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' := by
    intro v w
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

@[simp] theorem lineFun_apply (px py qx qy : ℝ) (v : Plane) :
    lineFun px py qx qy v = (qx - px) * (v 1 - py) - (v 0 - px) * (qy - py) := rfl

theorem lineFun_linear_ne_zero {px py qx qy : ℝ} (h : px ≠ qx ∨ py ≠ qy) :
    (lineFun px py qx qy).linear ≠ 0 := by
  intro hcon
  set e0 : Plane := EuclideanSpace.single 0 (1 : ℝ) with he0
  set e1 : Plane := EuclideanSpace.single 1 (1 : ℝ) with he1
  have hb00 : e0 0 = 1 := by simp [he0]
  have hb01 : e0 1 = 0 := by simp [he0]
  have hb10 : e1 0 = 0 := by simp [he1]
  have hb11 : e1 1 = 1 := by simp [he1]
  have h0 : (lineFun px py qx qy).linear e0 = 0 := by rw [hcon]; rfl
  have h1 : (lineFun px py qx qy).linear e1 = 0 := by rw [hcon]; rfl
  have eq0 : (qx - px) * e0 1 - e0 0 * (qy - py) = 0 := h0
  have eq1 : (qx - px) * e1 1 - e1 0 * (qy - py) = 0 := h1
  rw [hb00, hb01] at eq0
  rw [hb10, hb11] at eq1
  rcases h with h | h
  · exact h (by linarith)
  · exact h (by linarith)

end Erdos634.CertGeom
end PackMod_12_12

section PackMod_12_13
namespace Erdos634.CertBridge

open Erdos634.Geometry MeasureTheory

noncomputable def ofCert {N : ℕ} (target model : Tri) (tile : Fin N → Tri)
    (hd01 : ∀ i, dist ((tile i).pts 0) ((tile i).pts 1) = dist (model.pts 0) (model.pts 1))
    (hd12 : ∀ i, dist ((tile i).pts 1) ((tile i).pts 2) = dist (model.pts 1) (model.pts 2))
    (hd20 : ∀ i, dist ((tile i).pts 2) ((tile i).pts 0) = dist (model.pts 2) (model.pts 0))
    (hsub : ∀ i, (tile i).carrier ⊆ target.carrier)
    (hdisj : Pairwise fun i j =>
      Disjoint (interior (tile i).carrier) (interior (tile j).carrier))
    (hdet : ∑ i, |Erdos634.AreaDet.detTri (tile i)| = |Erdos634.AreaDet.detTri target|) :
    CongruentDissection N where
  toDissection := Erdos634.AreaDet.ofDetCertificate target tile hsub hdisj hdet
  model := model
  tiles_congruent := fun i =>
    Erdos634.SssCongruent.congruent_of_dist_three (hd01 i) (hd12 i) (hd20 i)

section
variable {N : ℕ} (target model : Tri) (tile : Fin N → Tri)
  (hd01 : ∀ i, dist ((tile i).pts 0) ((tile i).pts 1) = dist (model.pts 0) (model.pts 1))
  (hd12 : ∀ i, dist ((tile i).pts 1) ((tile i).pts 2) = dist (model.pts 1) (model.pts 2))
  (hd20 : ∀ i, dist ((tile i).pts 2) ((tile i).pts 0) = dist (model.pts 2) (model.pts 0))
  (hsub : ∀ i, (tile i).carrier ⊆ target.carrier)
  (hdisj : Pairwise fun i j =>
    Disjoint (interior (tile i).carrier) (interior (tile j).carrier))
  (hdet : ∑ i, |Erdos634.AreaDet.detTri (tile i)| = |Erdos634.AreaDet.detTri target|)

@[simp] theorem ofCert_target :
    (ofCert target model tile hd01 hd12 hd20 hsub hdisj hdet).target = target := rfl

@[simp] theorem ofCert_model :
    (ofCert target model tile hd01 hd12 hd20 hsub hdisj hdet).model = model := rfl

include hd01 hd12 hd20 hsub hdisj hdet in

theorem ofCert_volume :
    volume target.carrier = (N : ENNReal) * volume model.carrier :=
  Erdos634.CongruentArea.congruentDissection_volume_target
    (ofCert target model tile hd01 hd12 hd20 hsub hdisj hdet)

end

end Erdos634.CertBridge
end PackMod_12_13

section PackMod_12_14
namespace Erdos634.Ladder

open Erdos634.Geometry Erdos634.Subdivision Erdos634.DissectionMap MeasureTheory

noncomputable def isoAff (f : Plane ≃ᵢ Plane) : Plane ≃ᵃ[ℝ] Plane :=
  f.toRealAffineIsometryEquiv.toAffineEquiv

@[simp] theorem isoAff_coe (f : Plane ≃ᵢ Plane) : ⇑(isoAff f) = ⇑f := rfl

theorem congruent_mapTri (f : Plane ≃ᵢ Plane) (T : Tri) : T.Congruent (mapTri (isoAff f) T) :=
  ⟨f, Equiv.refl _, fun k => rfl⟩

variable {N : ℕ} (A B C : Plane)

theorem ladder (hindep : AffineIndependent ℝ ![A, B, C])
    (D : CongruentDissection N) (hT : D.target = (⟨![A, B, C], hindep⟩ : Tri))
    (k : ℕ) (hk : 0 < k) :
    ∃ E : CongruentDissection (k * k * N),
      E.target = bigTri A B C hindep k hk ∧ E.model = D.model := by
  classical
  set LD := ladderDissection A B C hindep k hk with hLD
  
  have hcong : ∀ n, Tri.Congruent (⟨![A, B, C], hindep⟩ : Tri) (LD.tile n) :=
    fun n => ladderDissection_congruent A B C hindep k hk n
  choose f σ hf using hcong
  
  set inner : Fin (k * k) → Dissection N :=
    fun n => mapDissection (isoAff (f n)) D.toDissection with hinner
  have hin : ∀ n, ((inner n).target).carrier = (LD.tile n).carrier := by
    intro n
    show (mapTri (isoAff (f n)) D.target).carrier = _
    rw [mapTri_carrier, hT, isoAff_coe]
    exact Erdos634.CongruentArea.image_carrier_of_congruent (hf n)
  refine ⟨{ Erdos634.Compose.compose LD inner hin with
            model := D.model
            tiles_congruent := ?_ }, ?_, rfl⟩
  · intro n
    show Tri.Congruent (mapTri (isoAff (f _)) (D.tile _)) D.model
    exact (congruent_mapTri (f _) (D.tile _)).symm.trans (D.tiles_congruent _)
  · rfl

end Erdos634.Ladder
end PackMod_12_14

section PackMod_12_15
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem Dissection.flux_cancel (D : Dissection N) (f : Dir → E)
    (hodd : ∀ d, f (Dir.neg d) = - f d) :
    ∑ i, (D.tile i).flux f = D.target.flux f := by
  rw [D.flux_sum_eq, D.sum_split, D.interior_flux_zero f hodd, zero_add, D.side_flux]

theorem CongruentDissection.flux_cancel (D : CongruentDissection N) (f : Dir → E)
    (hodd : ∀ d, f (Dir.neg d) = - f d) :
    ∑ i, (D.tile i).flux f = D.target.flux f :=
  D.toDissection.flux_cancel f hodd

theorem Dissection.interior_length_balance (D : Dissection N) (d : Dir) :
    ∑ e ∈ D.intEdges.filter (fun e => D.eDir e = d), D.eLen e
      = ∑ e ∈ D.intEdges.filter (fun e => D.eDir e = Dir.neg d), D.eLen e := by
  let w : Dir → ℝ := fun d' => (if d' = d then 1 else 0) - (if d' = Dir.neg d then 1 else 0)
  have hw : ∀ d', w (Dir.neg d') = - w d' := by
    intro d'
    have F1 : (Dir.neg d' = d) ↔ (d' = Dir.neg d) := by
      constructor
      · intro h; rw [← h, Dir.neg_involutive d']
      · intro h; rw [h, Dir.neg_involutive d]
    have F2 : (Dir.neg d' = Dir.neg d) ↔ (d' = d) :=
      ⟨fun h => Dir.neg_involutive.injective h, fun h => by rw [h]⟩
    show (if Dir.neg d' = d then (1:ℝ) else 0) - (if Dir.neg d' = Dir.neg d then 1 else 0)
      = -((if d' = d then (1:ℝ) else 0) - (if d' = Dir.neg d then 1 else 0))
    simp only [F1, F2]
    ring
  have h0 := D.interior_flux_zero w hw
  simp only [smul_eq_mul, w, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at h0
  rw [Finset.sum_filter, Finset.sum_filter]
  linarith

end Erdos634.Geometry
end PackMod_12_15

