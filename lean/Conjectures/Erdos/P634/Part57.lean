import Conjectures.Erdos.P634.Part01
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part06
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part25
import Conjectures.Erdos.P634.Part32
import Conjectures.Erdos.P634.Part55
import Conjectures.Erdos.P634.Part56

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

section PackMod_57_01
open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LemmaCAssemble
  Erdos634.Draft.LemmaCShapes

namespace Erdos634.Draft.LemmaCFinal

theorem key3 : ∀ p q r k : Fin 3, p ≠ q → p ≠ r → q ≠ r → k = p ∨ k = q ∨ k = r := by decide

theorem sum3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : f i + f j + f l = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
    ext k; simp [key3 i j l k hij hil hjl]
  have h := Fin.sum_univ_three f
  rw [huniv, Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]),
    Finset.sum_singleton] at h
  rw [← h, add_assoc]

theorem irr_transfer (y w : ℝ) (a b : ℚ) (h : y = a * w + b * Real.pi) (hy : IrrPi y) :
    IrrPi w := by
  rintro ⟨q, hq⟩
  exact hy ⟨a * q + b, by rw [h, hq]; push_cast; ring⟩

noncomputable def permOf (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![a, b, c]
    ((by decide : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → Function.Bijective ![i, j, l])
      a b c hab hac hbc)

theorem permOf_0 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOf a b c hab hac hbc 0 = a := rfl
theorem permOf_1 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOf a b c hab hac hbc 1 = b := rfl
theorem permOf_2 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOf a b c hab hac hbc 2 = c := rfl

theorem sim_of_TA {N : ℕ} (D : CongruentDissection N) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : TA (fun k => D.target.angleAt k) (D.model.angleAt a) (D.model.angleAt b)
      (D.model.angleAt c)) : SimilarTM D := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  let τ : Equiv.Perm (Fin 3) := σ.symm.trans (permOf a b c hab hac hbc)
  have hτ : ∀ k, D.target.angleAt k = D.model.angleAt (τ k) := by
    intro k
    obtain ⟨m, rfl⟩ := σ.surjective k
    have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases fin3 m with rfl | rfl | rfl
    · simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, permOf_0]; exact h0
    · simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, permOf_1]; exact h1
    · simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply, permOf_2]; exact h2
  obtain ⟨μ, hμ⟩ := Erdos634.Draft.LemmaCSimilar.sides_of_angles D.target D.model τ hτ
  exact ⟨μ, τ, fun k => ⟨hτ k, hμ k⟩⟩

theorem caseSixty {N : ℕ} (D : CongruentDissection N) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hirr : ∃ m, IrrPi (D.model.angleAt m))
    (hsum : D.model.angleAt i + D.model.angleAt j + D.model.angleAt l = Real.pi)
    (hrel : -D.model.angleAt i - D.model.angleAt j + 2 * D.model.angleAt l = 0) : SixtyTile D := by
  have hl : D.model.angleAt l = Real.pi / 3 := by linarith
  have hj : D.model.angleAt j = 2 * Real.pi / 3 - D.model.angleAt i := by linarith
  have hIrr : IrrPi (D.model.angleAt i) := by
    obtain ⟨m, hm⟩ := hirr
    rcases key3 i j l m hij hil hjl with rfl | rfl | rfl
    · exact hm
    · exact irr_transfer _ _ (-1) (2 / 3) (by rw [hj]; push_cast; ring) hm
    · exact irr_transfer _ _ 0 (1 / 3) (by rw [hl]; push_cast; ring) hm
  refine ⟨D.model.angleAt i, D.model.oppLen i, D.model.oppLen j, D.model.oppLen l, hIrr,
    permOf i j l hij hil hjl, ?_, rfl, ?_, rfl, ?_, rfl⟩
  · rw [permOf_0]
  · rw [permOf_1, hj]
  · rw [permOf_2, hl]

theorem caseThreeTwo {N : ℕ} (D : CongruentDissection N) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hirr : ∃ m, IrrPi (D.model.angleAt m)) (hns : ¬ SimilarTM D)
    (hsum : D.model.angleAt i + D.model.angleAt j + D.model.angleAt l = Real.pi)
    (hrel : -D.model.angleAt i + D.model.angleAt j + 2 * D.model.angleAt l = 0)
    (P Q R : Fin 3 → ℕ)
    (hθ : ∀ k, D.target.angleAt k = (P k : ℝ) * D.model.angleAt i + (Q k : ℝ) * D.model.angleAt j
      + (R k : ℝ) * D.model.angleAt l)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 2) (hR : R 0 + R 1 + R 2 = 3)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) : ThreeTwoCase D := by
  have hu : D.model.angleAt i = 2 * D.model.angleAt l + D.model.angleAt j := by linarith
  have hr2 : 3 * D.model.angleAt l + 2 * D.model.angleAt j = Real.pi := by linarith
  have hj : D.model.angleAt j = Real.pi / 2 - 3 / 2 * D.model.angleAt l := by linarith
  have hIrr : IrrPi (D.model.angleAt l) := by
    obtain ⟨m, hm⟩ := hirr
    rcases key3 i j l m hij hil hjl with rfl | rfl | rfl
    · exact irr_transfer _ _ (1 / 2) (1 / 2) (by rw [hu, hj]; push_cast; ring) hm
    · exact irr_transfer _ _ (-3 / 2) (1 / 2) (by rw [hj]; push_cast; ring) hm
    · exact hm
  have hdata : D.model.ThreeAlphaData (D.model.angleAt l) (D.model.angleAt j)
      (D.model.oppLen l) (D.model.oppLen j) (D.model.oppLen i) :=
    ⟨permOf l j i hjl.symm hil.symm hij.symm, by rw [permOf_0], rfl, by rw [permOf_1], rfl,
      by rw [permOf_2, hu], rfl⟩
  refine ⟨_, _, _, _, _, hIrr, hr2, hdata, ?_⟩
  rcases shapes_threeTwo (fun k => D.target.angleAt k) _ _ _ P Q R hu hr2 hθ hP hQ hR hpos with
    h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact absurd (sim_of_TA D l j i hjl.symm hil.symm hij.symm h) hns

theorem caseTwoAlpha {N : ℕ} (D : CongruentDissection N) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hirr : ∃ m, IrrPi (D.model.angleAt m)) (hns : ¬ SimilarTM D)
    (hsum : D.model.angleAt i + D.model.angleAt j + D.model.angleAt l = Real.pi)
    (hrel : -D.model.angleAt i + 0 * D.model.angleAt j + 2 * D.model.angleAt l = 0)
    (P Q R : Fin 3 → ℕ)
    (hθ : ∀ k, D.target.angleAt k = (P k : ℝ) * D.model.angleAt i + (Q k : ℝ) * D.model.angleAt j
      + (R k : ℝ) * D.model.angleAt l)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 1) (hR : R 0 + R 1 + R 2 = 3)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) : TwoAlphaCase D := by
  have hu : D.model.angleAt i = 2 * D.model.angleAt l := by linarith
  have hv : D.model.angleAt j = Real.pi - 3 * D.model.angleAt l := by linarith
  have hIrr : IrrPi (D.model.angleAt l) := by
    obtain ⟨m, hm⟩ := hirr
    rcases key3 i j l m hij hil hjl with rfl | rfl | rfl
    · exact irr_transfer _ _ 2 0 (by rw [hu]; push_cast; ring) hm
    · exact irr_transfer _ _ (-3) 1 (by rw [hv]; push_cast; ring) hm
    · exact hm
  have hdata : D.model.TwoAlphaData (D.model.angleAt l) (D.model.oppLen l) (D.model.oppLen j)
      (D.model.oppLen i) :=
    ⟨permOf l j i hjl.symm hil.symm hij.symm, by rw [permOf_0], rfl, by rw [permOf_1, hv], rfl,
      by rw [permOf_2, hu], rfl⟩
  refine ⟨_, _, _, _, hIrr, hdata, ?_⟩
  rcases shapes_twoAlpha (fun k => D.target.angleAt k) _ _ _ P Q R hu hv hθ hP hQ hR hpos with h | h
  · obtain ⟨σ, h0, h1, -⟩ := h
    exact ⟨σ 0, σ 1, fun e => absurd (σ.injective e) (by decide), h0, h1⟩
  · exact absurd (sim_of_TA D l j i hjl.symm hil.symm hij.symm h) hns

theorem caseRight {N : ℕ} (D : CongruentDissection N) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hirr : ∃ m, IrrPi (D.model.angleAt m)) (hns : ¬ SimilarTM D)
    (hsum : D.model.angleAt i + D.model.angleAt j + D.model.angleAt l = Real.pi)
    (hrel : -D.model.angleAt i + D.model.angleAt j + D.model.angleAt l = 0)
    (P Q R : Fin 3 → ℕ)
    (hθ : ∀ k, D.target.angleAt k = (P k : ℝ) * D.model.angleAt i + (Q k : ℝ) * D.model.angleAt j
      + (R k : ℝ) * D.model.angleAt l)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 2) (hR : R 0 + R 1 + R 2 = 2)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) : RightCase D := by
  have hu : D.model.angleAt i = Real.pi / 2 := by linarith
  have hw : D.model.angleAt l = Real.pi / 2 - D.model.angleAt j := by linarith
  have hlpos : 0 < D.model.angleAt l := Erdos634.MarchFlank.cornerAngle_pos D.model l
  have hjpos : 0 < D.model.angleAt j := Erdos634.MarchFlank.cornerAngle_pos D.model j
  have hIrr : IrrPi (D.model.angleAt j) := by
    obtain ⟨m, hm⟩ := hirr
    rcases key3 i j l m hij hil hjl with rfl | rfl | rfl
    · exact absurd ⟨1 / 2, by rw [hu]; push_cast; ring⟩ hm
    · exact hm
    · exact irr_transfer _ _ (-1) (1 / 2) (by rw [hw]; push_cast; ring) hm
  have hirrat : Irrational (D.model.angleAt j / Real.pi) := by
    rintro ⟨q, hq⟩
    apply hIrr
    refine ⟨q, ?_⟩
    have := Real.pi_pos.ne'
    field_simp at hq ⊢
    linarith
  refine ⟨D.model.angleAt j, hjpos, by linarith, hirrat, ⟨j, i, hij.symm, rfl, hu⟩, ?_⟩
  rcases shapes_right (fun k => D.target.angleAt k) _ _ _ P Q R hu hw hθ hP hQ hR hpos with
    h | h | h
  · obtain ⟨σ, h0, h1, -⟩ := h
    exact ⟨D.model.angleAt j, Or.inl rfl, σ 0, σ 1,
      fun e => absurd (σ.injective e) (by decide), h0, h1⟩
  · obtain ⟨σ, -, h1, h2⟩ := h
    exact ⟨D.model.angleAt l, Or.inr hw, σ 1, σ 2,
      fun e => absurd (σ.injective e) (by decide), h1, h2⟩
  · exact absurd (sim_of_TA D i j l hij hil hjl h) hns

theorem caseTwoPiThree {N : ℕ} (D : CongruentDissection N) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hirr : ∃ m, IrrPi (D.model.angleAt m)) (hns : ¬ SimilarTM D)
    (hsum : D.model.angleAt i + D.model.angleAt j + D.model.angleAt l = Real.pi)
    (hrel : -D.model.angleAt i + 2 * D.model.angleAt j + 2 * D.model.angleAt l = 0)
    (P Q R : Fin 3 → ℕ)
    (hθ : ∀ k, D.target.angleAt k = (P k : ℝ) * D.model.angleAt i + (Q k : ℝ) * D.model.angleAt j
      + (R k : ℝ) * D.model.angleAt l)
    (hP : P 0 + P 1 + P 2 = 0) (hQ : Q 0 + Q 1 + Q 2 = 3) (hR : R 0 + R 1 + R 2 = 3)
    (hpos : ∀ k, 1 ≤ P k + Q k + R k) : TwoPiThreeCase D := by
  have hu : D.model.angleAt i = 2 * Real.pi / 3 := by linarith
  have hv : D.model.angleAt j = Real.pi / 3 - D.model.angleAt l := by linarith
  have hIrr : IrrPi (D.model.angleAt l) := by
    obtain ⟨m, hm⟩ := hirr
    rcases key3 i j l m hij hil hjl with rfl | rfl | rfl
    · exact absurd ⟨2 / 3, by rw [hu]; push_cast; ring⟩ hm
    · exact irr_transfer _ _ (-1) (1 / 3) (by rw [hv]; push_cast; ring) hm
    · exact hm
  have hdata : D.model.TwoPiThreeData (D.model.angleAt l) (D.model.oppLen l) (D.model.oppLen j)
      (D.model.oppLen i) :=
    ⟨permOf l j i hjl.symm hil.symm hij.symm, by rw [permOf_0], rfl, by rw [permOf_1, hv], rfl,
      by rw [permOf_2, hu], rfl⟩
  have hθ' : ∀ k, D.target.angleAt k = (P k : ℝ) * D.model.angleAt i
      + (Q k : ℝ) * (Real.pi / 3 - D.model.angleAt l) + (R k : ℝ) * D.model.angleAt l := by
    intro k; rw [hθ k, hv]
  refine ⟨_, _, _, _, hIrr, hdata, ?_⟩
  rcases shapes_twoPiThree (fun k => D.target.angleAt k) _ _ _ P Q R hu rfl hθ' hP hQ hR hpos with
    h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · have h' : TA (fun k => D.target.angleAt k) (D.model.angleAt l) (D.model.angleAt j)
        (D.model.angleAt i) := by rw [hv]; exact h
    exact absurd (sim_of_TA D l j i hjl.symm hil.symm hij.symm h') hns

theorem lemmaC_general {N : ℕ} (D : CongruentDissection N)
    (hirr : ∃ k, IrrPi (D.model.angleAt k)) (hns : ¬ SimilarTM D) :
    RightCase D ∨ TwoAlphaCase D ∨ SixtyTile D ∨ TwoPiThreeCase D ∨ ThreeTwoCase D := by
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  by_cases iso : ∃ p q : Fin 3, p ≠ q ∧ D.model.angleAt p = D.model.angleAt q
  · obtain ⟨p, q, hpq, he⟩ := iso
    have h3 : ∀ p q : Fin 3, p ≠ q → ∃ r, p ≠ r ∧ q ≠ r := by decide
    obtain ⟨r, hpr, hqr⟩ := h3 p q hpq
    exact absurd (Erdos634.Draft.LemmaCIso.iso_similar D p q r hpq hpr hqr he hirr) hns
  push Not at iso
  set α := D.model.angleAt 0 with hα
  set β := D.model.angleAt 1 with hβ
  set γ := D.model.angleAt 2 with hγ
  have hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α := rfl
  have hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β := rfl
  have hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ := rfl
  have hαβ : α ≠ β := iso 0 1 (by decide)
  have hαγ : α ≠ γ := iso 0 2 (by decide)
  have hβγ : β ≠ γ := iso 1 2 (by decide)
  have hpos : ∀ m, 0 < D.model.angleAt m := fun m => Erdos634.MarchFlank.cornerAngle_pos D.model m
  have hlt : ∀ m, D.model.angleAt m < Real.pi := fun m =>
    Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model m
  have hxm : ∀ m, (![α, β, γ] : Fin 3 → ℝ) m = D.model.angleAt m := by
    intro m; rcases fin3 m with rfl | rfl | rfl <;> rfl
  have hirr' : ∃ i, ¬ ∃ r : ℚ, (![α, β, γ] : Fin 3 → ℝ) i = (r : ℝ) * Real.pi := by
    obtain ⟨k, hk⟩ := hirr
    exact ⟨k, by rw [hxm]; exact hk⟩
  have hne := Erdos634.Draft.LemmaCSimilar.cfig_ne_of_notSimilar D α β γ hmα hmβ hmγ hαβ hαγ hβγ
    (hpos 0) (hpos 1) (hpos 2) (hlt 0) (hlt 1) (hlt 2) hns
  obtain ⟨d, hd1, hd2, hd3, hd4, hd5, hd6⟩ := lemmaC_geometric D α β γ hmα hmβ hmγ hαβ hαγ hβγ
    (hpos 0) (hpos 1) (hpos 2) (hlt 0) (hlt 1) (hlt 2) hirr' hne
  have hm : d 0 = -1 ∨ d 1 = -1 ∨ d 2 = -1 := by
    obtain ⟨j, hj⟩ := hd3; rcases fin3 j with rfl | rfl | rfl <;> simp_all
  have hp : 0 < d 0 ∨ 0 < d 1 ∨ 0 < d 2 := by
    obtain ⟨j, hj⟩ := hd4; rcases fin3 j with rfl | rfl | rfl <;> simp_all
  obtain ⟨i, j, l, hij, hjl, hil, hmem⟩ := Erdos634.Draft.LemmaCArith.enum_six (d 0) (d 1) (d 2)
    (hd2 0) (hd2 1) (hd2 2) hm hp hd5
  have hdi : ∀ m, (![d 0, d 1, d 2] : Fin 3 → ℤ) m = d m := by
    intro m; rcases fin3 m with rfl | rfl | rfl <;> rfl
  simp only [hdi, Erdos634.Draft.LemmaCArith.sixVectors, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hmem
  
  have hsumπ : D.model.angleAt i + D.model.angleAt j + D.model.angleAt l = Real.pi := by
    rw [sum3 (fun m => D.model.angleAt m) i j l hij hil hjl]
    exact Erdos634.Geometry.cornerAngle_sum D.model
  have hrel : (d i : ℝ) * D.model.angleAt i + (d j : ℝ) * D.model.angleAt j
      + (d l : ℝ) * D.model.angleAt l = 0 := by
    rw [sum3 (fun m => (d m : ℝ) * D.model.angleAt m) i j l hij hil hjl]
    exact hd6
  
  have hcorner := fun kk => Erdos634.Draft.LemmaCFigures.corner_figure D α β γ hmα hmβ hmγ hαβ hαγ
    hβγ (hpos 0) (hpos 1) (hpos 2) (hlt 0) (hlt 1) (hlt 2) kk
  set P : Fin 3 → ℕ := fun k => cnt D (D.model.angleAt i) (D.target.pts k) with hP
  set Q : Fin 3 → ℕ := fun k => cnt D (D.model.angleAt j) (D.target.pts k) with hQ
  set R : Fin 3 → ℕ := fun k => cnt D (D.model.angleAt l) (D.target.pts k) with hR
  have hθ : ∀ k, D.target.angleAt k = (P k : ℝ) * D.model.angleAt i + (Q k : ℝ) * D.model.angleAt j
      + (R k : ℝ) * D.model.angleAt l := by
    intro k
    have h := (hcorner k).2.1
    have h2 := sum3 (fun m => ((cnt D (D.model.angleAt m) (D.target.pts k) : ℕ) : ℝ) *
      D.model.angleAt m) i j l hij hil hjl
    have hk : D.target.angleAt k = cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) := rfl
    rw [hk, ← h]
    simp only [hP, hQ, hR]
    simp only [cnt] at h2 ⊢
    linarith [h2]
  have hposk : ∀ k, 1 ≤ P k + Q k + R k := by
    intro k
    have h : 1 ≤ cnt D (D.model.angleAt 0) (D.target.pts k)
        + cnt D (D.model.angleAt 1) (D.target.pts k) + cnt D (D.model.angleAt 2) (D.target.pts k) :=
      (hcorner k).2.2
    have h2 := sum3 (fun m => cnt D (D.model.angleAt m) (D.target.pts k)) i j l hij hil hjl
    simp only [hP, hQ, hR]
    omega
  have htot : ∀ m, cnt D (D.model.angleAt m) (D.target.pts 0) + cnt D (D.model.angleAt m) (D.target.pts 1)
      + cnt D (D.model.angleAt m) (D.target.pts 2) = cfig D ![α, β, γ] m := by
    intro m
    simp only [cfig, Fin.sum_univ_three, hxm]
  have hPt : ∀ e : ℤ, d i = e → P 0 + P 1 + P 2 = (1 + e).toNat := by
    intro e he; have := hd1 i; have := htot i; simp only [hP]; omega
  have hQt : ∀ e : ℤ, d j = e → Q 0 + Q 1 + Q 2 = (1 + e).toNat := by
    intro e he; have := hd1 j; have := htot j; simp only [hQ]; omega
  have hRt : ∀ e : ℤ, d l = e → R 0 + R 1 + R 2 = (1 + e).toNat := by
    intro e he; have := hd1 l; have := htot l; simp only [hR]; omega
  have hc : ∀ (a b c : ℤ), d i = a → d j = b → d l = c →
      (a : ℝ) * D.model.angleAt i + (b : ℝ) * D.model.angleAt j + (c : ℝ) * D.model.angleAt l = 0 := by
    intro a b c ha hb hc'
    have := hrel; rw [ha, hb, hc'] at this; exact this
  rcases hmem with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exfalso
    have := hc _ _ _ e1 e2 e3
    push_cast at this
    exact iso i j hij (by linarith)
  · refine Or.inr (Or.inl (caseTwoAlpha D i j l hij hil hjl hirr hns hsumπ ?_ P Q R hθ ?_ ?_ ?_ hposk))
    · have := hc _ _ _ e1 e2 e3; push_cast at this; linarith
    · rw [hPt _ e1]; rfl
    · rw [hQt _ e2]; rfl
    · rw [hRt _ e3]; rfl
  · refine Or.inl (caseRight D i j l hij hil hjl hirr hns hsumπ ?_ P Q R hθ ?_ ?_ ?_ hposk)
    · have := hc _ _ _ e1 e2 e3; push_cast at this; linarith
    · rw [hPt _ e1]; rfl
    · rw [hQt _ e2]; rfl
    · rw [hRt _ e3]; rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inr (caseThreeTwo D i j l hij hil hjl hirr hns hsumπ ?_ P Q R hθ ?_ ?_ ?_ hposk))))
    · have := hc _ _ _ e1 e2 e3; push_cast at this; linarith
    · rw [hPt _ e1]; rfl
    · rw [hQt _ e2]; rfl
    · rw [hRt _ e3]; rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inl (caseTwoPiThree D i j l hij hil hjl hirr hns hsumπ ?_ P Q R hθ ?_ ?_ ?_ hposk))))
    · have := hc _ _ _ e1 e2 e3; push_cast at this; linarith
    · rw [hPt _ e1]; rfl
    · rw [hQt _ e2]; rfl
    · rw [hRt _ e3]; rfl
  · refine Or.inr (Or.inr (Or.inl (caseSixty D i j l hij hil hjl hirr hsumπ ?_)))
    have := hc _ _ _ e1 e2 e3; push_cast at this; linarith

theorem lemmaCStatement : LemmaCStatement :=
  fun _ D _ _ _ hirr hns => lemmaC_general D hirr hns

end Erdos634.Draft.LemmaCFinal
end PackMod_57_01

section PackMod_57_02
open scoped Classical
open Erdos634.Draft.TheoremPConditional

namespace Erdos634.Geometry

open Erdos634.TilePlacement (corner_multiplicities)
open Erdos634.Geometry.Dissection (congruentDissection_localAngle_mem)

lemma irrPi_ne_zero {α : ℝ} (h : IrrPi α) : α ≠ 0 :=
  fun hα => h ⟨0, by simp [hα]⟩

lemma irrPi_ne_pi {α : ℝ} (h : IrrPi α) : α ≠ Real.pi :=
  fun hα => h ⟨1, by simp [hα]⟩

lemma irrPi_ne_twoThirdsPi {α : ℝ} (h : IrrPi α) : α ≠ 2 * Real.pi / 3 :=
  fun hα => h ⟨2/3, by push_cast; linarith⟩

lemma irrPi_ne_beta {α : ℝ} (h : IrrPi α) : α ≠ Real.pi / 3 - α :=
  fun hαβ => h ⟨1/6, by push_cast; linarith⟩

lemma irrPi_beta_ne_zero {α : ℝ} (h : IrrPi α) : Real.pi / 3 - α ≠ 0 :=
  fun hb => h ⟨1/3, by push_cast; linarith⟩

lemma irrPi_beta_ne_pi {α : ℝ} (h : IrrPi α) : Real.pi / 3 - α ≠ Real.pi :=
  fun hb => h ⟨-2/3, by push_cast; linarith⟩

lemma irrPi_beta_ne_gamma {α : ℝ} (h : IrrPi α) : Real.pi / 3 - α ≠ 2 * Real.pi / 3 :=
  fun hb => h ⟨-1/3, by push_cast; linarith⟩

lemma twoThirdsPi_ne_pi : (2 * Real.pi / 3 : ℝ) ≠ Real.pi := by
  intro h; linarith [Real.pi_pos]

lemma twoThirdsPi_ne_zero : (2 * Real.pi / 3 : ℝ) ≠ 0 := by
  intro h; linarith [Real.pi_pos]

theorem f1_corner_single_tile {α : ℝ} (hirr : IrrPi α) (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * (Real.pi / 3 - α) +
            (r : ℝ) * (2 * Real.pi / 3) + (s : ℝ) * Real.pi = α) :
    p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  
  obtain ⟨hA, hB⟩ := angle_indep hirr
    (3 * ((p : ℤ) - q - 1)) ((q : ℤ) + 2 * r + 3 * s)
    (by push_cast; linarith [hsum, show (3 : ℝ) * (Real.pi / 3) = Real.pi from by ring])
  omega

lemma f1_localAngle_mem {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c) (k : Fin 3) (i : Fin N) :
    (D.tile i).localAngle (D.target.pts k) ∈
      ({α, Real.pi / 3 - α, 2 * Real.pi / 3, Real.pi, 0} : Finset ℝ) := by
  obtain ⟨σ, hσ0, -, hσ1, -, hσ2, -⟩ := hm
  
  have hA_mem : ∀ m : Fin 3, D.model.angleAt m ∈
      ({α, Real.pi / 3 - α, 2 * Real.pi / 3} : Finset ℝ) := fun m => by
    obtain ⟨j, rfl⟩ := σ.surjective m
    fin_cases j <;> simp_all [Finset.mem_insert, Finset.mem_singleton]
  
  have hmem := congruentDissection_localAngle_mem D
    (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2)
    (by simp [Tri.angleAt])
    (by simp [Tri.angleAt])
    (by simp [Tri.angleAt])
    k i
  
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h | h | h
  · have h0 := hA_mem 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h0 | h0 | h0 <;> simp [h, h0]
  · have h1 := hA_mem 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1 <;> simp [h, h1]
  · have h2 := hA_mem 2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h2 | h2 | h2 <;> simp [h, h2]
  · right; right; right; left; exact h
  · right; right; right; right; exact h

theorem f1_v1_tile_unique {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) :
    ∃ k : Fin 3,
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = α ∧
      ∃! i : Fin N, D.target.pts k ∈ (D.tile i).carrier := by
  obtain ⟨-, hgrid⟩ := hF1
  obtain ⟨σ, ha, -, -, -, -, -⟩ := hgrid
  use σ 0
  
  have hcorner : cornerAngle (D.target.pts (σ 0 + 1)) (D.target.pts (σ 0))
      (D.target.pts (σ 0 + 2)) = α := by
    show D.target.angleAt (σ 0) = α
    rw [ha]; push_cast; ring
  refine ⟨hcorner, ?_⟩
  
  have hvals : ∀ i, (D.tile i).localAngle (D.target.pts (σ 0)) ∈
      ({α, Real.pi / 3 - α, 2 * Real.pi / 3, Real.pi, 0} : Finset ℝ) :=
    fun i => f1_localAngle_mem D hm (σ 0) i
  
  have hmeq := corner_multiplicities D.toDissection
    α (Real.pi / 3 - α) (2 * Real.pi / 3)
    (irrPi_ne_beta hirr) (irrPi_ne_twoThirdsPi hirr) (irrPi_ne_pi hirr) (irrPi_ne_zero hirr)
    (irrPi_beta_ne_gamma hirr) (irrPi_beta_ne_pi hirr) (irrPi_beta_ne_zero hirr)
    twoThirdsPi_ne_pi twoThirdsPi_ne_zero Real.pi_ne_zero (σ 0) hvals
  rw [hcorner] at hmeq
  
  obtain ⟨h1, h2, h3, h4⟩ := f1_corner_single_tile hirr
    ({i | (D.tile i).localAngle (D.target.pts (σ 0)) = α} : Finset (Fin N)).card
    ({i | (D.tile i).localAngle (D.target.pts (σ 0)) = Real.pi / 3 - α} : Finset (Fin N)).card
    ({i | (D.tile i).localAngle (D.target.pts (σ 0)) = 2 * Real.pi / 3} : Finset (Fin N)).card
    ({i | (D.tile i).localAngle (D.target.pts (σ 0)) = Real.pi} : Finset (Fin N)).card
    (by push_cast at hmeq ⊢; linarith)
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
  
  have heq_of_ne : ∀ i : Fin N,
      (D.tile i).localAngle (D.target.pts (σ 0)) ≠ 0 → i = i₀ := by
    intro i hine
    have hmem := hvals i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hiα : (D.tile i).localAngle (D.target.pts (σ 0)) = α := by
      rcases hmem with h | h | h | h | h
      · exact h
      · exfalso
        have := Finset.card_eq_zero.mp h2
        have hi : i ∈ ({j | (D.tile j).localAngle (D.target.pts (σ 0)) = Real.pi / 3 - α} : Finset (Fin N)) := by
          simpa using h
        simp [this] at hi
      · exfalso
        have := Finset.card_eq_zero.mp h3
        have hi : i ∈ ({j | (D.tile j).localAngle (D.target.pts (σ 0)) = 2 * Real.pi / 3} : Finset (Fin N)) := by
          simpa using h
        simp [this] at hi
      · exfalso
        have := Finset.card_eq_zero.mp h4
        have hi : i ∈ ({j | (D.tile j).localAngle (D.target.pts (σ 0)) = Real.pi} : Finset (Fin N)) := by
          simpa using h
        simp [this] at hi
      · exact absurd h hine
    have hmemi : i ∈ ({j | (D.tile j).localAngle (D.target.pts (σ 0)) = α} : Finset (Fin N)) := by
      simpa using hiα
    rw [hi₀] at hmemi; simpa using hmemi
  
  obtain ⟨w, hw⟩ := D.toDissection.exists_tile_mem
    (subset_convexHull ℝ _ (Set.mem_range_self (σ 0)) : D.target.pts (σ 0) ∈ D.target.carrier)
  exact ⟨i₀,
    by rw [← heq_of_ne w (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hw)]; exact hw,
    fun j hj => heq_of_ne j (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hj)⟩

end Erdos634.Geometry
end PackMod_57_02

section PackMod_57_03
open scoped Classical

namespace Erdos634.Draft.F1IrrationalRatio

open Erdos634.Geometry
open Erdos634.Draft.DiscPrime (disc_not_square_prime disc_not_square_prime_ge2)

private lemma c_sq_of_twoPiThree (T : Tri) {α a b c : ℝ}
    (h : T.TwoPiThreeData α a b c) : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hl := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hl
  linarith

set_option maxHeartbeats 400000 in

theorem f1_b_over_c_irrational
    {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hα  : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm  : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    (hμ  : 0 < μ)
    (hN  : N.Prime) :
    ¬ ∃ (r : ℚ), b = (r : ℝ) * c := by
  
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  
  have hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2 := c_sq_of_twoPiThree D.model hm
  
  have hpin : c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1) :=
    Erdos634.Draft.F1AlgebraPin.f1_pin_of_prime D hα hm hF1 hμ hN
  
  have hN2  : (2 : ℝ) ≤ (N : ℝ)    := by exact_mod_cast hN.two_le
  have hN1p : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  
  rintro ⟨r, hbrc⟩
  
  
  
  have hN1ne  : ((N : ℝ) + 1) ≠ 0 := hN1p.ne'
  have hcne   : c ≠ 0              := hc0.ne'
  have hc2pos : 0 < c ^ 2          := pow_pos hc0 2
  have hquad  : ((N : ℝ) + 1) ^ 2 * (r : ℝ) ^ 2 +
                ((N : ℝ) - 1) * ((N : ℝ) + 1) * (r : ℝ) -
                4 * (N : ℝ) = 0 := by
    rw [hbrc] at hc2
    
    have hpin' : a * ((N : ℝ) + 1) = c * ((N : ℝ) - 1) := by linarith
    
    have ha_sq : a ^ 2 * ((N : ℝ) + 1) ^ 2 = c ^ 2 * ((N : ℝ) - 1) ^ 2 := by
      linear_combination (a * ((N : ℝ) + 1) + c * ((N : ℝ) - 1)) * hpin'
    
    have h_arc : a * ((r : ℝ) * c) * ((N : ℝ) + 1) ^ 2 =
                 (r : ℝ) * c ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) + 1) := by
      linear_combination (r : ℝ) * c * ((N : ℝ) + 1) * hpin'
    
    have h1 : c ^ 2 * ((N : ℝ) + 1) ^ 2 =
              a ^ 2 * ((N : ℝ) + 1) ^ 2 +
              a * ((r : ℝ) * c) * ((N : ℝ) + 1) ^ 2 +
              (r : ℝ) ^ 2 * c ^ 2 * ((N : ℝ) + 1) ^ 2 := by
      linear_combination ((N : ℝ) + 1) ^ 2 * hc2
    
    have hkey : c ^ 2 * ((N : ℝ) + 1) ^ 2 =
                c ^ 2 * ((N : ℝ) - 1) ^ 2 +
                (r : ℝ) * c ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) + 1) +
                (r : ℝ) ^ 2 * c ^ 2 * ((N : ℝ) + 1) ^ 2 := by
      linarith [h1, ha_sq, h_arc]
    
    have hkey' : ((N : ℝ) + 1) ^ 2 = ((N : ℝ) - 1) ^ 2 +
                 (r : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) + 1) +
                 (r : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2 :=
      mul_left_cancel₀ hc2pos.ne' (by linarith)
    nlinarith [sq_nonneg ((N : ℝ) + 1), sq_nonneg ((N : ℝ) - 1), hkey']
  
  have hquad_Q : ((N : ℚ) + 1) ^ 2 * r ^ 2 +
                 ((N : ℚ) - 1) * ((N : ℚ) + 1) * r -
                 4 * (N : ℚ) = 0 := by
    have h : (((N : ℚ) + 1) ^ 2 * r ^ 2 +
              ((N : ℚ) - 1) * ((N : ℚ) + 1) * r -
              4 * (N : ℚ) : ℝ) = 0 := by push_cast; linarith [hquad]
    exact_mod_cast h
  
  
  set u_q : ℚ := 2 * ((N : ℚ) + 1) * r + ((N : ℚ) - 1) with hu_def
  have hu_rat : u_q ^ 2 = (N : ℚ) ^ 2 + 14 * (N : ℚ) + 1 := by
    rw [hu_def]; linear_combination 4 * hquad_Q
  
  
  have hmul : (u_q : ℚ) * u_q.den = u_q.num := by exact_mod_cast Rat.mul_den_eq_num u_q
  have hZ : u_q.num ^ 2 = ((N : ℤ) ^ 2 + 14 * (N : ℤ) + 1) * (u_q.den : ℤ) ^ 2 := by
    have hQ : (u_q.num : ℚ) ^ 2 =
              ((N : ℤ) ^ 2 + 14 * (N : ℤ) + 1 : ℤ) * (u_q.den : ℚ) ^ 2 := by
      calc (u_q.num : ℚ) ^ 2
          = (u_q * u_q.den) ^ 2                           := by rw [hmul]
        _ = u_q ^ 2 * (u_q.den : ℚ) ^ 2                 := by ring
        _ = ((N : ℚ) ^ 2 + 14 * (N : ℚ) + 1) * (u_q.den : ℚ) ^ 2 := by
              rw [hu_rat]
        _ = ((N : ℤ) ^ 2 + 14 * (N : ℤ) + 1 : ℤ) * (u_q.den : ℚ) ^ 2 := by push_cast; ring
    exact_mod_cast hQ
  
  have hdvd : (u_q.den : ℤ) ^ 2 ∣ u_q.num ^ 2 :=
    ⟨(N : ℤ) ^ 2 + 14 * (N : ℤ) + 1, by linear_combination hZ⟩
  
  have hcop2 : IsCoprime ((u_q.den : ℤ) ^ 2) (u_q.num ^ 2) :=
    (Rat.isCoprime_num_den u_q).symm.pow_left.pow_right
  
  have hdvd1 : (u_q.den : ℤ) ^ 2 ∣ 1 :=
    hcop2.dvd_of_dvd_mul_left (show (u_q.den : ℤ) ^ 2 ∣ u_q.num ^ 2 * 1 by simpa using hdvd)
  
  have hden1 : u_q.den = 1 := by
    have hle : (u_q.den : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd one_pos hdvd1
    have hpos : (0 : ℤ) < u_q.den := by exact_mod_cast u_q.pos
    have hle1 : u_q.den ≤ 1 := by
      have : (u_q.den : ℤ) ≤ 1 := by nlinarith [sq_nonneg ((u_q.den : ℤ) - 1)]
      exact_mod_cast this
    exact Nat.le_antisymm hle1 u_q.pos
  
  have hnum_sq : u_q.num ^ 2 = (N : ℤ) ^ 2 + 14 * (N : ℤ) + 1 := by
    rw [hden1] at hZ; simpa using hZ
  
  exact absurd hnum_sq.symm (disc_not_square_prime_ge2 N u_q.num hN)

end Erdos634.Draft.F1IrrationalRatio
end PackMod_57_03

section PackMod_57_04
open scoped Classical

namespace Erdos634.Draft.ISUReduce

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LemmaCFinal

theorem fin3_cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

variable {N : ℕ}

theorem model_angle_mem (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c) (k : Fin 3) :
    D.model.angleAt k = α ∨ D.model.angleAt k = Real.pi / 3 - α ∨
      D.model.angleAt k = 2 * Real.pi / 3 := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := hm
  obtain ⟨j, rfl⟩ := σ.surjective k
  rcases fin3_cases j with rfl | rfl | rfl
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

theorem model_angle_ne (D : CongruentDissection N) {α a b c : ℝ} (hα : IrrPi α)
    (hm : D.model.TwoPiThreeData α a b c) :
    ∀ p q : Fin 3, p ≠ q → D.model.angleAt p ≠ D.model.angleAt q := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := hm
  intro p q hpq e
  obtain ⟨p', rfl⟩ := σ.surjective p
  obtain ⟨q', rfl⟩ := σ.surjective q
  have hp : p' ≠ q' := fun h => hpq (by rw [h])
  rcases fin3_cases p' with rfl | rfl | rfl <;> rcases fin3_cases q' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hp
    | (simp only [h0, h1, h2] at e; first
       | exact hα ⟨1/6, by push_cast; linarith only [e]⟩
       | exact hα ⟨2/3, by push_cast; linarith only [e]⟩
       | exact hα ⟨-1/3, by push_cast; linarith only [e]⟩)

theorem not_similar (D : CongruentDissection N) {α a b c : ℝ} (hα : IrrPi α)
    (hm : D.model.TwoPiThreeData α a b c)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) :
    ¬ SimilarTM D := by
  rintro ⟨μ, τ, hτ⟩
  obtain ⟨i, j, hij, e⟩ := hiso
  rw [(hτ i).1, (hτ j).1] at e
  exact model_angle_ne D hα hm (τ i) (τ j) (fun h => hij (τ.injective h)) e

theorem not_right (D : CongruentDissection N) {α a b c : ℝ} (hα : IrrPi α)
    (hm : D.model.TwoPiThreeData α a b c) : ¬ RightCase D := by
  rintro ⟨α', -, -, -, ⟨p, q, -, -, hq⟩, -⟩
  rcases model_angle_mem D hm q with h | h | h <;> rw [hq] at h
  · exact hα ⟨1 / 2, by push_cast; linarith⟩
  · exact hα ⟨-1 / 6, by push_cast; linarith⟩
  · linarith [Real.pi_pos]

theorem not_twoAlpha (D : CongruentDissection N) {α a b c : ℝ} (hα : IrrPi α)
    (hm : D.model.TwoPiThreeData α a b c) : ¬ TwoAlphaCase D := by
  rintro ⟨α', a', b', c', hα', ⟨τ, h0, -, h1, -, h2, -⟩, -⟩
  obtain ⟨σ, -, -, -, -, hγ, -⟩ := hm
  obtain ⟨k, hk⟩ := τ.surjective (σ 2)
  rw [← hk] at hγ
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [h0] at hγ; exact hα' ⟨2/3, by push_cast; linarith only [hγ]⟩
  · rw [h1] at hγ; exact hα' ⟨1/9, by push_cast; linarith only [hγ]⟩
  · rw [h2] at hγ; exact hα' ⟨1/3, by push_cast; linarith only [hγ]⟩

theorem not_sixty (D : CongruentDissection N) {α a b c : ℝ} (hα : IrrPi α)
    (hm : D.model.TwoPiThreeData α a b c) : ¬ SixtyTile D := by
  rintro ⟨α', a', b', c', hα', ⟨τ, h0, -, h1, -, h2, -⟩⟩
  rcases model_angle_mem D hm (τ 2) with h | h | h <;> rw [h2] at h
  · exact hα ⟨1/3, by push_cast; linarith only [h]⟩
  · exact hα ⟨0, by push_cast; linarith only [h]⟩
  · linarith only [h, Real.pi_pos]

theorem not_threeTwo (D : CongruentDissection N) {α a b c : ℝ} (hα : IrrPi α)
    (hm : D.model.TwoPiThreeData α a b c) : ¬ ThreeTwoCase D := by
  rintro ⟨α', β', a', b', c', hα', hrel, ⟨τ, h0, -, h1, -, h2, -⟩, -⟩
  obtain ⟨σ, -, -, -, -, hγ, -⟩ := hm
  obtain ⟨k, hk⟩ := τ.surjective (σ 2)
  rw [← hk] at hγ
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [h0] at hγ; exact hα' ⟨2/3, by push_cast; linarith only [hγ, hrel]⟩
  · rw [h1] at hγ; exact hα' ⟨-1/9, by push_cast; linarith only [hγ, hrel]⟩
  · rw [h2] at hγ; exact hα' ⟨1/3, by push_cast; linarith only [hγ, hrel]⟩

theorem tgt_ne (D : CongruentDissection N) {x y z : ℝ} (h : TgtAngles D x y z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ i j : Fin 3, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  intro i j hij e
  obtain ⟨i', rfl⟩ := σ.surjective i
  obtain ⟨j', rfl⟩ := σ.surjective j
  have hp : i' ≠ j' := fun h => hij (by rw [h])
  rcases fin3_cases i' with rfl | rfl | rfl <;> rcases fin3_cases j' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hp
    | (simp only [h0, h1, h2] at e; first | exact hxy e | exact hxy e.symm | exact hxz e | exact hxz e.symm | exact hyz e | exact hyz e.symm)

theorem not_F1 (D : CongruentDissection N) {α : ℝ} (hα : IrrPi α)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) :
    ¬ F1Shape D α := by
  obtain ⟨i, j, hij, e⟩ := hiso
  rintro (h | h)
  · refine tgt_ne D h ?_ ?_ ?_ i j hij e
    · intro hh; exact hα ⟨1/3, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨1/3, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨1/3, by push_cast; linarith only [hh]⟩
  · refine tgt_ne D h ?_ ?_ ?_ i j hij e
    · intro hh; exact hα ⟨0, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨0, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨0, by push_cast; linarith only [hh]⟩

theorem not_F2to4 (D : CongruentDissection N) {α : ℝ} (hα : IrrPi α)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) :
    ¬ F2to4Shape D α := by
  obtain ⟨i, j, hij, e⟩ := hiso
  rintro (h | h | h | h | h)
  · refine tgt_ne D h ?_ ?_ ?_ i j hij e
    · intro hh; exact hα ⟨1/6, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨1/6, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨1/6, by push_cast; linarith only [hh]⟩
  · refine tgt_ne D h ?_ ?_ ?_ i j hij e
    · intro hh; exact hα ⟨0, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨1/4, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨1/5, by push_cast; linarith only [hh]⟩
  · refine tgt_ne D h ?_ ?_ ?_ i j hij e
    · intro hh; exact hα ⟨1/3, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨1/12, by push_cast; linarith only [hh]⟩
    · intro hh; exact hα ⟨2/15, by push_cast; linarith only [hh]⟩
  · refine tgt_ne D h ?_ ?_ ?_ i j hij e
    · intro hh; exact hα ⟨2/9, by push_cast; linarith only [hh]⟩
    · intro hh; linarith only [hh, Real.pi_pos]
    · intro hh; exact hα ⟨1/9, by push_cast; linarith only [hh]⟩
  · refine tgt_ne D h ?_ ?_ ?_ i j hij e
    · intro hh; exact hα ⟨1/9, by push_cast; linarith only [hh]⟩
    · intro hh; linarith only [hh, Real.pi_pos]
    · intro hh; exact hα ⟨2/9, by push_cast; linarith only [hh]⟩

theorem iso_to_isoTP (D : CongruentDissection N) {α a b c : ℝ} (hα : IrrPi α)
    (hm : D.model.TwoPiThreeData α a b c)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j)
    (hne : ¬ Equilateral D) :
    ∃ α' a' b' c' : ℝ, IrrPi α' ∧ D.model.TwoPiThreeData α' a' b' c' ∧ IsoTP D α' := by
  have hirr : ∃ k, IrrPi (D.model.angleAt k) := by
    obtain ⟨σ, h0, -⟩ := hm
    exact ⟨σ 0, by rw [h0]; exact hα⟩
  have hns := not_similar D hα hm hiso
  rcases lemmaC_general D hirr hns with h | h | h | h | h
  · exact absurd h (not_right D hα hm)
  · exact absurd h (not_twoAlpha D hα hm)
  · exact absurd h (not_sixty D hα hm)
  · obtain ⟨α', a', b', c', hα', hm', hc⟩ := h
    refine ⟨α', a', b', c', hα', hm', ?_⟩
    rcases hc with h | h | h | h
    · exact absurd h hne
    · exact h
    · exact absurd h (not_F1 D hα' hiso)
    · exact absurd h (not_F2to4 D hα' hiso)
  · exact absurd h (not_threeTwo D hα hm)

end Erdos634.Draft.ISUReduce
end PackMod_57_04

section PackMod_57_05
open scoped Classical

namespace Erdos634.Draft.F1BEdgeBoundary

open Erdos634.Geometry
open Erdos634.Row14 (NotRat rat_coeff_unique)
open Erdos634.Draft.F1AlgebraPin (f1_pin_mu_of_prime)
open Erdos634.Draft.F1IrrationalRatio (f1_b_over_c_irrational)
open Erdos634.Draft.F1AreaIdentity (F1_area_identity)

private lemma tile_edges_abc {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c) :
    ∀ (j : Fin N) (k : Fin 3),
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = a ∨
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = b ∨
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = c := by
  intro j k
  obtain ⟨m, hm_eq⟩ := D.eLen_mem ⟨j, k⟩
  have hdef : D.eLen ⟨j, k⟩ = dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) := rfl
  rw [← hdef, hm_eq]
  obtain ⟨σ, -, ha_op, -, hb_op, -, hc_op⟩ := hm
  obtain ⟨i, rfl⟩ := σ.surjective m
  fin_cases i
  · exact Or.inl ha_op
  · exact Or.inr (Or.inl hb_op)
  · exact Or.inr (Or.inr hc_op)

lemma f1_mu_ab_val {N : ℕ} {a b c μ : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hμ : 0 < μ)
    (hpin : c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1))
    (hmu  : μ * (c - a) = b)
    (harea : (N : ℝ) * b = μ ^ 2 * (a + b))
    (hN1 : (0 : ℝ) < (N : ℝ) + 1) :
    μ * (a + b) = 2 * (N : ℝ) * c / ((N : ℝ) + 1) := by
  have hμne : μ ≠ 0 := hμ.ne'
  
  have hb_N1 : b * ((N : ℝ) + 1) = 2 * μ * c := by nlinarith [hpin, hmu]
  
  have hmu_ab_sq : μ * (μ * (a + b)) = (N : ℝ) * b := by nlinarith [harea]
  
  have hmu_ab_N1 : μ * (a + b) * ((N : ℝ) + 1) = 2 * (N : ℝ) * c := by
    have h1 : (N : ℝ) * b * ((N : ℝ) + 1) = (N : ℝ) * (2 * μ * c) := by nlinarith [hb_N1]
    nlinarith [hmu_ab_sq, h1]
  rw [eq_div_iff hN1.ne']
  linarith [hmu_ab_N1]

theorem f1_V1V2_b_zero {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hα  : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm  : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    (hμ  : 0 < μ)
    (hN  : N.Prime) :
    ∃ σ : Equiv.Perm (Fin 3),
      dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) = μ * (a + b) ∧
      ∀ P Q R : ℕ,
        (P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c =
          dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) →
        Q = 0 := by
  
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  
  obtain ⟨hpin, hmu⟩ := f1_pin_mu_of_prime D hα hm hF1 hμ hN
  
  have harea : (N : ℝ) * b = μ ^ 2 * (a + b) := F1_area_identity D hm hF1 ha0 hb0 hμ
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  
  have hirr : ¬ ∃ (r : ℚ), b = (r : ℝ) * c := f1_b_over_c_irrational D hα hm hF1 hμ hN
  have hbc_notrat : NotRat (b / c) := by
    intro ⟨q, hq⟩; apply hirr
    exact ⟨q, by rw [div_eq_iff hc0.ne'] at hq; linarith⟩
  
  have hmu_ab : μ * (a + b) = 2 * (N : ℝ) * c / ((N : ℝ) + 1) :=
    f1_mu_ab_val ha0 hb0 hc0 hμ hpin hmu harea hN1pos
  
  obtain ⟨-, hgrid⟩ := hF1
  obtain ⟨σ, -, -, -, -, -, hoppLen2⟩ := hgrid
  
  have hside_len_mu : dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) =
      μ * (a + b) := by
    have : D.target.oppLen (σ 2) = μ * (a + b) := hoppLen2
    simp [Tri.oppLen] at this
    rw [this]
  have hside_len : dist (D.target.pts (σ 2 + 1)) (D.target.pts (σ 2 + 2)) =
      2 * (N : ℝ) * c / ((N : ℝ) + 1) := by rw [hside_len_mu, hmu_ab]
  
  exact ⟨σ, hside_len_mu, fun P Q R hPQR => by
    
    
    have ha_val : a = c * ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
      field_simp [hN1pos.ne']; linarith
    
    have hcne : c ≠ 0 := hc0.ne'
    have heq : ((Q : ℝ) - 0) * (b / c) +
        ((P : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) + 1) + (R : ℝ) - 2 * (N : ℝ) / ((N : ℝ) + 1)) = 0 := by
      rw [hside_len] at hPQR
      rw [ha_val] at hPQR
      field_simp [hcne, hN1pos.ne'] at hPQR ⊢
      linarith
    
    set rQ : ℚ := (Q : ℚ) - 0
    set c0K : ℚ := (P : ℚ) * (((N : ℤ) - 1 : ℤ) : ℚ) / (((N : ℤ) + 1 : ℤ) : ℚ) +
                   (R : ℚ) - 2 * (N : ℚ) / (((N : ℤ) + 1 : ℤ) : ℚ)
    have hrQ_cast : (rQ : ℝ) = (Q : ℝ) - 0 := by simp [rQ]
    have hc0K_cast : (c0K : ℝ) =
        (P : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) + 1) + (R : ℝ) - 2 * (N : ℝ) / ((N : ℝ) + 1) := by
      simp only [c0K]
      push_cast
      field_simp [hN1pos.ne']
    have heq_rat : (rQ : ℝ) * (b / c) + (c0K : ℝ) = 0 := by
      rw [hrQ_cast, hc0K_cast]; linarith [heq]
    obtain ⟨hrQ_zero, -⟩ := rat_coeff_unique hbc_notrat rQ c0K heq_rat
    have : (Q : ℚ) = 0 := by
      have : rQ = 0 := hrQ_zero
      simp [rQ] at this
      exact_mod_cast this
    exact_mod_cast this⟩

private lemma model_b_count_one {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (hb_ne_a : b ≠ a) (hb_ne_c : b ≠ c) :
    Multiset.count b ({dist (D.model.pts 0) (D.model.pts 1),
        dist (D.model.pts 2) (D.model.pts 0),
        dist (D.model.pts 1) (D.model.pts 2)} : Multiset ℝ) = 1 := by
  obtain ⟨σ, -, ha_op, -, hb_op, -, hc_op⟩ := hm
  
  have hshift := Tri.sideMultiset_shift D.model (σ 1)
  
  have hthird : dist (D.model.pts (σ 1 + 1)) (D.model.pts (σ 1 + 2)) = b := by
    have h := hb_op; simp only [Tri.oppLen] at h; exact h
  
  have hne1 : σ 1 + 1 ≠ σ 1 := (show ∀ k : Fin 3, k + 1 ≠ k from by decide) (σ 1)
  have hne2 : σ 1 + 2 ≠ σ 1 := (show ∀ k : Fin 3, k + 2 ≠ k from by decide) (σ 1)
  
  have h_ne1 : D.model.oppLen (σ 1 + 1) ≠ b := by
    have h01 : σ 1 + 1 = σ 0 ∨ σ 1 + 1 = σ 1 ∨ σ 1 + 1 = σ 2 := by
      obtain ⟨j, hj⟩ := σ.surjective (σ 1 + 1)
      fin_cases j
      · exact Or.inl hj.symm
      · exact Or.inr (Or.inl hj.symm)
      · exact Or.inr (Or.inr hj.symm)
    rcases h01 with h | h | h
    · rw [h, ha_op]; exact hb_ne_a.symm
    · exact absurd h hne1
    · rw [h, hc_op]; exact hb_ne_c.symm
  
  have h_ne2 : D.model.oppLen (σ 1 + 2) ≠ b := by
    have h02 : σ 1 + 2 = σ 0 ∨ σ 1 + 2 = σ 1 ∨ σ 1 + 2 = σ 2 := by
      obtain ⟨j, hj⟩ := σ.surjective (σ 1 + 2)
      fin_cases j
      · exact Or.inl hj.symm
      · exact Or.inr (Or.inl hj.symm)
      · exact Or.inr (Or.inr hj.symm)
    rcases h02 with h | h | h
    · rw [h, ha_op]; exact hb_ne_a.symm
    · exact absurd h hne2
    · rw [h, hc_op]; exact hb_ne_c.symm
  
  have hfirst : dist (D.model.pts (σ 1)) (D.model.pts (σ 1 + 1)) = D.model.oppLen (σ 1 + 2) := by
    simp only [Tri.oppLen]
    have h221 : σ 1 + 2 + 1 = σ 1 :=
      (show ∀ k : Fin 3, k + 2 + 1 = k from by decide) (σ 1)
    have h222 : σ 1 + 2 + 2 = σ 1 + 1 :=
      (show ∀ k : Fin 3, k + 2 + 2 = k + 1 from by decide) (σ 1)
    rw [h221, h222]
  have hsecond : dist (D.model.pts (σ 1 + 2)) (D.model.pts (σ 1)) = D.model.oppLen (σ 1 + 1) := by
    simp only [Tri.oppLen]
    have h121 : σ 1 + 1 + 1 = σ 1 + 2 :=
      (show ∀ k : Fin 3, k + 1 + 1 = k + 2 from by decide) (σ 1)
    have h122 : σ 1 + 1 + 2 = σ 1 :=
      (show ∀ k : Fin 3, k + 1 + 2 = k from by decide) (σ 1)
    rw [h121, h122]
  
  rw [← hshift, hfirst, hsecond, hthird]
  
  simp [h_ne1, h_ne2, h_ne1.symm, h_ne2.symm]

theorem f1_tile_b_unique {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hα  : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm  : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    (hμ  : 0 < μ)
    (hN  : N.Prime)
    (i   : Fin N) :
    ∃! k : Fin 3, dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = b := by
  
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨hpin, -⟩ := f1_pin_mu_of_prime D hα hm hF1 hμ hN
  have hirr : ¬ ∃ r : ℚ, b = (r : ℝ) * c := f1_b_over_c_irrational D hα hm hF1 hμ hN
  have hb_ne_c : b ≠ c := fun h => hirr ⟨1, by push_cast; linarith⟩
  have hb_ne_a : b ≠ a := fun h => hirr ⟨((N : ℤ) - 1 : ℤ) / ((N : ℤ) + 1 : ℤ), by
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [h]; push_cast; field_simp [hN1.ne']; linarith [hpin]⟩
  
  have hcount_model_saved : Multiset.count b ({dist (D.model.pts 0) (D.model.pts 1),
      dist (D.model.pts 2) (D.model.pts 0),
      dist (D.model.pts 1) (D.model.pts 2)} : Multiset ℝ) = 1 :=
    model_b_count_one D hm hb_ne_a hb_ne_c
  
  obtain ⟨σ, -, -, -, hb_opp, -, -⟩ := hm
  
  have hmulti := (D.tiles_congruent i).sideMultiset_eq
  
  have hb_in_model : b ∈ ({dist (D.model.pts 0) (D.model.pts 1),
      dist (D.model.pts 2) (D.model.pts 0),
      dist (D.model.pts 1) (D.model.pts 2)} : Multiset ℝ) := by
    have hshift := Tri.sideMultiset_shift D.model (σ 1)
    have hmem : dist (D.model.pts (σ 1 + 1)) (D.model.pts (σ 1 + 2)) ∈
        ({dist (D.model.pts (σ 1)) (D.model.pts (σ 1 + 1)),
          dist (D.model.pts (σ 1 + 2)) (D.model.pts (σ 1)),
          dist (D.model.pts (σ 1 + 1)) (D.model.pts (σ 1 + 2))} : Multiset ℝ) := by simp
    rw [hshift] at hmem
    rwa [← hb_opp, Tri.oppLen]
  
  rw [← hmulti] at hb_in_model
  
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb_in_model
  
  set d₀ := dist ((D.tile i).pts 0) ((D.tile i).pts 1)
  set d₁ := dist ((D.tile i).pts 2) ((D.tile i).pts 0)
  set d₂ := dist ((D.tile i).pts 1) ((D.tile i).pts 2)
  
  have hd₁_k2 : d₁ = dist ((D.tile i).pts 2) ((D.tile i).pts (2 + 1)) := by
    simp [d₁, show (2 : Fin 3) + 1 = (0 : Fin 3) from by decide]
  have hd₂_k1 : d₂ = dist ((D.tile i).pts 1) ((D.tile i).pts (1 + 1)) := by
    simp [d₂, show (1 : Fin 3) + 1 = (2 : Fin 3) from by decide]
  
  have hcount1 : Multiset.count b ({d₀, d₁, d₂} : Multiset ℝ) = 1 :=
    hmulti ▸ hcount_model_saved
  
  rcases hb_in_model with h | h | h
  · 
    refine ⟨0, h.symm, fun k hk => ?_⟩
    
    by_contra hne
    have hk_in : k = 1 ∨ k = 2 := by fin_cases k <;> simp_all
    exfalso
    rcases hk_in with rfl | rfl
    · 
      have hb_d₂ : d₂ = b := hd₂_k1.trans hk
      have : 2 ≤ Multiset.count b ({d₀, d₁, d₂} : Multiset ℝ) := by
        simp only [show d₀ = b from h.symm, show d₂ = b from hb_d₂,
                   Multiset.insert_eq_cons, Multiset.count_cons,
                   Multiset.count_singleton, Multiset.count_zero, if_pos rfl]
        split_ifs <;> omega
      omega
    · 
      have hb_d₁ : d₁ = b := hd₁_k2.trans hk
      have : 2 ≤ Multiset.count b ({d₀, d₁, d₂} : Multiset ℝ) := by
        simp only [show d₀ = b from h.symm, show d₁ = b from hb_d₁,
                   Multiset.insert_eq_cons, Multiset.count_cons,
                   Multiset.count_singleton, Multiset.count_zero, if_pos rfl]
        split_ifs <;> omega
      omega
  · 
    refine ⟨2, hd₁_k2.symm.trans h.symm, fun k hk => ?_⟩
    by_contra hne
    have hk_in : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
    exfalso
    rcases hk_in with rfl | rfl
    · 
      have hb_d₀ : d₀ = b := hk
      have : 2 ≤ Multiset.count b ({d₀, d₁, d₂} : Multiset ℝ) := by
        simp only [show d₀ = b from hb_d₀, show d₁ = b from h.symm,
                   Multiset.insert_eq_cons, Multiset.count_cons,
                   Multiset.count_singleton, Multiset.count_zero, if_pos rfl]
        split_ifs <;> omega
      omega
    · 
      have hb_d₂ : d₂ = b := hd₂_k1.trans hk
      have : 2 ≤ Multiset.count b ({d₀, d₁, d₂} : Multiset ℝ) := by
        simp only [show d₁ = b from h.symm, show d₂ = b from hb_d₂,
                   Multiset.insert_eq_cons, Multiset.count_cons,
                   Multiset.count_singleton, Multiset.count_zero, if_pos rfl]
        split_ifs <;> omega
      omega
  · 
    refine ⟨1, hd₂_k1.symm.trans h.symm, fun k hk => ?_⟩
    by_contra hne
    have hk_in : k = 0 ∨ k = 2 := by fin_cases k <;> simp_all
    exfalso
    rcases hk_in with rfl | rfl
    · 
      have hb_d₀ : d₀ = b := hk
      have : 2 ≤ Multiset.count b ({d₀, d₁, d₂} : Multiset ℝ) := by
        simp only [show d₀ = b from hb_d₀, show d₂ = b from h.symm,
                   Multiset.insert_eq_cons, Multiset.count_cons,
                   Multiset.count_singleton, Multiset.count_zero, if_pos rfl]
        split_ifs <;> omega
      omega
    · 
      have hb_d₁ : d₁ = b := hd₁_k2.trans hk
      have : 2 ≤ Multiset.count b ({d₀, d₁, d₂} : Multiset ℝ) := by
        simp only [show d₂ = b from h.symm, show d₁ = b from hb_d₁,
                   Multiset.insert_eq_cons, Multiset.count_cons,
                   Multiset.count_singleton, Multiset.count_zero, if_pos rfl]
        split_ifs <;> omega
      omega

end Erdos634.Draft.F1BEdgeBoundary
end PackMod_57_05

section PackMod_57_06
open scoped Classical

namespace Erdos634.Draft.F1SideWord

open Erdos634.Geometry
open Erdos634.Row14 (NotRat rat_coeff_unique)
open Erdos634.Draft.F1AlgebraPin (f1_pin_mu_of_prime)
open Erdos634.Draft.F1IrrationalRatio (f1_b_over_c_irrational)
open Erdos634.Draft.F1AreaIdentity (F1_area_identity)

private lemma tile_edges_abc {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c) :
    ∀ (j : Fin N) (k : Fin 3),
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = a ∨
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = b ∨
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = c := by
  intro j k
  obtain ⟨m, hm_eq⟩ := D.eLen_mem ⟨j, k⟩
  have hdef : D.eLen ⟨j, k⟩ = dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) := rfl
  rw [← hdef, hm_eq]
  obtain ⟨σ, -, ha_op, -, hb_op, -, hc_op⟩ := hm
  obtain ⟨i, rfl⟩ := σ.surjective m
  fin_cases i
  · exact Or.inl ha_op
  · exact Or.inr (Or.inl hb_op)
  · exact Or.inr (Or.inr hc_op)

private lemma f1_perimeter {N : ℕ} {a b c μ : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hμ : 0 < μ)
    (hpin : c * ((N : ℝ) - 1) = a * ((N : ℝ) + 1))
    (hmu  : μ * (c - a) = b)
    (harea : (N : ℝ) * b = μ ^ 2 * (a + b))
    (hN1 : (0 : ℝ) < (N : ℝ) + 1) :
    μ * a + μ * c + μ * (a + b) = (N : ℝ) * b + 2 * (N : ℝ) * c / ((N : ℝ) + 1) := by
  have hmu_a_2 : 2 * (μ * a) = ((N : ℝ) - 1) * b := by nlinarith
  have hmu_c_2 : 2 * (μ * c) = ((N : ℝ) + 1) * b := by nlinarith
  have hmu_ab : μ * (a + b) * ((N : ℝ) + 1) = 2 * (N : ℝ) * c := by
    have h1 : μ * (μ * (a + b)) = (N : ℝ) * b := by nlinarith [sq_nonneg μ, harea]
    have h2 : μ * (a + b) * ((N : ℝ) + 1) * μ = 2 * (N : ℝ) * c * μ := by nlinarith
    exact mul_right_cancel₀ hμ.ne' (by linarith)
  
  have hsum_μac : μ * a + μ * c = (N : ℝ) * b := by linarith
  
  have hμab_eq : μ * (a + b) = 2 * (N : ℝ) * c / ((N : ℝ) + 1) := by
    rw [eq_div_iff hN1.ne']
    linarith [hmu_ab]
  linarith [hsum_μac, hμab_eq]

private lemma sum_oppLen_eq_perimeter (T : Tri) :
    T.oppLen 0 + T.oppLen 1 + T.oppLen 2 =
    dist (T.pts 0) (T.pts 1) + dist (T.pts 1) (T.pts 2) + dist (T.pts 2) (T.pts 0) := by
  unfold Tri.oppLen
  have h00 : (0 : Fin 3) + 1 = 1 := by decide
  have h01 : (0 : Fin 3) + 2 = 2 := by decide
  have h10 : (1 : Fin 3) + 1 = 2 := by decide
  have h11 : (1 : Fin 3) + 2 = 0 := by decide
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  have h21 : (2 : Fin 3) + 2 = 1 := by decide
  simp only [h00, h01, h10, h11, h20, h21, dist_comm]
  ring

private lemma f1_oppLen_sum {T : Tri} {α a b c μ : ℝ}
    (hF1 : T.F1Data α a b c μ) :
    T.oppLen 0 + T.oppLen 1 + T.oppLen 2 = μ * a + μ * c + μ * (a + b) := by
  obtain ⟨-, hgrid⟩ := hF1
  obtain ⟨σ, -, hs0, -, hs1, -, hs2⟩ := hgrid
  
  have hperm : T.oppLen 0 + T.oppLen 1 + T.oppLen 2 =
      T.oppLen (σ 0) + T.oppLen (σ 1) + T.oppLen (σ 2) := by
    have h : ∑ i : Fin 3, T.oppLen (σ i) = ∑ i : Fin 3, T.oppLen i :=
      Equiv.sum_comp σ T.oppLen
    simp only [Fin.sum_univ_three] at h
    linarith
  rw [hperm, hs0, hs1, hs2]

set_option maxHeartbeats 800000 in
theorem f1_total_b_count {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hα  : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hm  : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ)
    (hμ  : 0 < μ)
    (hN  : N.Prime) :
    ∃ P0 Q0 R0 P1 Q1 R1 P2 Q2 R2 : ℕ,
      (P0 : ℝ) * a + (Q0 : ℝ) * b + (R0 : ℝ) * c
        = dist (D.target.pts 0) (D.target.pts 1) ∧
      (P1 : ℝ) * a + (Q1 : ℝ) * b + (R1 : ℝ) * c
        = dist (D.target.pts 1) (D.target.pts 2) ∧
      (P2 : ℝ) * a + (Q2 : ℝ) * b + (R2 : ℝ) * c
        = dist (D.target.pts 2) (D.target.pts (0 : Fin 3)) ∧
      Q0 + Q1 + Q2 = N := by
  obtain ⟨-, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨hpin, hmu⟩ := f1_pin_mu_of_prime D hα hm hF1 hμ hN
  have hirr : ¬ ∃ r : ℚ, b = (r : ℝ) * c :=
    f1_b_over_c_irrational D hα hm hF1 hμ hN
  have hbc_notrat : NotRat (b / c) := by
    intro ⟨q, hq⟩
    apply hirr
    exact ⟨q, by rw [div_eq_iff hc0.ne'] at hq; linarith⟩
  have harea : (N : ℝ) * b = μ ^ 2 * (a + b) :=
    F1_area_identity D hm hF1 ha0 hb0 hμ
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  
  have habc : ∀ (j : Fin N) (k : Fin 3),
      dist ((D.toDissection.tile j).pts k) ((D.toDissection.tile j).pts (k + 1)) = a ∨
      dist ((D.toDissection.tile j).pts k) ((D.toDissection.tile j).pts (k + 1)) = b ∨
      dist ((D.toDissection.tile j).pts k) ((D.toDissection.tile j).pts (k + 1)) = c :=
    tile_edges_abc D hm
  
  obtain ⟨P0, Q0, R0, hside0, -⟩ := D.toDissection.side_walk_abc 0 a b c habc
  obtain ⟨P1, Q1, R1, hside1, -⟩ := D.toDissection.side_walk_abc 1 a b c habc
  obtain ⟨P2, Q2, R2, hside2, -⟩ := D.toDissection.side_walk_abc 2 a b c habc
  
  have hside2' : (P2 : ℝ) * a + (Q2 : ℝ) * b + (R2 : ℝ) * c =
      dist (D.target.pts 2) (D.target.pts (0 : Fin 3)) := by
    simp only [show (2 : Fin 3) + 1 = (0 : Fin 3) from by decide] at hside2
    exact hside2
  refine ⟨P0, Q0, R0, P1, Q1, R1, P2, Q2, R2, hside0, hside1, hside2', ?_⟩
  
  have hs0 : (P0 : ℝ) * a + (Q0 : ℝ) * b + (R0 : ℝ) * c =
      dist (D.target.pts 0) (D.target.pts 1) := hside0
  have hs1 : (P1 : ℝ) * a + (Q1 : ℝ) * b + (R1 : ℝ) * c =
      dist (D.target.pts 1) (D.target.pts 2) := hside1
  
  have hsum : ((P0 + P1 + P2 : ℕ) : ℝ) * a + ((Q0 + Q1 + Q2 : ℕ) : ℝ) * b +
      ((R0 + R1 + R2 : ℕ) : ℝ) * c =
      dist (D.target.pts 0) (D.target.pts 1) +
      dist (D.target.pts 1) (D.target.pts 2) +
      dist (D.target.pts 2) (D.target.pts 0) := by
    push_cast
    linear_combination hs0 + hs1 + hside2'
  
  have hperim_val : dist (D.target.pts 0) (D.target.pts 1) +
      dist (D.target.pts 1) (D.target.pts 2) +
      dist (D.target.pts 2) (D.target.pts 0) =
      (N : ℝ) * b + 2 * (N : ℝ) * c / ((N : ℝ) + 1) := by
    rw [← sum_oppLen_eq_perimeter]
    exact (f1_oppLen_sum hF1).trans (f1_perimeter ha0 hb0 hc0 hμ hpin hmu harea hN1pos)
  
  have hcombined : ((P0 + P1 + P2 : ℕ) : ℝ) * a + ((Q0 + Q1 + Q2 : ℕ) : ℝ) * b +
      ((R0 + R1 + R2 : ℕ) : ℝ) * c = (N : ℝ) * b + 2 * (N : ℝ) * c / ((N : ℝ) + 1) :=
    hsum.trans hperim_val
  
  have ha_val : a = c * ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
    field_simp [hN1pos.ne']; linarith
  rw [ha_val] at hcombined
  have hcne : c ≠ 0 := hc0.ne'
  have hcombined2 : ((Q0 + Q1 + Q2 : ℕ) : ℝ) * b +
      (((P0 + P1 + P2 : ℕ) : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) + 1) +
       ((R0 + R1 + R2 : ℕ) : ℝ)) * c = (N : ℝ) * b + 2 * (N : ℝ) / ((N : ℝ) + 1) * c := by
    field_simp [hN1pos.ne'] at hcombined ⊢; linarith
  
  have heq_bc : (((Q0 + Q1 + Q2 : ℕ) : ℝ) - N) * (b / c) +
      (((P0 + P1 + P2 : ℕ) : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) + 1) +
       ((R0 + R1 + R2 : ℕ) : ℝ) - 2 * (N : ℝ) / ((N : ℝ) + 1)) = 0 := by
    field_simp [hcne, hN1pos.ne'] at hcombined2 ⊢; linarith
  
  set rQ : ℚ := ((Q0 + Q1 + Q2 : ℕ) : ℚ) - (N : ℚ)
  set c0K : ℚ := ((P0 + P1 + P2 : ℕ) : ℚ) * (((N : ℤ) - 1 : ℤ) : ℚ) / (((N : ℤ) + 1 : ℤ) : ℚ) +
                 ((R0 + R1 + R2 : ℕ) : ℚ) - 2 * (N : ℚ) / (((N : ℤ) + 1 : ℤ) : ℚ)
  have hrQ_cast : (rQ : ℝ) = ((Q0 + Q1 + Q2 : ℕ) : ℝ) - N := by
    simp only [rQ]; push_cast; ring
  have hc0K_cast : (c0K : ℝ) =
      ((P0 + P1 + P2 : ℕ) : ℝ) * ((N : ℝ) - 1) / ((N : ℝ) + 1) +
      ((R0 + R1 + R2 : ℕ) : ℝ) - 2 * (N : ℝ) / ((N : ℝ) + 1) := by
    simp only [c0K]; push_cast; field_simp [hN1pos.ne']
  have heq_rat : (rQ : ℝ) * (b / c) + (c0K : ℝ) = 0 := by
    rw [hrQ_cast, hc0K_cast]; exact heq_bc
  
  obtain ⟨hrQ_zero, -⟩ := rat_coeff_unique hbc_notrat rQ c0K heq_rat
  have hQN_Q : ((Q0 + Q1 + Q2 : ℕ) : ℚ) = (N : ℚ) := by
    have : rQ = 0 := hrQ_zero
    simp [rQ] at this; linarith
  exact_mod_cast hQN_Q

end Erdos634.Draft.F1SideWord
end PackMod_57_06

section PackMod_57_07
open scoped Classical
open Erdos634.Draft.TheoremPConditional

namespace Erdos634.Geometry

open Erdos634.TilePlacement (corner_multiplicities)
open Erdos634.Geometry.Dissection (congruentDissection_localAngle_mem)

private instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩

theorem f1_v2_corner_filling {α : ℝ} (hirr : IrrPi α) (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * (Real.pi / 3 - α) +
            (r : ℝ) * (2 * Real.pi / 3) + (s : ℝ) * Real.pi = Real.pi / 3) :
    p = 1 ∧ q = 1 ∧ r = 0 ∧ s = 0 := by
  
  obtain ⟨hA, hB⟩ := angle_indep hirr
    (3 * ((p : ℤ) - q)) ((q : ℤ) + 2 * r + 3 * s - 1)
    (by push_cast; linarith [hsum, show (3 : ℝ) * (Real.pi / 3) = Real.pi from by ring])
  omega

theorem f1_v2_no_gamma_tile {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hirr : IrrPi α) (hm : D.model.TwoPiThreeData α a b c)
    (hF1 : D.target.F1Data α a b c μ) :
    ∃ k₂ : Fin 3,
      cornerAngle (D.target.pts (k₂ + 1)) (D.target.pts k₂) (D.target.pts (k₂ + 2)) =
        Real.pi / 3 ∧
      ({i : Fin N | (D.tile i).localAngle (D.target.pts k₂) =
          2 * Real.pi / 3} : Finset (Fin N)).card = 0 := by
  
  obtain ⟨-, hgrid⟩ := hF1
  obtain ⟨σ, -, -, hπ3_eq, -, -, -⟩ := hgrid
  use σ 1
  
  have hcorner : cornerAngle (D.target.pts (σ 1 + 1)) (D.target.pts (σ 1))
      (D.target.pts (σ 1 + 2)) = Real.pi / 3 := by
    show D.target.angleAt (σ 1) = Real.pi / 3
    rw [hπ3_eq]; push_cast; ring
  refine ⟨hcorner, ?_⟩
  
  have hvals : ∀ i, (D.tile i).localAngle (D.target.pts (σ 1)) ∈
      ({α, Real.pi / 3 - α, 2 * Real.pi / 3, Real.pi, 0} : Finset ℝ) :=
    fun i => f1_localAngle_mem D hm (σ 1) i
  
  have hmeq := corner_multiplicities D.toDissection
    α (Real.pi / 3 - α) (2 * Real.pi / 3)
    (irrPi_ne_beta hirr) (irrPi_ne_twoThirdsPi hirr) (irrPi_ne_pi hirr) (irrPi_ne_zero hirr)
    (irrPi_beta_ne_gamma hirr) (irrPi_beta_ne_pi hirr) (irrPi_beta_ne_zero hirr)
    twoThirdsPi_ne_pi twoThirdsPi_ne_zero Real.pi_ne_zero (σ 1) hvals
  rw [hcorner] at hmeq
  
  obtain ⟨-, -, h_r, -⟩ := f1_v2_corner_filling hirr
    ({i | (D.tile i).localAngle (D.target.pts (σ 1)) = α} : Finset (Fin N)).card
    ({i | (D.tile i).localAngle (D.target.pts (σ 1)) = Real.pi / 3 - α} : Finset (Fin N)).card
    ({i | (D.tile i).localAngle (D.target.pts (σ 1)) = 2 * Real.pi / 3} : Finset (Fin N)).card
    ({i | (D.tile i).localAngle (D.target.pts (σ 1)) = Real.pi} : Finset (Fin N)).card
    (by push_cast at hmeq ⊢; linarith)
  exact h_r

end Erdos634.Geometry
end PackMod_57_07

