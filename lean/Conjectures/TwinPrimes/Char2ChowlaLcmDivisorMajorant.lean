import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Conjectures.TwinPrimes.Char2ChowlaLcmDivisorMajorantAux

open scoped BigOperators
open Polynomial

section PolyBase

variable {F : Type} [Field F]

private noncomputable def polyOf (m : ℕ) (c : Fin m → F) : Polynomial F :=
  Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial F) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j :=
  map_sum (Polynomial.lcoeff F j) f s

private lemma polyOf_coeff_lt (m : ℕ) (c : Fin m → F) {j : ℕ} (hj : j < m) :
    (polyOf m c).coeff j = c ⟨j, hj⟩ := by
  classical
  simp only [polyOf, coeff_add, coeff_X_pow, coeff_finset_sum, coeff_C_mul_X_pow]
  have hne : j ≠ m := ne_of_lt hj
  simp only [hne, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro i _ hi
    have hneq : j ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
    simp [hneq]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma polyOf_coeff_self (m : ℕ) (c : Fin m → F) :
    (polyOf m c).coeff m = 1 := by
  classical
  simp only [polyOf, coeff_add, coeff_X_pow, coeff_finset_sum, coeff_C_mul_X_pow, ite_true]
  have hzero : ∑ i : Fin m, (if m = (i : ℕ) then c i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : m ≠ (i : ℕ) := ne_of_gt i.isLt
    simp [hne]
  rw [hzero, add_zero]

private lemma polyOf_coeff_gt (m : ℕ) (c : Fin m → F) {j : ℕ} (hj : m < j) :
    (polyOf m c).coeff j = 0 := by
  classical
  simp only [polyOf, coeff_add, coeff_X_pow, coeff_finset_sum, coeff_C_mul_X_pow]
  have hne : j ≠ m := ne_of_gt hj
  simp only [hne, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne' : j ≠ (i : ℕ) := by omega
  simp [hne']

private lemma polyOf_natDegree (m : ℕ) (c : Fin m → F) :
    (polyOf m c).natDegree = m := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    exact polyOf_coeff_gt m c hj
  · rw [polyOf_coeff_self]
    exact one_ne_zero

private lemma polyOf_monic (m : ℕ) (c : Fin m → F) :
    (polyOf m c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree, polyOf_coeff_self]

private lemma polyOf_ne_zero (m : ℕ) (c : Fin m → F) :
    polyOf m c ≠ 0 :=
  (polyOf_monic m c).ne_zero

private lemma polyOf_injective (m : ℕ) :
    Function.Injective (polyOf (F := F) m) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p => p.coeff (i : ℕ)) h
  rwa [polyOf_coeff_lt m c₁ i.isLt, polyOf_coeff_lt m c₂ i.isLt] at hc

private lemma eq_polyOf_of_monic_deg {P : Polynomial F} {d : ℕ}
    (hP : P.Monic) (hdeg : P.natDegree = d) :
    polyOf d (fun i : Fin d => P.coeff (i : ℕ)) = P := by
  subst hdeg
  ext j
  rcases lt_trichotomy j P.natDegree with hlt | rfl | hgt
  · exact polyOf_coeff_lt P.natDegree _ hlt
  · rw [polyOf_coeff_self, ← Polynomial.leadingCoeff, hP.leadingCoeff]
  · rw [polyOf_coeff_gt P.natDegree _ hgt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma mul_div_eq_of_dvd {D S : Polynomial F} (hD : D ≠ 0) (hdvd : D ∣ S) :
    D * (S / D) = S := by
  classical
  exact EuclideanDomain.mul_div_cancel' hD hdvd

private lemma monic_div_of_dvd {D S : Polynomial F} (hD : D.Monic) (hS : S.Monic) (hdvd : D ∣ S) :
    (S / D).Monic := by
  have hmul : D * (S / D) = S := mul_div_eq_of_dvd hD.ne_zero hdvd
  have hlc : (D * (S / D)).leadingCoeff = 1 := by rw [hmul, hS.leadingCoeff]
  rw [Polynomial.leadingCoeff_mul, hD.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma monic_mul_eq_one_iff {A B : Polynomial F} (hA : A.Monic) (hB : B.Monic) :
    A * B = 1 ↔ A = 1 ∧ B = 1 := by
  constructor
  · intro h
    have hdeg : (A * B).natDegree = 0 := by rw [h, Polynomial.natDegree_one]
    rw [hA.natDegree_mul hB] at hdeg
    have hA0 : A.natDegree = 0 := by omega
    have hB0 : B.natDegree = 0 := by omega
    exact ⟨Polynomial.eq_one_of_monic_natDegree_zero hA hA0,
      Polynomial.eq_one_of_monic_natDegree_zero hB hB0⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma split_monic_dvd_mul {A B D : Polynomial F} [DecidableEq F]
    (hA : A.Monic) (hD : D.Monic) (hdvd : D ∣ A * B) :
    let D₁ := normalize (EuclideanDomain.gcd D A)
    let D₂ := D / D₁
    D₁.Monic ∧ D₂.Monic ∧ D₁ ∣ A ∧ D₂ ∣ B ∧ D₁ * D₂ = D ∧
      (A * B) / D = (A / D₁) * (B / D₂) := by
  let g := EuclideanDomain.gcd D A
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hgdvd : g ∣ A := EuclideanDomain.gcd_dvd_right D A
    rw [hg0, zero_dvd_iff] at hgdvd
    exact hA.ne_zero hgdvd
  let D₁ := normalize g
  let D₂ := D / D₁
  have hD₁_monic : D₁.Monic := Polynomial.monic_normalize hg_ne
  have hD₁_dvd_D : D₁ ∣ D := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left D A)
  have hD₁_dvd_A : D₁ ∣ A := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right D A)
  have hD₁D₂ : D₁ * D₂ = D := mul_div_eq_of_dvd hD₁_monic.ne_zero hD₁_dvd_D
  have hD₂_monic : D₂.Monic := monic_div_of_dvd hD₁_monic hD hD₁_dvd_D
  have hA' : D₁ * (A / D₁) = A := mul_div_eq_of_dvd hD₁_monic.ne_zero hD₁_dvd_A
  have hcop : IsCoprime D₂ (A / D₁) := by
    have hbez : g = D * EuclideanDomain.gcdA D A + A * EuclideanDomain.gcdB D A :=
      EuclideanDomain.gcd_eq_gcd_ab D A
    have hnorm : D₁ = g * (normUnit g : Polynomial F) := rfl
    refine ⟨EuclideanDomain.gcdA D A * (normUnit g : Polynomial F),
      EuclideanDomain.gcdB D A * (normUnit g : Polynomial F), ?_⟩
    apply mul_left_cancel₀ hD₁_monic.ne_zero
    calc D₁ * (EuclideanDomain.gcdA D A * ↑(normUnit g) * D₂ +
          EuclideanDomain.gcdB D A * ↑(normUnit g) * (A / D₁))
        = ((D₁ * D₂) * EuclideanDomain.gcdA D A +
            (D₁ * (A / D₁)) * EuclideanDomain.gcdB D A) * ↑(normUnit g) := by ring
      _ = (D * EuclideanDomain.gcdA D A + A * EuclideanDomain.gcdB D A) * ↑(normUnit g) := by
          rw [hD₁D₂, hA']
      _ = g * ↑(normUnit g) := by rw [← hbez]
      _ = D₁ := hnorm.symm
      _ = D₁ * 1 := (mul_one D₁).symm
  have hD₂_dvd_A'B : D₂ ∣ (A / D₁) * B := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ hD₁_monic.ne_zero
    calc D₁ * ((A / D₁) * B) = (D₁ * (A / D₁)) * B := by ring
      _ = A * B := by rw [hA']
      _ = D * k := hk
      _ = (D₁ * D₂) * k := by rw [hD₁D₂]
      _ = D₁ * (D₂ * k) := by ring
  have hD₂_dvd_B : D₂ ∣ B := hcop.dvd_of_dvd_mul_left hD₂_dvd_A'B
  have hB' : D₂ * (B / D₂) = B := mul_div_eq_of_dvd hD₂_monic.ne_zero hD₂_dvd_B
  have hquot : (A * B) / D = (A / D₁) * (B / D₂) := by
    apply mul_left_cancel₀ hD.ne_zero
    rw [mul_div_eq_of_dvd hD.ne_zero hdvd]
    calc A * B = (D₁ * (A / D₁)) * (D₂ * (B / D₂)) := by rw [hA', hB']
      _ = (D₁ * D₂) * ((A / D₁) * (B / D₂)) := by ring
      _ = D * ((A / D₁) * (B / D₂)) := by rw [hD₁D₂]
  exact ⟨hD₁_monic, hD₂_monic, hD₁_dvd_A, hD₂_dvd_B, hD₁D₂, hquot⟩

end PolyBase

section PolyDiv

variable {F : Type} [Field F] [Fintype F]

private noncomputable def tauOf (S : Polynomial F) : ℕ :=
  ∑ m ∈ Finset.range (S.natDegree + 1),
    (@Finset.filter (Fin m → F) (fun c : Fin m → F => polyOf m c ∣ S)
      (Classical.decPred _) Finset.univ).card

private noncomputable def monicDivs (S : Polynomial F) : Finset (Polynomial F) := by
  classical
  exact (Finset.range (S.natDegree + 1)).biUnion fun m =>
    (@Finset.filter (Fin m → F) (fun c : Fin m → F => polyOf m c ∣ S)
      (Classical.decPred _) Finset.univ).image (polyOf m)

private lemma mem_monicDivs {S D : Polynomial F} (hS : S ≠ 0) :
    D ∈ monicDivs S ↔ D.Monic ∧ D ∣ S := by
  classical
  simp only [monicDivs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, _, c, hdvd, rfl⟩
    exact ⟨polyOf_monic m c, hdvd⟩
  · rintro ⟨hD, hdvd⟩
    refine ⟨D.natDegree, ?_, (fun i => D.coeff (i : ℕ)), ?_, eq_polyOf_of_monic_deg hD rfl⟩
    · have hle : D.natDegree ≤ S.natDegree := Polynomial.natDegree_le_of_dvd hdvd hS
      omega
    · rwa [eq_polyOf_of_monic_deg hD rfl]

private lemma card_monicDivs (S : Polynomial F) :
    (monicDivs S).card = tauOf S := by
  classical
  unfold monicDivs tauOf
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    exact Finset.card_image_of_injective _ (polyOf_injective m)
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨c₁, _, rfl⟩
    rcases hp₂ with ⟨c₂, _, heq⟩
    have hd := congrArg Polynomial.natDegree heq
    rw [polyOf_natDegree, polyOf_natDegree] at hd
    exact hne hd.symm

open Classical in
private noncomputable def tauM : ℕ → Polynomial F → ℕ
  | 0, S => if S = 1 then 1 else 0
  | r + 1, S => ∑ D ∈ monicDivs S, tauM r (S / D)

private lemma tauM_one {S : Polynomial F} (hS : S.Monic) :
    tauM 1 S = 1 := by
  classical
  simp only [tauM]
  rw [Finset.sum_eq_single S]
  · have hdiv : S / S = 1 := by
      apply mul_left_cancel₀ hS.ne_zero
      rw [mul_div_eq_of_dvd hS.ne_zero dvd_rfl, mul_one]
    simp [hdiv]
  · intro D hD hne
    have hD' := (mem_monicDivs hS.ne_zero).mp hD
    have hne1 : S / D ≠ 1 := by
      intro h1
      have hmul := mul_div_eq_of_dvd hD'.1.ne_zero hD'.2
      rw [h1, mul_one] at hmul
      exact hne hmul
    simp [hne1]
  · intro hnot
    exact absurd ((mem_monicDivs hS.ne_zero).mpr ⟨hS, dvd_rfl⟩) hnot

private lemma tauM_mul_le (r : ℕ) :
    ∀ {A B : Polynomial F}, A.Monic → B.Monic →
      tauM r (A * B) ≤ tauM r A * tauM r B := by
  classical
  induction r with
  | zero =>
    intro A B hA hB
    simp only [tauM]
    by_cases h1 : A * B = 1
    · rcases (monic_mul_eq_one_iff hA hB).mp h1 with ⟨rfl, rfl⟩
      simp
    · simp [h1]
  | succ r ih =>
    intro A B hA hB
    have hAB : (A * B).Monic := hA.mul hB
    simp only [tauM]
    let splitFn : Polynomial F → Polynomial F × Polynomial F := fun D =>
      let D₁ := normalize (EuclideanDomain.gcd D A)
      (D₁, D / D₁)
    have hstep1 :
        ∑ D ∈ monicDivs (A * B), tauM r ((A * B) / D) ≤
        ∑ D ∈ monicDivs (A * B),
          tauM r (A / (splitFn D).1) * tauM r (B / (splitFn D).2) := by
      refine Finset.sum_le_sum fun D hD => ?_
      have hD' : D.Monic ∧ D ∣ A * B := (mem_monicDivs hAB.ne_zero).mp hD
      have hsp := split_monic_dvd_mul hA hD'.1 hD'.2
      dsimp only [splitFn]
      rw [hsp.2.2.2.2.2]
      exact ih (monic_div_of_dvd hsp.1 hA hsp.2.2.1) (monic_div_of_dvd hsp.2.1 hB hsp.2.2.2.1)
    have hstep2 :
        ∑ D ∈ monicDivs (A * B),
          tauM r (A / (splitFn D).1) * tauM r (B / (splitFn D).2) ≤
        ∑ p ∈ monicDivs A ×ˢ monicDivs B,
          tauM r (A / p.1) * tauM r (B / p.2) := by
      rw [← Finset.sum_image (f := fun p : Polynomial F × Polynomial F =>
          tauM r (A / p.1) * tauM r (B / p.2)) (g := splitFn)]
      · refine Finset.sum_le_sum_of_subset ?_
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨D, hD, rfl⟩
        have hD' : D.Monic ∧ D ∣ A * B := (mem_monicDivs hAB.ne_zero).mp hD
        have hsp := split_monic_dvd_mul hA hD'.1 hD'.2
        simp only [splitFn, Finset.mem_product]
        exact ⟨(mem_monicDivs hA.ne_zero).mpr ⟨hsp.1, hsp.2.2.1⟩,
          (mem_monicDivs hB.ne_zero).mpr ⟨hsp.2.1, hsp.2.2.2.1⟩⟩
      · intro D hD D' hD' heq
        have h1 : D.Monic ∧ D ∣ A * B := (mem_monicDivs hAB.ne_zero).mp hD
        have h2 : D'.Monic ∧ D' ∣ A * B := (mem_monicDivs hAB.ne_zero).mp hD'
        have hsp1 := split_monic_dvd_mul hA h1.1 h1.2
        have hsp2 := split_monic_dvd_mul hA h2.1 h2.2
        calc D = (splitFn D).1 * (splitFn D).2 := hsp1.2.2.2.2.1.symm
          _ = (splitFn D').1 * (splitFn D').2 := by rw [heq]
          _ = D' := hsp2.2.2.2.2.1
    have hstep3 :
        ∑ p ∈ monicDivs A ×ˢ monicDivs B, tauM r (A / p.1) * tauM r (B / p.2) =
        (∑ D₁ ∈ monicDivs A, tauM r (A / D₁)) * (∑ D₂ ∈ monicDivs B, tauM r (B / D₂)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Finset.mul_sum]
    exact hstep1.trans (hstep2.trans hstep3.le)

private lemma tauM_add (r s : ℕ) :
    ∀ {S : Polynomial F}, S.Monic →
      tauM (r + s) S = ∑ D ∈ monicDivs S, tauM r D * tauM s (S / D) := by
  classical
  induction r with
  | zero =>
    intro S hS
    simp only [Nat.zero_add, tauM]
    rw [Finset.sum_eq_single (1 : Polynomial F)]
    · have hdiv : S / 1 = S := by
        apply mul_left_cancel₀ (one_ne_zero : (1 : Polynomial F) ≠ 0)
        rw [mul_div_eq_of_dvd one_ne_zero (one_dvd S), one_mul]
      simp [hdiv]
    · intro D _ hne
      simp [hne]
    · intro hnot
      exact absurd ((mem_monicDivs hS.ne_zero).mpr ⟨Polynomial.monic_one, one_dvd S⟩) hnot
  | succ r ih =>
    intro S hS
    have hadd : r + 1 + s = (r + s) + 1 := by omega
    rw [hadd]
    simp only [tauM]
    have hlhs :
        ∑ A ∈ monicDivs S, tauM (r + s) (S / A) =
        ∑ A ∈ monicDivs S, ∑ B ∈ monicDivs (S / A), tauM r B * tauM s ((S / A) / B) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA' := (mem_monicDivs hS.ne_zero).mp hA
      exact ih (monic_div_of_dvd hA'.1 hS hA'.2)
    have hrhs :
        ∑ D ∈ monicDivs S, (∑ A ∈ monicDivs D, tauM r (D / A)) * tauM s (S / D) =
        ∑ D ∈ monicDivs S, ∑ A ∈ monicDivs D, tauM r (D / A) * tauM s (S / D) := by
      refine Finset.sum_congr rfl fun D _ => Finset.sum_mul _ _ _
    let domL : Finset (Sigma fun _ : Polynomial F => Polynomial F) :=
      (monicDivs S).sigma fun A => monicDivs (S / A)
    let domR : Finset (Sigma fun _ : Polynomial F => Polynomial F) :=
      (monicDivs S).sigma fun D => monicDivs D
    have hlhs_sig :
        ∑ A ∈ monicDivs S, ∑ B ∈ monicDivs (S / A), tauM r B * tauM s ((S / A) / B) =
        ∑ p ∈ domL, tauM r p.2 * tauM s ((S / p.1) / p.2) := by
      simp only [domL, Finset.sum_sigma]
    have hrhs_sig :
        ∑ D ∈ monicDivs S, ∑ A ∈ monicDivs D, tauM r (D / A) * tauM s (S / D) =
        ∑ q ∈ domR, tauM r (q.1 / q.2) * tauM s (S / q.1) := by
      simp only [domR, Finset.sum_sigma]
    rw [hlhs, hrhs, hlhs_sig, hrhs_sig]
    refine Finset.sum_bij
      (fun p _ => (⟨p.1 * p.2, p.1⟩ : Sigma fun _ : Polynomial F => Polynomial F))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [domL, domR, Finset.mem_sigma] at hp ⊢
      have hA := (mem_monicDivs hS.ne_zero).mp hp.1
      have hSA_monic := monic_div_of_dvd hA.1 hS hA.2
      have hB := (mem_monicDivs hSA_monic.ne_zero).mp hp.2
      have hAB_monic : (p.1 * p.2).Monic := hA.1.mul hB.1
      have hAB_dvd : p.1 * p.2 ∣ S := by
        rcases hB.2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc S = p.1 * (S / p.1) := (mul_div_eq_of_dvd hA.1.ne_zero hA.2).symm
          _ = p.1 * (p.2 * k) := by rw [hk]
          _ = (p.1 * p.2) * k := by ring
      exact ⟨(mem_monicDivs hS.ne_zero).mpr ⟨hAB_monic, hAB_dvd⟩,
        (mem_monicDivs hAB_monic.ne_zero).mpr ⟨hA.1, dvd_mul_right p.1 p.2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [domL, Finset.mem_sigma] at hp₁ hp₂
      have hA1 := (mem_monicDivs hS.ne_zero).mp hp₁.1
      have h1 : p₁.1 = p₂.1 := congrArg Sigma.snd heq
      have hprod : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congrArg Sigma.fst heq
      rw [← h1] at hprod
      have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ hA1.1.ne_zero hprod
      cases p₁; cases p₂
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro q hq
      simp only [domR, Finset.mem_sigma] at hq
      have hD := (mem_monicDivs hS.ne_zero).mp hq.1
      have hA := (mem_monicDivs hD.1.ne_zero).mp hq.2
      have hA_dvd_S : q.2 ∣ S := hA.2.trans hD.2
      have hSA_monic := monic_div_of_dvd hA.1 hS hA_dvd_S
      have hDA_monic := monic_div_of_dvd hA.1 hD.1 hA.2
      have hDA_dvd_SA : q.1 / q.2 ∣ S / q.2 := by
        rcases hD.2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        apply mul_left_cancel₀ hA.1.ne_zero
        calc q.2 * (S / q.2) = S := mul_div_eq_of_dvd hA.1.ne_zero hA_dvd_S
          _ = q.1 * k := hk
          _ = (q.2 * (q.1 / q.2)) * k := by rw [mul_div_eq_of_dvd hA.1.ne_zero hA.2]
          _ = q.2 * ((q.1 / q.2) * k) := by ring
      refine ⟨⟨q.2, q.1 / q.2⟩, ?_, ?_⟩
      · simp only [domL, Finset.mem_sigma]
        exact ⟨(mem_monicDivs hS.ne_zero).mpr ⟨hA.1, hA_dvd_S⟩,
          (mem_monicDivs hSA_monic.ne_zero).mpr ⟨hDA_monic, hDA_dvd_SA⟩⟩
      · cases q with
        | mk D A =>
          dsimp only
          have hmul : A * (D / A) = D := mul_div_eq_of_dvd hA.1.ne_zero hA.2
          rw [hmul]
    · intro p hp
      simp only [domL, Finset.mem_sigma] at hp
      have hA := (mem_monicDivs hS.ne_zero).mp hp.1
      have hSA_monic := monic_div_of_dvd hA.1 hS hA.2
      have hB := (mem_monicDivs hSA_monic.ne_zero).mp hp.2
      have hAB_monic : (p.1 * p.2).Monic := hA.1.mul hB.1
      have hAB_dvd : p.1 * p.2 ∣ S := by
        rcases hB.2 with ⟨k, hk⟩
        exact ⟨k, by
          calc S = p.1 * (S / p.1) := (mul_div_eq_of_dvd hA.1.ne_zero hA.2).symm
            _ = p.1 * (p.2 * k) := by rw [hk]
            _ = (p.1 * p.2) * k := by ring⟩
      have h1 : (p.1 * p.2) / p.1 = p.2 := by
        apply mul_left_cancel₀ hA.1.ne_zero
        exact mul_div_eq_of_dvd hA.1.ne_zero (dvd_mul_right p.1 p.2)
      have h2 : (S / p.1) / p.2 = S / (p.1 * p.2) := by
        apply mul_left_cancel₀ hAB_monic.ne_zero
        rw [mul_div_eq_of_dvd hAB_monic.ne_zero hAB_dvd]
        calc p.1 * p.2 * ((S / p.1) / p.2)
            = p.1 * (p.2 * ((S / p.1) / p.2)) := by ring
          _ = p.1 * (S / p.1) := by rw [mul_div_eq_of_dvd hB.1.ne_zero hB.2]
          _ = S := mul_div_eq_of_dvd hA.1.ne_zero hA.2
      rw [h1, h2]

private lemma tau_pow_le (k : ℕ) {S : Polynomial F} (hS : S.Monic) :
    (monicDivs S).card ^ k ≤ tauM (2 ^ k) S := by
  induction k with
  | zero =>
    simp [tauM_one hS]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    calc (monicDivs S).card ^ (k + 1)
        = (monicDivs S).card * (monicDivs S).card ^ k := by rw [pow_succ, mul_comm]
      _ ≤ (monicDivs S).card * tauM (2 ^ k) S := Nat.mul_le_mul_left _ ih
      _ = ∑ D ∈ monicDivs S, tauM (2 ^ k) S := by simp
      _ = ∑ D ∈ monicDivs S, tauM (2 ^ k) (D * (S / D)) := by
        refine Finset.sum_congr rfl fun D hD => ?_
        have hD' := (mem_monicDivs hS.ne_zero).mp hD
        rw [mul_div_eq_of_dvd hD'.1.ne_zero hD'.2]
      _ ≤ ∑ D ∈ monicDivs S, tauM (2 ^ k) D * tauM (2 ^ k) (S / D) := by
        refine Finset.sum_le_sum fun D hD => ?_
        have hD' := (mem_monicDivs hS.ne_zero).mp hD
        exact tauM_mul_le (2 ^ k) hD'.1 (monic_div_of_dvd hD'.1 hS hD'.2)
      _ = tauM (2 ^ k + 2 ^ k) S := (tauM_add (2 ^ k) (2 ^ k) hS).symm
      _ = tauM (2 ^ (k + 1)) S := by rw [← hpow]

private lemma sum_tauM_succ_le (m : ℕ) :
    ∀ d : ℕ,
      ∑ c : Fin d → F, tauM (m + 1) (polyOf d c) ≤
        (d + 1) ^ m * (Fintype.card F) ^ d := by
  classical
  induction m with
  | zero =>
    intro d
    exact le_of_eq <|
      calc ∑ c : Fin d → F, tauM 1 (polyOf d c)
          = ∑ _c : Fin d → F, 1 := Finset.sum_congr rfl fun c _ => tauM_one (polyOf_monic d c)
        _ = Fintype.card (Fin d → F) := by simp
        _ = (d + 1) ^ 0 * (Fintype.card F) ^ d := by simp
  | succ m ih =>
    intro d
    have hbij :
        ∑ c : Fin d → F, ∑ D ∈ monicDivs (polyOf d c), tauM (m + 1) (polyOf d c / D) =
        ∑ a ∈ Finset.range (d + 1),
          ∑ c₁ : Fin a → F, ∑ c₂ : Fin (d - a) → F, tauM (m + 1) (polyOf (d - a) c₂) := by
      let lhsDom : Finset (Sigma fun _ : Fin d → F => Polynomial F) :=
        Finset.univ.sigma fun c => monicDivs (polyOf d c)
      let rhsDom : Finset (Sigma fun a : ℕ => (Fin a → F) × (Fin (d - a) → F)) :=
        (Finset.range (d + 1)).sigma fun a => Finset.univ ×ˢ Finset.univ
      have hlhs :
          ∑ c : Fin d → F, ∑ D ∈ monicDivs (polyOf d c), tauM (m + 1) (polyOf d c / D) =
          ∑ x ∈ lhsDom, tauM (m + 1) (polyOf d x.1 / x.2) := by
        simp only [lhsDom, Finset.sum_sigma]
      have hrhs :
          ∑ a ∈ Finset.range (d + 1),
            ∑ c₁ : Fin a → F, ∑ c₂ : Fin (d - a) → F, tauM (m + 1) (polyOf (d - a) c₂) =
          ∑ y ∈ rhsDom, tauM (m + 1) (polyOf (d - y.1) y.2.2) := by
        simp only [rhsDom, Finset.sum_sigma, Finset.sum_product]
      rw [hlhs, hrhs]
      symm
      refine Finset.sum_bij
        (fun y _ =>
          let P := polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2
          ⟨fun i : Fin d => P.coeff (i : ℕ), polyOf y.1 y.2.1⟩)
        ?_ ?_ ?_ ?_
      · intro y hy
        simp only [rhsDom, Finset.mem_sigma, Finset.mem_range] at hy
        have hP_monic : (polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2).Monic :=
          (polyOf_monic _ _).mul (polyOf_monic _ _)
        have hP_deg : (polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2).natDegree = d := by
          rw [(polyOf_monic _ _).natDegree_mul (polyOf_monic _ _),
            polyOf_natDegree, polyOf_natDegree]
          omega
        have hP_eq :
            polyOf d (fun i : Fin d => (polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2).coeff (i : ℕ)) =
            polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2 :=
          eq_polyOf_of_monic_deg hP_monic hP_deg
        simp only [lhsDom, Finset.mem_sigma, Finset.mem_univ, true_and]
        refine (mem_monicDivs (polyOf_ne_zero d _)).mpr ⟨polyOf_monic _ _, ?_⟩
        rw [hP_eq]
        exact dvd_mul_right _ _
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [rhsDom, Finset.mem_sigma, Finset.mem_range] at hy₁ hy₂
        have hD : polyOf y₁.1 y₁.2.1 = polyOf y₂.1 y₂.2.1 := congrArg Sigma.snd heq
        have ha : y₁.1 = y₂.1 := by
          have := congrArg Polynomial.natDegree hD
          rwa [polyOf_natDegree, polyOf_natDegree] at this
        have hP1_monic : (polyOf y₁.1 y₁.2.1 * polyOf (d - y₁.1) y₁.2.2).Monic :=
          (polyOf_monic _ _).mul (polyOf_monic _ _)
        have hP2_monic : (polyOf y₂.1 y₂.2.1 * polyOf (d - y₂.1) y₂.2.2).Monic :=
          (polyOf_monic _ _).mul (polyOf_monic _ _)
        have hP1_deg : (polyOf y₁.1 y₁.2.1 * polyOf (d - y₁.1) y₁.2.2).natDegree = d := by
          rw [(polyOf_monic _ _).natDegree_mul (polyOf_monic _ _),
            polyOf_natDegree, polyOf_natDegree]
          omega
        have hP2_deg : (polyOf y₂.1 y₂.2.1 * polyOf (d - y₂.1) y₂.2.2).natDegree = d := by
          rw [(polyOf_monic _ _).natDegree_mul (polyOf_monic _ _),
            polyOf_natDegree, polyOf_natDegree]
          omega
        have hP1_eq :
            polyOf d (fun i : Fin d => (polyOf y₁.1 y₁.2.1 * polyOf (d - y₁.1) y₁.2.2).coeff (i : ℕ)) =
            polyOf y₁.1 y₁.2.1 * polyOf (d - y₁.1) y₁.2.2 :=
          eq_polyOf_of_monic_deg hP1_monic hP1_deg
        have hP2_eq :
            polyOf d (fun i : Fin d => (polyOf y₂.1 y₂.2.1 * polyOf (d - y₂.1) y₂.2.2).coeff (i : ℕ)) =
            polyOf y₂.1 y₂.2.1 * polyOf (d - y₂.1) y₂.2.2 :=
          eq_polyOf_of_monic_deg hP2_monic hP2_deg
        have hc : (fun i : Fin d => (polyOf y₁.1 y₁.2.1 * polyOf (d - y₁.1) y₁.2.2).coeff (i : ℕ)) =
            (fun i : Fin d => (polyOf y₂.1 y₂.2.1 * polyOf (d - y₂.1) y₂.2.2).coeff (i : ℕ)) :=
          congrArg Sigma.fst heq
        have hPeq : polyOf y₁.1 y₁.2.1 * polyOf (d - y₁.1) y₁.2.2 =
            polyOf y₂.1 y₂.2.1 * polyOf (d - y₂.1) y₂.2.2 := by
          rw [← hP1_eq, ← hP2_eq, hc]
        rw [hD] at hPeq
        have hQ : polyOf (d - y₁.1) y₁.2.2 = polyOf (d - y₂.1) y₂.2.2 :=
          mul_left_cancel₀ (polyOf_ne_zero _ _) hPeq
        cases y₁ with
        | mk a₁ p₁ =>
          cases y₂ with
          | mk a₂ p₂ =>
            dsimp only at ha hD hQ
            subst ha
            have hp1 : p₁.1 = p₂.1 := polyOf_injective _ hD
            have hp2 : p₁.2 = p₂.2 := polyOf_injective _ hQ
            cases p₁; cases p₂
            simp only at hp1 hp2
            subst hp1; subst hp2; rfl
      · intro x hx
        simp only [lhsDom, Finset.mem_sigma, Finset.mem_univ, true_and] at hx
        have hD := (mem_monicDivs (polyOf_ne_zero d x.1)).mp hx
        have hQ_monic : (polyOf d x.1 / x.2).Monic :=
          monic_div_of_dvd hD.1 (polyOf_monic d x.1) hD.2
        have hDQ : x.2 * (polyOf d x.1 / x.2) = polyOf d x.1 :=
          mul_div_eq_of_dvd hD.1.ne_zero hD.2
        have hdeg_add : x.2.natDegree + (polyOf d x.1 / x.2).natDegree = d := by
          rw [← hD.1.natDegree_mul hQ_monic, hDQ, polyOf_natDegree]
        have ha_le : x.2.natDegree ≤ d := by omega
        have hQ_deg : (polyOf d x.1 / x.2).natDegree = d - x.2.natDegree := by omega
        let c₁ : Fin x.2.natDegree → F := fun i => x.2.coeff (i : ℕ)
        let c₂ : Fin (d - x.2.natDegree) → F := fun i => (polyOf d x.1 / x.2).coeff (i : ℕ)
        have hc₁ : polyOf x.2.natDegree c₁ = x.2 := eq_polyOf_of_monic_deg hD.1 rfl
        have hc₂ : polyOf (d - x.2.natDegree) c₂ = polyOf d x.1 / x.2 :=
          eq_polyOf_of_monic_deg hQ_monic hQ_deg
        refine ⟨⟨x.2.natDegree, (c₁, c₂)⟩, ?_, ?_⟩
        · simp only [rhsDom, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
            Finset.mem_univ, and_true]
          omega
        · cases x with
          | mk cx Dx =>
            dsimp only at hc₁ hc₂ hDQ ⊢
            have h1 : (fun i : Fin d => (polyOf Dx.natDegree c₁ * polyOf (d - Dx.natDegree) c₂).coeff (i : ℕ)) = cx := by
              rw [hc₁, hc₂, hDQ]
              funext i
              exact polyOf_coeff_lt d cx i.isLt
            rw [h1, hc₁]
      · intro y hy
        simp only [rhsDom, Finset.mem_sigma, Finset.mem_range] at hy
        have hP_monic : (polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2).Monic :=
          (polyOf_monic _ _).mul (polyOf_monic _ _)
        have hP_deg : (polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2).natDegree = d := by
          rw [(polyOf_monic _ _).natDegree_mul (polyOf_monic _ _),
            polyOf_natDegree, polyOf_natDegree]
          omega
        have hP_eq :
            polyOf d (fun i : Fin d => (polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2).coeff (i : ℕ)) =
            polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2 :=
          eq_polyOf_of_monic_deg hP_monic hP_deg
        have hdiv :
            polyOf d (fun i : Fin d => (polyOf y.1 y.2.1 * polyOf (d - y.1) y.2.2).coeff (i : ℕ)) /
              polyOf y.1 y.2.1 =
            polyOf (d - y.1) y.2.2 := by
          rw [hP_eq]
          apply mul_left_cancel₀ (polyOf_ne_zero y.1 y.2.1)
          exact mul_div_eq_of_dvd (polyOf_ne_zero y.1 y.2.1) (dvd_mul_right _ _)
        rw [hdiv]
    calc ∑ c : Fin d → F, tauM (m + 2) (polyOf d c)
        = ∑ a ∈ Finset.range (d + 1),
            ∑ _c₁ : Fin a → F, ∑ c₂ : Fin (d - a) → F, tauM (m + 1) (polyOf (d - a) c₂) := hbij
      _ = ∑ a ∈ Finset.range (d + 1),
            (Fintype.card F) ^ a * (∑ c₂ : Fin (d - a) → F, tauM (m + 1) (polyOf (d - a) c₂)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Finset.sum_const]
      _ ≤ ∑ a ∈ Finset.range (d + 1),
            (Fintype.card F) ^ a * ((d - a + 1) ^ m * (Fintype.card F) ^ (d - a)) := by
          refine Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (ih (d - a))
      _ ≤ ∑ _a ∈ Finset.range (d + 1), (d + 1) ^ m * (Fintype.card F) ^ d := by
          refine Finset.sum_le_sum fun a ha => ?_
          simp only [Finset.mem_range] at ha
          have hpow : (Fintype.card F) ^ a * (Fintype.card F) ^ (d - a) = (Fintype.card F) ^ d := by
            rw [← pow_add]
            congr 1
            omega
          have hbase : (d - a + 1) ^ m ≤ (d + 1) ^ m := Nat.pow_le_pow_left (by omega) m
          calc (Fintype.card F) ^ a * ((d - a + 1) ^ m * (Fintype.card F) ^ (d - a))
              = (d - a + 1) ^ m * ((Fintype.card F) ^ a * (Fintype.card F) ^ (d - a)) := by ring
            _ = (d - a + 1) ^ m * (Fintype.card F) ^ d := by rw [hpow]
            _ ≤ (d + 1) ^ m * (Fintype.card F) ^ d := Nat.mul_le_mul_right _ hbase
      _ = (d + 1) ^ (m + 1) * (Fintype.card F) ^ d := by
          simp [Finset.sum_const]
          ring

end PolyDiv

private lemma bernoulli_linear (δ : ℝ) (hδ : 0 ≤ δ) (d : ℕ) :
    1 + (d : ℝ) * δ ≤ (1 + δ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 0 ≤ 1 + δ := by linarith
    have h2 : 0 ≤ (d : ℝ) * δ ^ 2 := by positivity
    calc 1 + ((d + 1 : ℕ) : ℝ) * δ
        = 1 + ((d : ℝ) + 1) * δ := by push_cast; ring
      _ ≤ (1 + (d : ℝ) * δ) * (1 + δ) := by nlinarith
      _ ≤ (1 + δ) ^ d * (1 + δ) := mul_le_mul_of_nonneg_right ih h1
      _ = (1 + δ) ^ (d + 1) := (pow_succ (1 + δ) d).symm

private lemma geom_partial_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ d ∈ Finset.range (N + 1), r ^ d ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have htele : (∑ d ∈ Finset.range (N + 1), r ^ d) * (1 - r) = 1 - r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [htele]
  have hrpow : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  linarith

private lemma poly_geom_partial_sum_bounded (M : ℕ) :
    ∀ r : ℝ, 0 < r → r < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ∑ d ∈ Finset.range (N + 1), ((d + 1 : ℝ) ^ M) * r ^ d ≤ C := by
  induction M with
  | zero =>
    intro r hr0 hr1
    refine ⟨1 / (1 - r), by positivity, fun N => ?_⟩
    simpa using geom_partial_sum_le r hr0.le hr1 N
  | succ M ih =>
    intro r hr0 hr1
    let t : ℝ := (1 + r) / 2
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : t < 1 := by dsimp [t]; linarith
    have hrt : r < t := by dsimp [t]; linarith
    let δ : ℝ := t / r - 1
    have hδ : 0 < δ := by
      dsimp [δ]
      rw [sub_pos, one_lt_div hr0]
      exact hrt
    have h1δ : 1 + δ = t / r := by dsimp [δ]; ring
    obtain ⟨C₀, hC₀pos, hC₀⟩ := ih t ht0 ht1
    let K : ℝ := 1 + 1 / δ
    have hKpos : 0 < K := by positivity
    refine ⟨K * C₀, mul_pos hKpos hC₀pos, fun N => ?_⟩
    have hterm : ∀ d : ℕ, ((d + 1 : ℝ) ^ (M + 1)) * r ^ d ≤ K * (((d + 1 : ℝ) ^ M) * t ^ d) := by
      intro d
      have hbern : 1 + (d : ℝ) * δ ≤ (t / r) ^ d := by
        rw [← h1δ]
        exact bernoulli_linear δ hδ.le d
      have hd1 : (d + 1 : ℝ) ≤ K * (1 + (d : ℝ) * δ) := by
        have hinv : δ * (1 / δ) = 1 := mul_one_div_cancel hδ.ne'
        have hnonneg : 0 ≤ (d : ℝ) * δ := by positivity
        have hnonneg2 : 0 ≤ 1 / δ := by positivity
        dsimp [K]
        nlinarith
      have hd_le : (d + 1 : ℝ) ≤ K * (t / r) ^ d :=
        hd1.trans (mul_le_mul_of_nonneg_left hbern hKpos.le)
      have hpow_eq : (t / r) ^ d * r ^ d = t ^ d := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hr0.ne')]
      calc ((d + 1 : ℝ) ^ (M + 1)) * r ^ d
          = (d + 1 : ℝ) * (((d + 1 : ℝ) ^ M) * r ^ d) := by rw [pow_succ]; ring
        _ ≤ (K * (t / r) ^ d) * (((d + 1 : ℝ) ^ M) * r ^ d) :=
            mul_le_mul_of_nonneg_right hd_le (by positivity)
        _ = K * (((d + 1 : ℝ) ^ M) * ((t / r) ^ d * r ^ d)) := by ring
        _ = K * (((d + 1 : ℝ) ^ M) * t ^ d) := by rw [hpow_eq]
    calc ∑ d ∈ Finset.range (N + 1), ((d + 1 : ℝ) ^ (M + 1)) * r ^ d
        ≤ ∑ d ∈ Finset.range (N + 1), K * (((d + 1 : ℝ) ^ M) * t ^ d) :=
          Finset.sum_le_sum fun d _ => hterm d
      _ = K * ∑ d ∈ Finset.range (N + 1), ((d + 1 : ℝ) ^ M) * t ^ d :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ K * C₀ := mul_le_mul_of_nonneg_left (hC₀ N) hKpos.le

theorem main_proof :
    ∀ (F : Type) [Field F] [Fintype F] (k : ℕ),
      let polyOf : ∀ m : ℕ, (Fin m → F) → Polynomial F := fun m c =>
        Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let τ : Polynomial F → ℕ := fun S =>
        ∑ m ∈ Finset.range (S.natDegree + 1),
          (@Finset.filter (Fin m → F) (fun c : Fin m → F => polyOf m c ∣ S) (Classical.decPred _) Finset.univ).card
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ∑ d ∈ Finset.range (N + 1),
          (∑ c : Fin d → F, (τ (polyOf d c) : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ (2 * d)) ≤ C := by
  intro F _ _ k
  change ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ∑ d ∈ Finset.range (N + 1),
      (∑ c : Fin d → F, (tauOf (polyOf d c) : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ (2 * d)) ≤ C
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (show 0 < Fintype.card F by omega)
  have hqge2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  let M : ℕ := 2 ^ k - 1
  have hM1 : M + 1 = 2 ^ k := Nat.sub_add_cancel h2k_pos
  obtain ⟨C, hCpos, hC⟩ := poly_geom_partial_sum_bounded M (1 / 2 : ℝ) (by norm_num) (by norm_num)
  refine ⟨C, hCpos, fun N => ?_⟩
  have hterm : ∀ d : ℕ,
      (∑ c : Fin d → F, (tauOf (polyOf d c) : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ (2 * d)) ≤
      ((d + 1 : ℝ) ^ M) * (1 / 2 : ℝ) ^ d := by
    intro d
    have hnat :
        ∑ c : Fin d → F, (tauOf (polyOf d c)) ^ k ≤
        (d + 1) ^ M * (Fintype.card F) ^ d := by
      calc ∑ c : Fin d → F, (tauOf (polyOf d c)) ^ k
          = ∑ c : Fin d → F, (monicDivs (polyOf d c)).card ^ k := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [card_monicDivs]
        _ ≤ ∑ c : Fin d → F, tauM (2 ^ k) (polyOf d c) := by
            refine Finset.sum_le_sum fun c _ => tau_pow_le k (polyOf_monic d c)
        _ = ∑ c : Fin d → F, tauM (M + 1) (polyOf d c) := by rw [hM1]
        _ ≤ (d + 1) ^ M * (Fintype.card F) ^ d := sum_tauM_succ_le M d
    have hreal :
        (∑ c : Fin d → F, (tauOf (polyOf d c) : ℝ) ^ k) ≤
        ((d + 1 : ℝ) ^ M) * (Fintype.card F : ℝ) ^ d := by
      have hcast : ((∑ c : Fin d → F, (tauOf (polyOf d c)) ^ k : ℕ) : ℝ) ≤
          (((d + 1) ^ M * (Fintype.card F) ^ d : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
    have hq2d : (Fintype.card F : ℝ) ^ (2 * d) =
        (Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ) ^ d := by
      rw [two_mul, pow_add]
    have hqd_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ d := pow_pos hqpos d
    have h2_le_qd : (2 : ℝ) ^ d ≤ (Fintype.card F : ℝ) ^ d :=
      pow_le_pow_left₀ (by norm_num) hqge2 d
    calc (∑ c : Fin d → F, (tauOf (polyOf d c) : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ (2 * d))
        ≤ (((d + 1 : ℝ) ^ M) * (Fintype.card F : ℝ) ^ d) /
            ((Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ) ^ d) := by
          rw [hq2d]
          exact div_le_div_of_nonneg_right hreal (by positivity)
      _ = ((d + 1 : ℝ) ^ M) / ((Fintype.card F : ℝ) ^ d) := by
          rw [mul_div_mul_right _ _ hqd_pos.ne']
      _ ≤ ((d + 1 : ℝ) ^ M) / ((2 : ℝ) ^ d) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2_le_qd
      _ = ((d + 1 : ℝ) ^ M) * (1 / 2 : ℝ) ^ d := by
          rw [one_div, inv_pow, div_eq_mul_inv]
  exact (Finset.sum_le_sum fun d _ => hterm d).trans (hC N)

end Conjectures.TwinPrimes.Char2ChowlaLcmDivisorMajorantAux

theorem Conjectures.TwinPrimes.Char2ChowlaLcmDivisorMajorant : (∀ (F : Type) [Field F] [Fintype F] (k : ℕ),
  let polyOf : ∀ m : ℕ, (Fin m → F) → Polynomial F := fun m c =>
    Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let τ : Polynomial F → ℕ := fun S =>
    ∑ m ∈ Finset.range (S.natDegree + 1),
      (@Finset.filter (Fin m → F) (fun c : Fin m → F => polyOf m c ∣ S) (Classical.decPred _) Finset.univ).card
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ∑ d ∈ Finset.range (N + 1),
      (∑ c : Fin d → F, (τ (polyOf d c) : ℝ) ^ k) / ((Fintype.card F : ℝ) ^ (2 * d)) ≤ C) :=
  Conjectures.TwinPrimes.Char2ChowlaLcmDivisorMajorantAux.main_proof
