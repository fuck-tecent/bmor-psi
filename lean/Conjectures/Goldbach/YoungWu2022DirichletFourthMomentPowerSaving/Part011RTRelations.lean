import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part005RTPower
import Mathlib.LinearAlgebra.PID
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part006RTHyperbolic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T26

-- RTRelations. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem hk_mul' (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm
theorem pmSpan_mul_left (x : HeckeAlg) {a : HeckeAlg} (h : a ∈ pmSpan) : x * a ∈ pmSpan := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M, rfl⟩ := hy
    refine MonoidAlgebra.induction_on (motive := fun x => x * (hk M - hk (-M)) ∈ pmSpan) x ?_ ?_ ?_
    · intro g
      rw [mul_sub, hk_mul', hk_mul', Matrix.mul_neg]
      exact Submodule.subset_span ⟨g * M, rfl⟩
    · intro f g hf hg; rw [add_mul]; exact add_mem hf hg
    · intro r f hf; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
theorem pmSpan_mul_right (x : HeckeAlg) {a : HeckeAlg} (h : a ∈ pmSpan) : a * x ∈ pmSpan := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M, rfl⟩ := hy
    refine MonoidAlgebra.induction_on (motive := fun x => (hk M - hk (-M)) * x ∈ pmSpan) x ?_ ?_ ?_
    · intro g
      rw [sub_mul, hk_mul', hk_mul', Matrix.neg_mul]
      exact Submodule.subset_span ⟨M * g, rfl⟩
    · intro f g hf hg; rw [mul_add]; exact add_mem hf hg
    · intro r f hf; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
def pmCon : RingCon HeckeAlg where
  r := PMEq
  iseqv := ⟨fun a => by unfold PMEq; simp, fun {a b} h => by
      unfold PMEq at *; rw [← neg_sub]; exact neg_mem h,
    fun {a b c} h1 h2 => by
      unfold PMEq at *; rw [← sub_add_sub_cancel a b c]; exact add_mem h1 h2⟩
  mul' {a b c d} h1 h2 := by
    unfold PMEq at *
    have : a * c - b * d = (a - b) * c + b * (c - d) := by noncomm_ring
    rw [this]; exact add_mem (pmSpan_mul_right _ h1) (pmSpan_mul_left _ h2)
  add' {a b c d} h1 h2 := by
    unfold PMEq at *
    have : a + c - (b + d) = (a - b) + (c - d) := by abel
    rw [this]; exact add_mem h1 h2
abbrev PMQ := pmCon.Quotient
def pmπ : HeckeAlg →+* PMQ := pmCon.mk'
theorem pmπ_eq_iff {a b : HeckeAlg} : pmπ a = pmπ b ↔ PMEq a b := Quotient.eq (r := pmCon.toSetoid)
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
def matL : Mat2 := !![1, 0; 1, 1]
def entSum (g : Mat2) : ℤ := g 0 0 + g 0 1 + g 1 0 + g 1 1
theorem entSum_T_mul (g : Mat2) : entSum (matT * g) = entSum g + g 1 0 + g 1 1 := by
  simp [entSum, matT, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem entSum_L_mul (g : Mat2) : entSum (matL * g) = entSum g + g 0 0 + g 0 1 := by
  simp [entSum, matL, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem T_mul_nonneg {g : Mat2} (hg : ∀ i j, 0 ≤ g i j) : ∀ i j, 0 ≤ (matT * g) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matT, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hg 0 0, hg 0 1, hg 1 0, hg 1 1]
theorem L_mul_nonneg {g : Mat2} (hg : ∀ i j, 0 ≤ g i j) : ∀ i j, 0 ≤ (matL * g) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matL, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hg 0 0, hg 0 1, hg 1 0, hg 1 1]
theorem det_matL : matL.det = 1 := by simp [matL, Matrix.det_fin_two]
theorem mul_right_inj_of_det_ne {M0 : Mat2} {m : ℤ} (hM0 : M0.det = m) (hm : m ≠ 0)
    {g1 g2 : Mat2} (h : g1 * M0 = g2 * M0) : g1 = g2 := by
  have h1 : (g1 * M0) * M0.adjugate = (g2 * M0) * M0.adjugate := by rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, hM0] at h1
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at h1
  exact smul_right_injective _ hm h1
theorem descent (m : ℤ) (hm : m ≠ 0) (a : Mat2 → ℚ)
    (hfin : {M : Mat2 | M.det = m ∧ a M ≠ 0}.Finite)
    (hsplit : ∀ M : Mat2, M.det = m → a M = a (matT * M) + a (matL * M)) :
    ∀ M : Mat2, M.det = m → a M = 0 := by
  intro M0 hM0
  by_contra hne
  set K := {M : Mat2 | M.det = m ∧ a M ≠ 0} with hK
  have key : ∀ n : ℕ, ∃ g : Mat2, (∀ i j, 0 ≤ g i j) ∧ g.det = 1 ∧ (n : ℤ) ≤ entSum g ∧
      g * M0 ∈ K := by
    intro n
    induction n with
    | zero =>
      exact ⟨1, by intro i j; fin_cases i <;> fin_cases j <;> simp, by simp,
        by simp [entSum], by simpa [hK] using ⟨hM0, hne⟩⟩
    | succ n ih =>
      obtain ⟨g, hg0, hgd, hgn, hd, hne'⟩ := ih
      have hs := hsplit _ hd
      have hp1 : 1 ≤ g 1 0 + g 1 1 := by
        by_contra hc
        have h10 : g 1 0 = 0 := by linarith [hg0 1 0, hg0 1 1]
        have h11 : g 1 1 = 0 := by linarith [hg0 1 0, hg0 1 1]
        rw [Matrix.det_fin_two, h10, h11] at hgd; simp at hgd
      have hp2 : 1 ≤ g 0 0 + g 0 1 := by
        by_contra hc
        have h10 : g 0 0 = 0 := by linarith [hg0 0 0, hg0 0 1]
        have h11 : g 0 1 = 0 := by linarith [hg0 0 0, hg0 0 1]
        rw [Matrix.det_fin_two, h10, h11] at hgd; simp at hgd
      by_cases hT : a (matT * (g * M0)) = 0
      · have hL : a (matL * (g * M0)) ≠ 0 := by
          intro h; apply hne'; rw [hs, hT, h]; simp
        refine ⟨matL * g, L_mul_nonneg hg0, ?_, ?_, ?_⟩
        · rw [Matrix.det_mul, det_matL, hgd]; simp
        · rw [entSum_L_mul]; push_cast; linarith
        · refine ⟨?_, ?_⟩
          · rw [Matrix.mul_assoc, Matrix.det_mul, det_matL, hd]; simp
          · rw [Matrix.mul_assoc]; exact hL
      · refine ⟨matT * g, T_mul_nonneg hg0, ?_, ?_, ?_⟩
        · rw [Matrix.det_mul, det_matT, hgd]; simp
        · rw [entSum_T_mul]; push_cast; linarith
        · refine ⟨?_, ?_⟩
          · rw [Matrix.mul_assoc, Matrix.det_mul, det_matT, hd]; simp
          · rw [Matrix.mul_assoc]; exact hT
  have hfinG : {g : Mat2 | g * M0 ∈ K}.Finite :=
    Set.Finite.preimage (f := fun g : Mat2 => g * M0) (fun g1 _ g2 _ h => mul_right_inj_of_det_ne hM0 hm h) hfin
  obtain ⟨B, hB⟩ := (hfinG.image entSum).bddAbove
  obtain ⟨g, -, -, hgn, hgK⟩ := key (B.toNat + 1)
  have := hB ⟨g, hgK, rfl⟩
  omega
theorem hcFun_zero (M : Mat2) : hcFun 0 M = 0 := by simp [hcFun]
theorem det_of_hcFun_ne' {n : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet n ζ) {N : Mat2}
    (h : hcFun ζ N ≠ 0) : N.det = n := by
  unfold hcFun at h
  by_cases h1 : ζ.coeff N = 0
  · rw [h1, zero_add] at h
    have := hζ (-N) (Finsupp.mem_support_iff.2 h)
    rwa [Matrix.det_neg, show (-1 : ℤ) ^ Fintype.card (Fin 2) = 1 by simp, one_mul] at this
  · exact hζ N (Finsupp.mem_support_iff.2 h1)
theorem det_matUU : (matU * matU).det = 1 := by rw [Matrix.det_mul, det_matU]; norm_num
theorem acyc_aux (m : ℕ) (hm : 1 ≤ m) (z : HeckeAlg) (hz : SupportedDet m z)
    (h1 : PMEq ((1 + hk matS) * z) 0)
    (h2 : PMEq ((1 + hk matU + hk (matU * matU)) * z) 0) : PMEq z 0 := by
  rw [pmEq_iff] at h1 h2 ⊢
  have hS : ∀ M, hcFun z M + hcFun z (matS.adjugate * M) = 0 := by
    intro M
    have := h1 M
    rwa [add_mul, one_mul, hcFun_add, hcFun_hk_mul _ det_matS, hcFun_zero] at this
  have hU : ∀ M, hcFun z M + hcFun z (matU.adjugate * M) +
      hcFun z ((matU * matU).adjugate * M) = 0 := by
    intro M
    have := h2 M
    rwa [add_mul, add_mul, one_mul, hcFun_add, hcFun_add, hcFun_hk_mul _ det_matU,
      hcFun_hk_mul _ det_matUU, hcFun_zero] at this
  have e1 : ∀ M, matS.adjugate * M = -(matS * M) := by
    intro M
    have : matS.adjugate = -matS := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.adjugate_fin_two]
    rw [this, Matrix.neg_mul]
  have e2 : matU.adjugate * matS = matL := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matU, matS, matL, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : (matU * matU).adjugate * matS = matT := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matU, matS, matT, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hsplit : ∀ M : Mat2, hcFun z M = hcFun z (matT * M) + hcFun z (matL * M) := by
    intro M
    have a1 := hS M
    rw [e1, hcFun_neg] at a1
    have a2 := hU (matS * M)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, e3] at a2
    linarith
  have hfin : {M : Mat2 | M.det = (m : ℤ) ∧ hcFun z M ≠ 0}.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (z.coeff.support ∪ z.coeff.support.image Neg.neg)) ?_
    rintro M ⟨-, hM⟩
    simp only [hcFun] at hM
    by_cases h : z.coeff M = 0
    · rw [h, zero_add] at hM
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finsupp.mem_support_iff]
      exact Or.inr ⟨-M, hM, neg_neg M⟩
    · simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finsupp.mem_support_iff]
      exact Or.inl h
  intro M
  rw [hcFun_zero]
  by_cases hdet : M.det = (m : ℤ)
  · exact descent (m : ℤ) (by exact_mod_cast (by omega : m ≠ 0)) (hcFun z) hfin (fun M _ => hsplit M) M hdet
  · by_contra hne
    exact hdet (by exact_mod_cast det_of_hcFun_ne' hz hne)
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem pmπ_smul (c : ℚ) (y : HeckeAlg) : pmπ (c • y) = c • pmπ y := by
  rfl
theorem pmπ_hk_neg (M : Mat2) : pmπ (hk (-M)) = pmπ (hk M) := by
  rw [pmπ_eq_iff]
  unfold PMEq
  rw [← neg_sub]
  exact neg_mem (Submodule.subset_span ⟨M, rfl⟩)
theorem hk_one' : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
theorem pmπ_hk_neg_one : pmπ (hk (-1)) = 1 := by
  rw [pmπ_hk_neg, hk_one', map_one]
theorem matS_sq : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
theorem matU_cube : matU * matU * matU = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem matU_S : matU * matS = -matT := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, matS, matT, Matrix.mul_apply, Fin.sum_univ_two]
theorem pmπ_S_sq : pmπ (hk matS) * pmπ (hk matS) = 1 := by
  rw [← map_mul, hk_mul', matS_sq, pmπ_hk_neg_one]
theorem pmπ_U_cube : pmπ (hk matU) * pmπ (hk matU) * pmπ (hk matU) = 1 := by
  rw [← map_mul, ← map_mul, hk_mul', hk_mul', matU_cube, pmπ_hk_neg_one]
theorem pmπ_T : pmπ (hk matT) = pmπ (hk matU) * pmπ (hk matS) := by
  rw [← map_mul, hk_mul', matU_S, pmπ_hk_neg]
theorem criterion_Q (s u X E : PMQ) (hs : s * s = 1) (hu : u * u * u = 1)
    (E1 : (1 - s) * (X - E) = 0) (E2 : (1 - u) * (s * E) = 0) :
    X = (1 + s) * ((1 / 2 : ℚ) • (X - E) + E) + (1 + u + u * u) * ((-(1 / 3) : ℚ) • (s * E)) := by
  have e1 : s * (X - E) = X - E := by
    rw [sub_mul, one_mul, sub_eq_zero] at E1; exact E1.symm
  have e2 : u * (s * E) = s * E := by
    rw [sub_mul, one_mul, sub_eq_zero] at E2; exact E2.symm
  have a1 : (1 + s) * (X - E) = (2 : ℚ) • (X - E) := by
    rw [add_mul, one_mul, e1, two_smul]
  have a2 : (1 + u + u * u) * (s * E) = (3 : ℚ) • (s * E) := by
    have e3 : u * u * (s * E) = s * E := by rw [mul_assoc, e2, e2]
    rw [add_mul, add_mul, one_mul, e2, e3]
    module
  rw [mul_add, mul_smul_comm, a1, mul_smul_comm, a2, add_mul, one_mul]
  module
def detProj (m : ℕ) (η : HeckeAlg) : HeckeAlg :=
  MonoidAlgebra.ofCoeff (Finsupp.filter (fun M : Mat2 => M.det = (m : ℤ)) η.coeff)
theorem det_neg2 (M : Mat2) : (-M).det = M.det := by simp [Matrix.det_fin_two]
theorem coeff_detProj (m : ℕ) (η : HeckeAlg) (M : Mat2) :
    (detProj m η).coeff M = if M.det = (m : ℤ) then η.coeff M else 0 := by
  unfold detProj
  rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
theorem supportedDet_detProj (m : ℕ) (η : HeckeAlg) : SupportedDet m (detProj m η) := by
  intro M hM
  have := Finsupp.mem_support_iff.1 hM
  rw [coeff_detProj] at this
  by_contra hne
  exact this (ite_eq_right hne)
theorem hcFun_detProj (m : ℕ) (η : HeckeAlg) (N : Mat2) :
    hcFun (detProj m η) N = if N.det = (m : ℤ) then hcFun η N else 0 := by
  unfold hcFun
  rw [coeff_detProj, coeff_detProj, det_neg2]
  split_ifs <;> simp
theorem hcFun_eq_zero_of_det {m : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet m ζ) {N : Mat2}
    (h : N.det ≠ (m : ℤ)) : hcFun ζ N = 0 :=
  by_contra fun hne => h (det_of_hcFun_ne' hζ hne)
theorem det_adj_mul {P : Mat2} (hP : P.det = 1) (M : Mat2) : (P.adjugate * M).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_adjugate, hP]; simp
theorem supportedDet_hk_mul {P : Mat2} (hP : P.det = 1) {m : ℕ} {x : HeckeAlg}
    (hx : SupportedDet m x) : SupportedDet m (hk P * x) := by
  intro M hM
  have h1 := Finsupp.mem_support_iff.1 hM
  rw [coeff_hk_mul P hP] at h1
  have := hx _ (Finsupp.mem_support_iff.2 h1)
  rwa [det_adj_mul hP] at this
theorem supportedDet_sub {m : ℕ} {x y : HeckeAlg} (hx : SupportedDet m x) (hy : SupportedDet m y) :
    SupportedDet m (x - y) := by
  intro M hM
  have h1 := Finsupp.mem_support_iff.1 hM
  by_cases hxM : x.coeff M = 0
  · by_cases hyM : y.coeff M = 0
    · exfalso; apply h1; simp [MonoidAlgebra.coeff_sub, hxM, hyM]
    · exact hy M (Finsupp.mem_support_iff.2 hyM)
  · exact hx M (Finsupp.mem_support_iff.2 hxM)
theorem exists_mem_ideal (m : ℕ) (hm1 : 1 ≤ m) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) :
    ∃ η1 η2 : HeckeAlg,
      PMEq ξ ((1 + hk matS) * η1 + (1 + hk matU + hk (matU * matU)) * η2) := by
  obtain ⟨η, hη⟩ := h
  have hη'S : SupportedDet m (detProj m η) := supportedDet_detProj m η
  have hη' : PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * detProj m η) := by
    rw [pmEq_iff] at hη ⊢
    intro M
    simp only [sub_mul, one_mul, hcFun_sub, hcFun_hk_mul _ det_matS, hcFun_hk_mul _ det_matT]
      at hη ⊢
    by_cases hd : M.det = (m : ℤ)
    · rw [hcFun_detProj, hcFun_detProj, ite_eq_left hd, ite_eq_left (by rw [det_adj_mul det_matT]; exact hd)]
      exact hη M
    · have h1 : (matS.adjugate * M).det ≠ (m : ℤ) := by rwa [det_adj_mul det_matS]
      have h2 : (matT.adjugate * M).det ≠ (m : ℤ) := by rwa [det_adj_mul det_matT]
      rw [hcFun_eq_zero_of_det hS hd, hcFun_eq_zero_of_det hS h1, hcFun_detProj, hcFun_detProj,
        ite_eq_right hd, ite_eq_right h2]
  set η' := detProj m η with hη'def
  set z : HeckeAlg := (ξ - η') - hk matS * (ξ - η') with hzdef
  have hz : SupportedDet m z :=
    supportedDet_sub (supportedDet_sub hS hη'S) (supportedDet_hk_mul det_matS
      (supportedDet_sub hS hη'S))
  set s := pmπ (hk matS) with hsdef
  set u := pmπ (hk matU) with hudef
  set X := pmπ ξ with hXdef
  set E := pmπ η' with hEdef
  have hs := pmπ_S_sq
  have hu := pmπ_U_cube
  have hE : (1 - s) * X = (1 - u * s) * E := by
    have := (pmπ_eq_iff.2 hη')
    rw [map_mul, map_mul, map_sub, map_sub, map_one, pmπ_T] at this
    exact this
  have hzq : pmπ z = (1 - s) * (X - E) := by
    simp only [hzdef, map_sub, map_mul, sub_mul, one_mul]
    <;> rfl
  have hzq' : (1 - s) * (X - E) = (1 - u) * (s * E) := by
    rw [mul_sub, hE, sub_mul, one_mul, sub_mul, one_mul, sub_mul, one_mul, mul_assoc]
    abel
  have h1 : PMEq ((1 + hk matS) * z) 0 := by
    rw [← pmπ_eq_iff, map_mul, map_add, map_one, hzq, map_zero]
    have : (1 + s) * ((1 - s) * (X - E)) = (1 - s * s) * (X - E) := by
      rw [← mul_assoc]
      apply congrArg (fun z : PMQ => z * (X - E))
      rw [mul_sub, mul_one, add_mul, one_mul]
      abel
    rw [this, hs]; simp
  have h2 : PMEq ((1 + hk matU + hk (matU * matU)) * z) 0 := by
    rw [← pmπ_eq_iff, map_mul, map_add, map_add, map_one, ← hk_mul', map_mul, hzq, hzq', map_zero]
    have : (1 + u + u * u) * ((1 - u) * (s * E)) = (1 - u * u * u) * (s * E) := by
      rw [← mul_assoc, mul_sub, mul_one, add_mul, add_mul, one_mul]
      abel
    rw [this, hu]; simp
  have hz0 := pmπ_eq_iff.2 (acyc_aux m hm1 z hz h1 h2)
  rw [hzq, map_zero] at hz0
  have hz0' : (1 - u) * (s * E) = 0 := by rw [← hzq']; exact hz0
  refine ⟨(1 / 2 : ℚ) • (ξ - η') + η', (-(1 / 3) : ℚ) • (hk matS * η'), ?_⟩
  rw [← pmπ_eq_iff]
  simp only [map_add, map_mul, map_one, pmπ_smul, map_sub]
  exact criterion_Q s u X E hs hu hz0 hz0'
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem algActN_eq_zero_of_one_sub_S (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) :
    ∀ Φ ∈ WN N w, algActN N w ξ Φ = 0 := by
  intro Φ hΦ
  obtain ⟨η1, η2, hη⟩ := exists_mem_ideal m hm1 ξ hS h
  have hV : Φ ∈ VN N w := hΦ.1.1
  have hA : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have hB : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [algActN_pmEq N w hw hη Φ hV, algActN_add, LinearMap.add_apply, algActN_mul N w _ _ Φ hV,
    algActN_mul N w _ _ Φ hV, hA, hB]
  simp
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem hk_mul_hk_hr (A B : Mat2) : hk A * hk B = hk (A * B) := by
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
theorem pmSpan_mul_left_hr (a : HeckeAlg) {x : HeckeAlg} (hx : x ∈ pmSpan) : a * x ∈ pmSpan := by
  induction a using MonoidAlgebra.induction_on with
  | of A =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      rw [mul_sub, hk_mul_hk_hr, hk_mul_hk_hr, Matrix.mul_neg]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | add a b ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
theorem pmSpan_mul_right_hr (a : HeckeAlg) {x : HeckeAlg} (hx : x ∈ pmSpan) : x * a ∈ pmSpan := by
  induction a using MonoidAlgebra.induction_on with
  | of A =>
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨M, rfl⟩ := hy
      rw [sub_mul, hk_mul_hk_hr, hk_mul_hk_hr, Matrix.neg_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy
  | add a b ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
theorem PMEq.refl' (x : HeckeAlg) : PMEq x x := by simp [PMEq]
theorem PMEq.of_eq {x y : HeckeAlg} (h : x = y) : PMEq x y := by simp [PMEq, h]
theorem PMEq.trans' {x y z : HeckeAlg} (h : PMEq x y) (h' : PMEq y z) : PMEq x z := by
  have := add_mem h h'; simpa [PMEq] using this
theorem PMEq.add' {x y x' y' : HeckeAlg} (h : PMEq x y) (h' : PMEq x' y') :
    PMEq (x + x') (y + y') := by
  have := add_mem h h'; unfold PMEq; convert this using 1; abel
theorem PMEq.sub' {x y x' y' : HeckeAlg} (h : PMEq x y) (h' : PMEq x' y') :
    PMEq (x - x') (y - y') := by
  have := sub_mem h h'; unfold PMEq; convert this using 1; abel
theorem PMEq.mul_left' (a : HeckeAlg) {x y : HeckeAlg} (h : PMEq x y) : PMEq (a * x) (a * y) := by
  have := pmSpan_mul_left_hr a h; simpa [PMEq, mul_sub] using this
theorem PMEq.mul_right' (a : HeckeAlg) {x y : HeckeAlg} (h : PMEq x y) : PMEq (x * a) (y * a) := by
  have := pmSpan_mul_right_hr a h; simpa [PMEq, sub_mul] using this
theorem PMEq.smul' (c : ℚ) {x y : HeckeAlg} (h : PMEq x y) : PMEq (c • x) (c • y) := by
  have := Submodule.smul_mem _ c h; simpa [PMEq, smul_sub] using this
theorem pScal_mul_comm (s : ℕ) (M : Mat2) : pScal s * M = M * pScal s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem hk_pScal_comm (s : ℕ) (x : HeckeAlg) : hk (pScal s) * x = x * hk (pScal s) := by
  induction x using MonoidAlgebra.induction_on with
  | of A => rw [hk_mul_hk_hr, hk_mul_hk_hr, pScal_mul_comm]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul c a ha => rw [mul_smul_comm, smul_mul_assoc, ha]
theorem propA_iff (n : ℕ) (ξ : HeckeAlg) :
    PropA n ξ ↔ ∃ η : HeckeAlg,
      PMEq ((1 - hk matS) * ξ) (heckeInfty n * (1 - hk matS) + (1 - hk matT) * η) := by
  unfold PropA PMEq
  refine exists_congr fun η => ?_
  have : (1 - hk matS) * ξ - (heckeInfty n * (1 - hk matS) + (1 - hk matT) * η) =
      (1 - hk matS) * ξ - heckeInfty n * (1 - hk matS) - (1 - hk matT) * η := by abel
  rw [this]
theorem propA_mul_aux {T₁ T₂ ξ₁ ξ₂ : HeckeAlg}
    (h₁ : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ₁) (T₁ * (1 - hk matS) + (1 - hk matT) * η))
    (h₂ : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * ξ₂) (T₂ * (1 - hk matS) + (1 - hk matT) * η))
    (hT : ∃ θ : HeckeAlg, PMEq (T₁ * (1 - hk matT)) ((1 - hk matT) * θ)) :
    ∃ η : HeckeAlg, PMEq ((1 - hk matS) * (ξ₁ * ξ₂))
      (T₁ * T₂ * (1 - hk matS) + (1 - hk matT) * η) := by
  obtain ⟨η₁, h₁⟩ := h₁
  obtain ⟨η₂, h₂⟩ := h₂
  obtain ⟨θ, hθ⟩ := hT
  refine ⟨θ * η₂ + η₁ * ξ₂, ?_⟩
  have e1 := PMEq.mul_right' ξ₂ h₁
  have e2 := (PMEq.mul_left' T₁ h₂)
  have e3 := PMEq.mul_right' η₂ hθ
  refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * ξ₁ * ξ₂) (by noncomm_ring)) ?_
  refine PMEq.trans' e1 ?_
  refine PMEq.trans' (PMEq.of_eq (y := T₁ * ((1 - hk matS) * ξ₂) + (1 - hk matT) * (η₁ * ξ₂))
    (by noncomm_ring)) ?_
  refine PMEq.trans' (PMEq.add' e2 (PMEq.refl' _)) ?_
  refine PMEq.trans' (PMEq.of_eq (y := T₁ * T₂ * (1 - hk matS) + T₁ * (1 - hk matT) * η₂
    + (1 - hk matT) * (η₁ * ξ₂)) (by noncomm_ring)) ?_
  refine PMEq.trans' (PMEq.add' (PMEq.add' (PMEq.refl' _) e3) (PMEq.refl' _)) ?_
  exact PMEq.of_eq (by noncomm_ring)
theorem pzT_of_pos {n : ℕ} (hn : 1 ≤ n) : pzT n = pzElem n hn := by simp [pzT, hn]
theorem pzT_supported {n : ℕ} (hn : 1 ≤ n) : SupportedDet n (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_supported n hn
theorem pzT_propA {n : ℕ} (hn : 1 ≤ n) : PropA n (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_propA n hn
theorem pzT_propB {n : ℕ} (hn : 1 ≤ n) : PropB (pzT n) := by
  rw [pzT_of_pos hn]; exact pzElem_propB n hn
theorem supportedDet_mul {a b : ℕ} {x y : HeckeAlg} (hx : SupportedDet a x)
    (hy : SupportedDet b y) : SupportedDet (a * b) (x * y) := by
  classical
  intro M hM
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hM
  unfold Finsupp.sum at hM
  obtain ⟨A, hA, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  obtain ⟨B, hB, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  by_cases hAB : A * B = M
  · subst hAB
    rw [Matrix.det_mul, hx A hA, hy B hB]; push_cast; rfl
  · simp [hAB] at h3
theorem supportedDet_sub_hr {a : ℕ} {x y : HeckeAlg} (hx : SupportedDet a x)
    (hy : SupportedDet a y) : SupportedDet a (x - y) := by
  classical
  intro M hM
  rw [MonoidAlgebra.coeff_sub] at hM
  rcases Finset.mem_union.1 (Finsupp.support_sub hM) with h | h
  exacts [hx M h, hy M h]
theorem supportedDet_smul {a : ℕ} (c : ℚ) {x : HeckeAlg} (hx : SupportedDet a x) :
    SupportedDet a (c • x) := fun M hM => hx M (by rw [MonoidAlgebra.coeff_smul] at hM; exact Finsupp.support_smul hM)
theorem supportedDet_hk_pScal (s : ℕ) : SupportedDet (s * s) (hk (pScal s)) := by
  intro M hM
  have : M = pScal s := by
    simpa [hk, MonoidAlgebra.of_apply, Finsupp.mem_support_iff, MonoidAlgebra.single_apply,
      Finsupp.single_apply] using hM
  subst this
  simp [pScal, Matrix.det_fin_two]
theorem pzT_pow_zeta (p : ℕ) [Fact p.Prime] (m : ℕ) :
    SupportedDet (p ^ (m + 2)) (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m))) ∧
    ∃ η : HeckeAlg, PMEq ((1 - hk matS) * (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m)))) ((1 - hk matT) * η) := by
  have hp := (Fact.out : p.Prime)
  have h1 : ∀ k, 1 ≤ p ^ k := fun k => Nat.one_le_pow _ _ hp.pos
  have hp1 : 1 ≤ p := hp.one_lt.le
  refine ⟨?_, ?_⟩
  · refine supportedDet_sub_hr (supportedDet_sub_hr ?_ (pzT_supported (h1 _))) ?_
    · have := supportedDet_mul (pzT_supported (h1 (m + 1))) (pzT_supported hp1)
      convert this using 1; ring
    · refine supportedDet_smul _ ?_
      have := supportedDet_mul (supportedDet_hk_pScal p) (pzT_supported (h1 m))
      convert this using 1; ring
  · obtain ⟨a1, hA1⟩ := (propA_iff _ _).1 (pzT_propA (h1 (m + 1)))
    obtain ⟨a2, hA2⟩ := (propA_iff _ _).1 (pzT_propA hp1)
    obtain ⟨a3, hA3⟩ := (propA_iff _ _).1 (pzT_propA (h1 (m + 2)))
    obtain ⟨a4, hA4⟩ := (propA_iff _ _).1 (pzT_propA (h1 m))
    obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T (p ^ (m + 1)) (h1 _)
    obtain ⟨b, hb⟩ := propA_mul_aux ⟨a1, hA1⟩ ⟨a2, hA2⟩ ⟨θ, hθ⟩
    obtain ⟨c, hc⟩ := heckeInfty_prime_pow_mul p m
    have hb' := PMEq.mul_right' (1 - hk matS) hc
    have hcen : (1 - hk matS) * (hk (pScal p) * pzT (p ^ m)) =
        hk (pScal p) * ((1 - hk matS) * pzT (p ^ m)) := by
      have hc1 : (1 - hk matS) * hk (pScal p) = hk (pScal p) * (1 - hk matS) := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hk_pScal_comm]
      rw [← mul_assoc, hc1, mul_assoc]
    have e4 := PMEq.mul_left' (hk (pScal p)) hA4
    refine ⟨b - a3 - (p : ℚ) • (hk (pScal p) * a4) + c * (1 - hk matS), ?_⟩
    have f1 := PMEq.sub' (PMEq.sub' hb hA3) (PMEq.smul' (p : ℚ) (PMEq.trans' (PMEq.of_eq hcen) e4))
    have hv : hk (pScal p) * (1 - hk matT) = (1 - hk matT) * hk (pScal p) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hk_pScal_comm]
    refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * (pzT (p ^ (m + 1)) * pzT p) -
      (1 - hk matS) * pzT (p ^ (m + 2)) - (p : ℚ) • ((1 - hk matS) * (hk (pScal p) * pzT (p ^ m))))
      (by rw [mul_sub, mul_sub, mul_smul_comm])) ?_
    refine PMEq.trans' f1 ?_
    have g1 := PMEq.mul_right' (1 - hk matS) hc
    have g2 := PMEq.sub' (PMEq.sub' (PMEq.add' g1 (PMEq.refl' ((1 - hk matT) * b)))
      (PMEq.refl' (heckeInfty (p ^ (m + 2)) * (1 - hk matS) + (1 - hk matT) * a3)))
      (PMEq.refl' ((p : ℚ) • (hk (pScal p) * (heckeInfty (p ^ m) * (1 - hk matS) +
        (1 - hk matT) * a4))))
    refine PMEq.trans' g2 (PMEq.of_eq ?_)
    have hh : hk (pScal p) * ((1 - hk matT) * a4) = (1 - hk matT) * (hk (pScal p) * a4) := by
      rw [← mul_assoc, hv, mul_assoc]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_sub, ← mul_assoc, mul_one, one_mul] at hh ⊢
    rw [sub_right_inj.1 hh]
    abel
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def Pres (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : Prop :=
  (∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w) ∧ (∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w)
theorem WN_le_VN (N : ℕ) [NeZero N] (w : ℕ) : WN N w ≤ VN N w :=
  le_trans inf_le_left inf_le_left
namespace Pres
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem mul (hw : Even w) {ξ η : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w η) :
    Pres N w (ξ * η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_mul N w ξ η Φ (WN_le_VN N w hΦ)]; exact hη.1 _ (hξ.1 _ hΦ)
  · have h1 := CN_le_WN N w hw hΦ
    rw [algActN_mul N w ξ η Φ (WN_le_VN N w h1)]; exact hη.2 _ (hξ.2 _ hΦ)
theorem smul (c : ℚ) {ξ : HeckeAlg} (hξ : Pres N w ξ) : Pres N w (c • ξ) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hξ.1 _ hΦ)
  · rw [algActN_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hξ.2 _ hΦ)
theorem sub {ξ η : HeckeAlg} (hξ : Pres N w ξ) (hη : Pres N w η) : Pres N w (ξ - η) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_sub, LinearMap.sub_apply]; exact sub_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_sub, LinearMap.sub_apply]; exact sub_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)
end Pres
theorem opV_mk {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ : HeckeAlg} (h : Pres N w ξ)
    (Φ : WN N w) :
    opV N w ξ (Submodule.Quotient.mk Φ) =
      Submodule.Quotient.mk (p := CNW N w) ⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ := by
  classical
  have hW : ∀ x ∈ WN N w, algActN N w ξ x ∈ WN N w := h.1
  have hle : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) := by
    intro x hx
    simp only [restrictOp, dite_eq_left hW, Submodule.mem_comap, LinearMap.restrict_apply]
    exact h.2 _ hx
  unfold opV
  rw [dite_eq_left hle, Submodule.mapQ_apply]
  simp only [restrictOp, dite_eq_left hW]
  rfl
theorem opV_eq_zero_of_kill {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ : HeckeAlg}
    (h : Pres N w ξ) (hk : ∀ Φ ∈ WN N w, algActN N w ξ Φ = 0) : opV N w ξ = 0 := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw h]
  have : (⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ : WN N w) = 0 := Subtype.ext (hk Φ Φ.2)
  rw [this]; rfl
theorem opV_mul {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ η : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w η) : opV N w (ξ * η) = opV N w η ∘ₗ opV N w ξ := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.mul hw hη)]
  simp only [LinearMap.comp_apply]
  rw [opV_mk hw hξ, opV_mk hw hη]
  congr 1
  exact Subtype.ext (algActN_mul N w ξ η Φ (WN_le_VN N w Φ.2))
theorem opV_smul {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) (c : ℚ) {ξ : HeckeAlg}
    (hξ : Pres N w ξ) : opV N w (c • ξ) = (c : ℂ) • opV N w ξ := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.smul c), LinearMap.smul_apply, opV_mk hw hξ, ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (by simp [algActN_smul])
theorem opV_sub {N : ℕ} [NeZero N] {w : ℕ} (hw : Even w) {ξ η : HeckeAlg} (hξ : Pres N w ξ)
    (hη : Pres N w η) : opV N w (ξ - η) = opV N w ξ - opV N w η := by
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opV_mk hw (hξ.sub hη), LinearMap.sub_apply, opV_mk hw hξ, opV_mk hw hη,
    ← Submodule.Quotient.mk_sub]
  congr 1
  exact Subtype.ext (by simp [algActN_sub])
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
theorem heckeRec_abstract {A : Type*} [Ring A] [Algebra ℂ A] (p : ℂ) (q : ℕ → A) (c : A)
    (H : ℕ → A) (hq0 : q 0 = 1) (hcomm : q 1 * c = c * q 1)
    (hK : ∀ j, q 1 * q (j + 1) = q (j + 2) + p • (c * q j))
    (H0 : H 0 = (2 : ℂ) • 1) (H1 : H 1 = q 1)
    (Hrec : ∀ j, H (j + 2) = q 1 * H (j + 1) - p • (c * H j)) :
    ∀ n, H (n + 2) = q (n + 2) - p • (c * q n) := by
  have key : ∀ n, H (n + 2) = q (n + 2) - p • (c * q n) ∧
      H (n + 3) = q (n + 3) - p • (c * q (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have k0 : q 1 * q 1 = q 2 + p • (c * q 0) := hK 0
      have k1 : q 1 * q 2 = q 3 + p • (c * q 1) := hK 1
      have h2 : H 2 = q 2 - p • (c * q 0) := by
        rw [Hrec 0, H1, H0, hq0]
        rw [hq0] at k0
        simp only [mul_smul_comm, mul_one] at k0 ⊢
        rw [k0]
        module
      refine ⟨h2, ?_⟩
      show H 3 = q 3 - p • (c * q 1)
      rw [Hrec 1, H1, h2, hq0]
      simp only [mul_sub, mul_smul_comm, mul_one, hcomm]
      rw [k1]
      module
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show H (n + 4) = q (n + 4) - p • (c * q (n + 2))
      have e1 := ih.1
      have e2 := ih.2
      have k1 : q 1 * q (n + 3) = q (n + 4) + p • (c * q (n + 2)) := hK (n + 2)
      have k0 : q 1 * q (n + 1) = q (n + 2) + p • (c * q n) := hK n
      have h4 : H (n + 4) = q 1 * H (n + 3) - p • (c * H (n + 2)) := Hrec (n + 2)
      have : q 1 * (c * q (n + 1)) = c * q (n + 2) + p • (c * (c * q n)) := by
        rw [← mul_assoc, hcomm, mul_assoc, k0, mul_add, mul_smul_comm]
      rw [h4, e1, e2]
      simp only [mul_sub, mul_smul_comm]
      rw [k1, this]
      module
  exact fun n => (key n).1
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section aux
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem pres_pzT_pow (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (j : ℕ) :
    Pres N w (pzT (p ^ j)) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have hc : (p ^ j).Coprime N := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact ⟨algActN_mem_WN N w hw _ hc _ (pzT_supported h1) (pzT_propB h1),
    algActN_mem_CN N w hw _ h1 hc _ (pzT_supported h1) (pzT_propA h1)⟩
theorem pres_pScal (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    Pres N w (hk (pScal p)) := by
  have hc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  exact ⟨algActN_pScal_mem_WN N w hw p hc, algActN_pScal_mem_CN N w hw p hc⟩
theorem supportedDet_hk {M : Mat2} {n : ℕ} (h : M.det = n) : SupportedDet n (hk M) := by
  intro A hA
  have : A = M := by
    simpa [hk, MonoidAlgebra.of_apply, Finsupp.mem_support_iff, MonoidAlgebra.single_apply,
      Finsupp.single_apply] using hA
  rw [this]; exact h
theorem pzT_one_act (hw : Even w) : ∀ Φ ∈ WN N w, algActN N w (pzT 1) Φ = Φ := by
  intro Φ hΦ
  have h1 : (1 : ℕ) ≥ 1 := le_rfl
  obtain ⟨a, ha⟩ := (propA_iff _ _).1 (pzT_propA (le_refl 1))
  rw [heckeInfty_one] at ha
  have hS : SupportedDet 1 (pzT 1 - 1) := by
    refine supportedDet_sub_hr (pzT_supported (le_refl 1)) ?_
    have : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
    rw [this]; exact supportedDet_hk (by simp)
  have hη : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * (pzT 1 - 1)) ((1 - hk matT) * η) := by
    refine ⟨a, ?_⟩
    refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * pzT 1 - (1 - hk matS)) (by noncomm_ring)) ?_
    have := PMEq.sub' ha (PMEq.refl' (1 * (1 - hk matS)))
    refine PMEq.trans' (PMEq.sub' ha (PMEq.refl' (1 - hk matS))) (PMEq.of_eq ?_)
    noncomm_ring
  have := algActN_eq_zero_of_one_sub_S N w hw 1 le_rfl (Nat.coprime_one_left N) _ hS hη Φ hΦ
  rw [algActN_sub, LinearMap.sub_apply, algActN_one N w Φ (WN_le_VN N w hΦ)] at this
  exact sub_eq_zero.1 this
theorem pzT_zeta_kill (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (m : ℕ) :
    ∀ Φ ∈ WN N w, algActN N w (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m))) Φ = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hS, hη⟩ := pzT_pow_zeta p m
  have hc : (p ^ (m + 2)).Coprime N :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact algActN_eq_zero_of_one_sub_S N w hw _ (Nat.one_le_pow _ _ hp.pos) hc _ hS hη
end aux
section main
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem opV_pzT_one (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    opV N w (pzT (p ^ 0)) = LinearMap.id := by
  rw [pow_zero]
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  have h1 : Pres N w (pzT 1) := by simpa using pres_pzT_pow hw p hpN 0
  rw [opV_mk hw h1]
  have : (⟨algActN N w (pzT 1) Φ, h1.1 Φ Φ.2⟩ : WN N w) = Φ := Subtype.ext (pzT_one_act (N := N) hw Φ Φ.2)
  rw [this]; rfl
theorem opV_hk_mul (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (j : ℕ) :
    opV N w (hk (pScal p) * pzT (p ^ j)) = opV N w (hk (pScal p)) * opV N w (pzT (p ^ j)) ∧
    opV N w (hk (pScal p)) * opV N w (pzT (p ^ j)) =
      opV N w (pzT (p ^ j)) * opV N w (hk (pScal p)) := by
  have h1 := pres_pScal (N := N) (w := w) hw p hpN
  have h2 := pres_pzT_pow (N := N) hw p hpN j
  have e1 := opV_mul hw h2 h1
  have e2 := opV_mul hw h1 h2
  rw [← Module.End.mul_eq_comp] at e1 e2
  rw [hk_pScal_comm] at e2
  exact ⟨by rw [hk_pScal_comm]; exact e1, e1.symm.trans e2⟩
theorem opV_K (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (m : ℕ) :
    opV N w (pzT p) * opV N w (pzT (p ^ (m + 1))) =
      opV N w (pzT (p ^ (m + 2))) + (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ m)) := by
  have hA := pres_pzT_pow (N := N) (w := w) hw p hpN (m + 1)
  have hB : Pres N w (pzT p) := by simpa using pres_pzT_pow (N := N) (w := w) hw p hpN 1
  have hC := pres_pzT_pow (N := N) (w := w) hw p hpN (m + 2)
  have hD := (pres_pScal (N := N) (w := w) hw p hpN).mul hw (pres_pzT_pow hw p hpN m)
  have hAB := hA.mul hw hB
  have hz := opV_eq_zero_of_kill hw ((hAB.sub hC).sub (hD.smul (p : ℚ))) (pzT_zeta_kill hw p hpN m)
  rw [opV_sub hw (hAB.sub hC) (hD.smul (p : ℚ)), opV_sub hw hAB hC, opV_smul hw _ hD,
    opV_mul hw hA hB, Rat.cast_natCast, sub_sub, sub_eq_zero] at hz
  rw [Module.End.mul_eq_comp]; exact hz
theorem heckeSeq_eq (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n =
      opV N w (pzT (p ^ n)) - (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ (n - 2))) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  set q : ℕ → Module.End ℂ (VMod N w) := fun j => opV N w (pzT (p ^ j)) with hq
  set c : Module.End ℂ (VMod N w) := opV N w (hk (pScal p)) with hc
  have hD : opV N w (Dalg p w) = (((p : ℂ) ^ w)⁻¹) • c := by
    have := opV_smul hw (((p : ℚ) ^ w)⁻¹) (pres_pScal (N := N) (w := w) hw p hpN)
    rw [Dalg, this]; push_cast; rfl
  have hX : ∀ j, opV N w (hk (pScal p) * pzT (p ^ j)) = c * q j := fun j =>
    (opV_hk_mul hw p hpN j).1
  have hcomm : ∀ j, q j * c = c * q j := fun j => ((opV_hk_mul hw p hpN j).2).symm
  have hq1 : opV N w (pzT p) = q 1 := by simp only [hq, pow_one]
  have hK : ∀ j, q 1 * q (j + 1) = q (j + 2) + (p : ℂ) • (c * q j) := by
    intro j
    have := opV_K hw p hpN j
    rw [hX j, hq1] at this
    exact this
  have hk1 : ((p : ℂ) ^ (((w : ℤ) + 2) - 1)) * ((p : ℂ) ^ w)⁻¹ = p := by
    have : ((w : ℤ) + 2) - 1 = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast, pow_succ]
    field_simp
  have Hrec : ∀ j, heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) (j + 2) =
      q 1 * heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) (j + 1) -
        (p : ℂ) • (c * heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) j) := by
    intro j
    rw [heckeSeq, hD, hq1, LinearMap.smul_comp, smul_smul, hk1]
    rfl
  have key := heckeRec_abstract (A := Module.End ℂ (VMod N w)) (p : ℂ) q c
    (heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2))
    (opV_pzT_one hw p hpN) (hcomm 1) hK
    (by simp [heckeSeq]; rfl) (by simp [heckeSeq, hq1]) Hrec j
  rw [key, hX]
end main
theorem heckeSeq_opV (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n =
      opV N w (pzT (p ^ n)) - (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ (n - 2))) :=
  heckeSeq_eq hw p hpN n hn
theorem commute_opV (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) : Commute (opV N w (pzT p)) (opV N w (Dalg p w)) := by
  have h := (opV_hk_mul hw p hpN 1).2
  have hD : opV N w (Dalg p w) = (((p : ℂ) ^ w)⁻¹) • opV N w (hk (pScal p)) := by
    have := opV_smul hw (((p : ℚ) ^ w)⁻¹) (pres_pScal (N := N) (w := w) hw p hpN)
    rw [Dalg, this]; push_cast; rfl
  rw [hD]
  refine Commute.smul_right ?_ _
  rw [pow_one] at h
  exact h.symm
end RamanujanPeterssonGeneral
end
end

-- RTEisenstein. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
abbrev FnB_bdtr (N : ℕ) := PVec N → ℂ
def sigB_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) : PVec N := ![y 0, y 1 + k * y 0]
theorem sigB_sigB_bdtr (N : ℕ) (k j : ZMod N) (y : PVec N) :
    sigB_bdtr N k (sigB_bdtr N j y) = sigB_bdtr N (k + j) y := by
  ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring
theorem sigB_zero_bdtr (N : ℕ) (y : PVec N) : sigB_bdtr N 0 y = y := by
  ext i; fin_cases i <;> simp [sigB_bdtr]
theorem sigB_neg_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) :
    sigB_bdtr N k (-y) = -sigB_bdtr N k y := by
  ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring
def sigB_hom_bdtr (N : ℕ) (k : ZMod N) : PVec N →+ PVec N where
  toFun := sigB_bdtr N k
  map_zero' := by ext i; fin_cases i <;> simp [sigB_bdtr]
  map_add' a b := by ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring
theorem sigB_rowAct_bdtr (N : ℕ) (y : PVec N) : rowAct N y matT = sigB_bdtr N 1 y := by
  ext i; fin_cases i <;> simp [rowAct, matN, matT, sigB_bdtr, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring
theorem addOrderOf_sigB_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) :
    addOrderOf (sigB_bdtr N k y) = addOrderOf y := by
  have hinj : Function.Injective (sigB_hom_bdtr N k) := fun a b h => by
    have := congrArg (sigB_bdtr N (-k)) h
    simpa [sigB_hom_bdtr, sigB_sigB_bdtr, sigB_zero_bdtr] using this
  exact addOrderOf_injective (sigB_hom_bdtr N k) hinj y
def KB_bdtr (N : ℕ) [NeZero N] : Submodule ℂ (FnB_bdtr N) :=
  { carrier := {c | (∀ y, addOrderOf y ≠ N → c y = 0) ∧ (∀ y, c (sigB_bdtr N 1 y) = c y) ∧
      ∀ y, c (-y) = c y}, add_mem' := fun {a b} ha hb =>
      ⟨fun y h => by simp [ha.1 y h, hb.1 y h],
        fun y => by simp [ha.2.1 y, hb.2.1 y], fun y => by simp [ha.2.2 y, hb.2.2 y]⟩
    zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    smul_mem' r {a} ha := ⟨fun y h => by simp [ha.1 y h], fun y => by simp [ha.2.1 y],
      fun y => by simp [ha.2.2 y]⟩ }
open Classical in
def projB_bdtr (N : ℕ) [NeZero N] : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := if addOrderOf y = N then
    (1 / (2 * (N : ℂ))) * ∑ k : ZMod N, (c (sigB_bdtr N k y) + c (-sigB_bdtr N k y)) else 0
  map_add' a b := by
    ext y; by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.add_apply, Finset.sum_add_distrib]; ring
    · simp [h]
  map_smul' r a := by
    ext y; by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
        ← mul_add]; ring
    · simp [h]
theorem projB_mem_bdtr (N : ℕ) [NeZero N] (c : FnB_bdtr N) : projB_bdtr N c ∈ KB_bdtr N := by
  classical
  refine ⟨fun y h => by simp [projB_bdtr, h], fun y => ?_, fun y => ?_⟩
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, addOrderOf_sigB_bdtr]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun k => ?_
    simp [sigB_sigB_bdtr]
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, addOrderOf_neg]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sigB_neg_bdtr, add_comm]
theorem KB_sig_bdtr (N : ℕ) [NeZero N] {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) (k : ZMod N)
    (y : PVec N) : c (sigB_bdtr N k y) = c y := by
  have : ∀ n : ℕ, c (sigB_bdtr N (n : ZMod N) y) = c y := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have := sigB_sigB_bdtr N 1 (n : ZMod N) y
      rw [add_comm] at this
      push_cast
      rw [← this, hc.2.1, ih]
  have h := this k.val
  simpa using h
theorem projB_of_mem_bdtr (N : ℕ) [NeZero N] {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    projB_bdtr N c = c := by
  classical
  ext y
  by_cases h : addOrderOf y = N
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true]
    simp only [KB_sig_bdtr N hc, hc.2.2, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [projB_bdtr, h, hc.1 y h]
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem polyActW_shift_bdtr (w : ℕ) (M : Mat2) (h0 : M 0 0 = 1) (h1 : M 1 0 = 0) (h2 : M 1 1 = 1)
    (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w M P = P.comp (X + C ((M 0 1 : ℤ) : ℂ)) := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases hz : P = 0
    · simp [hz]
    · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 hP)
  rw [comp_eq_sum_left, sum_over_range' _ (by simp) (w + 1) hdeg]
  simp [polyActW, h0, h1, h2]
theorem const_of_comp_bdtr (N : ℕ) (hN : N ≠ 0) (P : ℂ[X]) (h : P.comp (X + C (N : ℂ)) = P) :
    P = C (P.coeff 0) := by
  have key : ∀ n : ℕ, P.eval ((n : ℂ) * N) = P.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := congrArg (eval ((n : ℂ) * N)) h
      rw [eval_comp] at this
      simp only [eval_add, eval_X, eval_C] at this
      rw [← ih, ← this]; push_cast; ring_nf
  have hinf : Set.Infinite {x | eval x P = eval x (C (P.eval 0))} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ) * N) ?_ ?_
    · intro a b hab
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      simpa [this] using hab
    · intro n; simpa using key n
  have := eq_of_infinite_eval_eq _ _ hinf
  rw [coeff_zero_eq_eval_zero]; exact this
def iotaB_bdtr (N : ℕ) [NeZero N] : FnB_bdtr N →ₗ[ℂ] FunN N where
  toFun c x := open Classical in if addOrderOf x = N then C (c x) else 0
  map_add' a b := by
    ext x : 1; classical by_cases h : addOrderOf x = N <;> simp [h]
  map_smul' r a := by
    ext x : 1; classical by_cases h : addOrderOf x = N <;> simp [h]
def rhoB_bdtr (N : ℕ) [NeZero N] : FunN N →ₗ[ℂ] FnB_bdtr N where
  toFun Q x := (Q x).coeff 0
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
theorem iotaB_apply_bdtr (N : ℕ) [NeZero N] (c : FnB_bdtr N) (x : PVec N) :
    iotaB_bdtr N c x = open Classical in if addOrderOf x = N then C (c x) else 0 := rfl
theorem rhoB_apply_bdtr (N : ℕ) [NeZero N] (Q : FunN N) (x : PVec N) :
    rhoB_bdtr N Q x = (Q x).coeff 0 := rfl
theorem det_matT_bdtr (N : ℕ) : IsUnit (((matT.det : ℤ)) : ZMod N) := by
  simp [matT, Matrix.det_fin_two_of]
theorem actN_matT_sig_bdtr (N : ℕ) [NeZero N] (w : ℕ) (Q : FunN N) (x : PVec N) :
    actN N w matT Q (sigB_bdtr N 1 x) = polyActW w matT (Q x) := by
  classical
  rw [actN_apply]
  have : ({x' | rowAct N x' matT = sigB_bdtr N 1 x} : Finset (PVec N)) = {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← sigB_rowAct_bdtr]
    exact ⟨fun h => rowAct_inj N matT (det_matT_bdtr N) h, fun h => by rw [h]⟩
  rw [this, Finset.sum_singleton]
theorem IndT_sig_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) (x : PVec N) :
    Q (sigB_bdtr N 1 x) = (Q x).comp (X + C (1 : ℂ)) := by
  have h1 : actN N w matT Q = Q := by
    have := hQ.2
    simpa [sub_eq_zero] using this
  have := actN_matT_sig_bdtr N w Q x
  rw [h1] at this
  rw [this, polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT]) (by simp [matT]) _
    (hQ.1 x).1]
  simp [matT]
theorem IndT_const_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w)
    (x : PVec N) : Q x = C ((Q x).coeff 0) := by
  have hn : ∀ n : ℕ, Q (sigB_bdtr N (n : ZMod N) x) = (Q x).comp (X + C (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have e := sigB_sigB_bdtr N 1 (n : ZMod N) x
      rw [add_comm] at e
      push_cast
      rw [← e, IndT_sig_bdtr N w hQ, ih, comp_assoc]
      simp only [add_comp, X_comp, C_comp]
      congr 1
      simp only [map_natCast, C_add, add_assoc, C_1]
      rw [add_comm (1 : ℂ[X]) _]
  have := hn N
  simp only [ZMod.natCast_self, sigB_zero_bdtr] at this
  exact const_of_comp_bdtr N (NeZero.ne N) _ this.symm
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem iotaB_mem_bdtr (N : ℕ) [NeZero N] (w : ℕ) {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    iotaB_bdtr N c ∈ IndT N w := by
  classical
  have hV : iotaB_bdtr N c ∈ VN N w := by
    intro v
    refine ⟨?_, fun h => by simp [iotaB_apply_bdtr, h], ?_⟩
    · rw [iotaB_apply_bdtr]
      split_ifs
      · exact mem_degreeLT.2 ((degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos w))
      · exact zero_mem _
    · simp [iotaB_apply_bdtr, hc.2.2 v]
  refine ⟨hV, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  ext1 y
  obtain ⟨x, rfl⟩ : ∃ x, y = sigB_bdtr N 1 x := ⟨sigB_bdtr N (-1) y, by
    rw [sigB_sigB_bdtr]; simp [sigB_zero_bdtr]⟩
  rw [actN_matT_sig_bdtr, polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT])
    (by simp [matT]) _ (hV x).1]
  simp only [LinearMap.id_apply, iotaB_apply_bdtr, addOrderOf_sigB_bdtr, hc.2.1]
  split_ifs <;> simp
theorem iotaB_inj_bdtr (N : ℕ) [NeZero N] {c c' : FnB_bdtr N} (hc : c ∈ KB_bdtr N)
    (hc' : c' ∈ KB_bdtr N) (h : iotaB_bdtr N c = iotaB_bdtr N c') : c = c' := by
  classical
  ext y
  by_cases hy : addOrderOf y = N
  · have := congrFun h y
    simpa [iotaB_apply_bdtr, hy] using this
  · rw [hc.1 y hy, hc'.1 y hy]
theorem rhoB_mem_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    rhoB_bdtr N Q ∈ KB_bdtr N := by
  refine ⟨fun y h => by simp [rhoB_apply_bdtr, (hQ.1 y).2.1 h], fun y => ?_, fun y => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, Q y = C a := ⟨_, IndT_const_bdtr N w hQ y⟩
    simp [rhoB_apply_bdtr, IndT_sig_bdtr N w hQ y, ha]
  · simp [rhoB_apply_bdtr, (hQ.1 y).2.2]
theorem iotaB_rhoB_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    iotaB_bdtr N (rhoB_bdtr N Q) = Q := by
  classical
  ext1 y
  by_cases hy : addOrderOf y = N
  · simp only [iotaB_apply_bdtr, hy, ite_true, rhoB_apply_bdtr]
    exact (IndT_const_bdtr N w hQ y).symm
  · simp [iotaB_apply_bdtr, hy, (hQ.1 y).2.1 hy]
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem trace_IndT_bdtr (N : ℕ) [NeZero N] (w : ℕ) (g : FunN N →ₗ[ℂ] FunN N)
    (hg : ∀ Q ∈ IndT N w, g Q ∈ IndT N w) (f : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N)
    (hρ : ∀ c ∈ KB_bdtr N, rhoB_bdtr N (g (iotaB_bdtr N c)) = f c) :
    LinearMap.trace ℂ (IndT N w) (restrictOp (IndT N w) g) =
      ∑ z : PVec N, f (projB_bdtr N (Pi.single z 1)) z := by
  classical
  have hK : ∀ c ∈ KB_bdtr N, f c ∈ KB_bdtr N ∧ g (iotaB_bdtr N c) = iotaB_bdtr N (f c) := by
    intro c hc
    have h1 := hg _ (iotaB_mem_bdtr N w hc)
    refine ⟨?_, ?_⟩
    · rw [← hρ c hc]; exact rhoB_mem_bdtr N w h1
    · rw [← hρ c hc, iotaB_rhoB_bdtr N w h1]
  let e : KB_bdtr N ≃ₗ[ℂ] IndT N w := LinearEquiv.ofBijective
    (LinearMap.codRestrict (IndT N w) ((iotaB_bdtr N).comp (KB_bdtr N).subtype)
      (fun c => iotaB_mem_bdtr N w c.2))
    ⟨fun a b h => Subtype.ext (iotaB_inj_bdtr N a.2 b.2 (congrArg Subtype.val h)),
     fun q => ⟨⟨rhoB_bdtr N q, rhoB_mem_bdtr N w q.2⟩, Subtype.ext (iotaB_rhoB_bdtr N w q.2)⟩⟩
  have he : ∀ c : KB_bdtr N, (e c : FunN N) = iotaB_bdtr N c := fun c => rfl
  let fK : KB_bdtr N →ₗ[ℂ] KB_bdtr N := f.restrict (fun c hc => (hK c hc).1)
  have hres : restrictOp (IndT N w) g = e.conj fK := by
    ext1 q
    obtain ⟨c, rfl⟩ := e.surjective q
    rw [LinearEquiv.conj_apply_apply]
    simp only [restrictOp, dite_eq_left hg]
    apply Subtype.ext
    simp only [LinearMap.restrict_coe_apply, he]
    rw [(hK c c.2).2, LinearEquiv.symm_apply_apply]
    rfl
  rw [hres, LinearMap.trace_conj']
  have hfp : ∀ x, (f ∘ₗ projB_bdtr N) x ∈ KB_bdtr N := fun x =>
    (hK _ (projB_mem_bdtr N x)).1
  have h2 := LinearMap.trace_restrict_eq_of_forall_mem (KB_bdtr N) (f ∘ₗ projB_bdtr N) hfp
  have h3 : (f ∘ₗ projB_bdtr N).restrict (fun x _ => hfp x) = fK := by
    ext1 c
    apply Subtype.ext
    simp [fK, projB_of_mem_bdtr N c.2]
  rw [h3] at h2
  rw [h2, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (PVec N)), Matrix.trace]
  simp [LinearMap.toMatrix_apply]
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem IndT_pScal_bdtr (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N)
    {Q : FunN N} (hQ : Q ∈ IndT N w) : algActN N w (hk (pScal s)) Q ∈ IndT N w := by
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hQ1V : algActN N w (hk (pScal s)) Q ∈ VN N w := by
    rw [algActN_hk]; exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Q hV
  refine ⟨hQ1V, ?_⟩
  show actN N w matT (algActN N w (hk (pScal s)) Q) - algActN N w (hk (pScal s)) Q = 0
  have := algActN_comm_pScal N w s (hk matT) Q hV
  rw [algActN_hk N w matT, hT] at this
  rw [← this, sub_self]
theorem IndT_heckeInfty_bdtr (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    algActN N w (heckeInfty m) Q ∈ IndT N w := by
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hkill : ∀ θ : HeckeAlg, algActN N w ((1 - hk matT) * θ) Q = 0 := by
    intro θ
    rw [algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk, algActN_one N w Q hV, hT,
      sub_self, map_zero]
  have hQ1V : algActN N w (heckeInfty m) Q ∈ VN N w :=
    algActN_heckeInfty_mem_VN N w hw m hm Q hV
  refine ⟨hQ1V, ?_⟩
  show actN N w matT (algActN N w (heckeInfty m) Q) - algActN N w (heckeInfty m) Q = 0
  obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := algActN_pmEq N w hw hθ Q hV
  rw [hkill θ, algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk,
    algActN_one N w _ hQ1V] at h1
  exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def MabB_bdtr (s a b d : ℕ) : Mat2 := !![((s * a : ℕ) : ℤ), ((s * b : ℕ) : ℤ); 0, ((s * d : ℕ) : ℤ)]
theorem pScal_mul_heckeInfty_bdtr (s m : ℕ) :
    hk (pScal s) * heckeInfty m =
      ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a), hk (MabB_bdtr s a b (m / a)) := by
  unfold heckeInfty
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hk_mul_hk]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, MabB_bdtr, Matrix.mul_apply, Fin.sum_univ_two]
open Classical in
def pushB_bdtr (N : ℕ) [NeZero N] (M : Mat2) : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := ∑ x with rowAct N x M = y, c x
  map_add' a b := by ext y; simp [Finset.sum_add_distrib]
  map_smul' r a := by ext y; simp [Finset.mul_sum]
def fB_bdtr (N : ℕ) [NeZero N] (w s m : ℕ) : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N :=
  ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
    (((s * (m / a) : ℕ) : ℂ) ^ w) • pushB_bdtr N (MabB_bdtr s a b (m / a))
theorem polyActW_C_upper_bdtr (w : ℕ) (M : Mat2) (h : M 1 0 = 0) (a : ℂ) :
    polyActW w M (C a) = C (a * ((M 1 1 : ℤ) : ℂ) ^ w) := by
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single 0]
  · simp [h, mul_comm]
  · intro i _ hi; simp [coeff_C, hi]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos w)) h0
theorem coeff_polyActW_iota_bdtr (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (h : M 1 0 = 0)
    {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) (x : PVec N) :
    (polyActW w M (iotaB_bdtr N c x)).coeff 0 = ((M 1 1 : ℤ) : ℂ) ^ w * c x := by
  classical
  by_cases hx : addOrderOf x = N
  · rw [iotaB_apply_bdtr, ite_eq_left hx, polyActW_C_upper_bdtr w M h, coeff_C_zero, mul_comm]
  · rw [iotaB_apply_bdtr, ite_eq_right hx, hc.1 x hx]; simp
theorem rhoB_actN_iota_bdtr (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (h : M 1 0 = 0)
    {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    rhoB_bdtr N (actN N w M (iotaB_bdtr N c)) = (((M 1 1 : ℤ) : ℂ) ^ w) • pushB_bdtr N M c := by
  classical
  ext y
  rw [rhoB_apply_bdtr, actN_apply, finsetSum_coeff]
  simp only [coeff_polyActW_iota_bdtr N w M h hc, pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
theorem rhoB_g_iota_bdtr (N : ℕ) [NeZero N] (w s m : ℕ) {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    rhoB_bdtr N (algActN N w (hk (pScal s) * heckeInfty m) (iotaB_bdtr N c)) = fB_bdtr N w s m c := by
  rw [pScal_mul_heckeInfty_bdtr, algActN_sum, LinearMap.sum_apply, map_sum, fB_bdtr,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algActN_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algActN_hk, rhoB_actN_iota_bdtr N w _ (by simp [MabB_bdtr]) hc]
  have : (MabB_bdtr s a b (m / a)) 1 1 = ((s * (m / a) : ℕ) : ℤ) := rfl
  rw [this, Int.cast_natCast]; rfl
end RamanujanPeterssonGeneral
end
end

-- RTIhara. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem restrictOp_eq_trw {N : ℕ} (W : Submodule ℂ (FunN N)) (f : FunN N →ₗ[ℂ] FunN N)
    (h : ∀ x ∈ W, f x ∈ W) : restrictOp W f = f.restrict h := by
  unfold restrictOp
  exact dite_eq_left h
theorem PropB.scal_trw (s : ℕ) {ξ : HeckeAlg} (h : PropB ξ) : PropB (hk (pScal s) * ξ) := by
  obtain ⟨⟨η1, h1⟩, ⟨η2, h2⟩⟩ := h
  refine ⟨⟨hk (pScal s) * η1, ?_⟩, ⟨hk (pScal s) * η2, ?_⟩⟩
  · have := PMEq.mul_left_trw (hk (pScal s)) h1
    rw [← mul_assoc, ← mul_assoc, hk_pScal_mul_comm_trw s (1 + hk matU + hk (matU * matU))] at this
    simpa only [mul_assoc] using this
  · have := PMEq.mul_left_trw (hk (pScal s)) h2
    rw [← mul_assoc, ← mul_assoc, hk_pScal_mul_comm_trw s (1 + hk matS)] at this
    simpa only [mul_assoc] using this
section
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem scal_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ VN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ hΦ]
  exact algActN_mem_VN_trw N w hw m hm ξ hS _ (actN_pScal_mem_VN_trw N w hw s hs Φ hΦ)
theorem scal_A_to_B_trw (hw : Even w) {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VN N w, algActN N w ξ' Φ ∈ VN N w) (Φ : FunN N) (hΦ : Φ ∈ Asp_trw N w) :
    algActN N w ξ' Φ ∈ Bsp_trw N w := by
  obtain ⟨η, hη⟩ := hB.2
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_mul N w _ _ Φ hΦ.1,
    algActN_pmEq N w hw hη Φ hΦ.1, algActN_mul N w _ _ Φ hΦ.1]
  have : algActN N w (1 + hk matS) Φ = 0 := hΦ.2
  rw [this, map_zero]
theorem scal_B_to_A_trw (hw : Even w) {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VN N w, algActN N w ξ' Φ ∈ VN N w) (Φ : FunN N) (hΦ : Φ ∈ Bsp_trw N w) :
    algActN N w ξ' Φ ∈ Asp_trw N w := by
  obtain ⟨η, hη⟩ := hB.1
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_mul N w _ _ Φ hΦ.1,
    algActN_pmEq N w hw hη Φ hΦ.1, algActN_mul N w _ _ Φ hΦ.1]
  have : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [this, map_zero]
theorem finiteDimensional_VN_trw : FiniteDimensional ℂ (VN N w) := by
  haveI : ∀ _ : PVec N, Module.Finite ℂ (degreeLT ℂ (w + 1)) := fun _ =>
    LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (w + 1)).symm
  let φ : VN N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
    LinearMap.pi fun v => LinearMap.codRestrict (degreeLT ℂ (w + 1))
      ((LinearMap.proj v).comp (VN N w).subtype) (fun Φ => (Φ.2 v).1)
  have hinj : Function.Injective φ := by
    intro Φ Ψ h
    apply Subtype.ext
    funext v
    exact congrArg (fun F => (F v : ℂ[X])) h
  exact Module.Finite.of_injective φ hinj
theorem mem_sup_comap_trw (x : VN N w) (hx : (x : FunN N) ∈ Asp_trw N w ⊔ Bsp_trw N w) :
    x ∈ (Asp_trw N w).comap (VN N w).subtype ⊔ (Bsp_trw N w).comap (VN N w).subtype := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  have : x = (⟨a, ha.1⟩ : VN N w) + ⟨b, hb.1⟩ := Subtype.ext hab.symm
  rw [this]
  exact Submodule.add_mem_sup (show (⟨a, ha.1⟩ : VN N w) ∈ _ from ha)
    (show (⟨b, hb.1⟩ : VN N w) ∈ _ from hb)
theorem scal_mem_WN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) (Φ : FunN N) (hΦ : Φ ∈ WN N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ WN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ (WN_le_VN_trw N w hΦ)]
  refine algActN_mem_WN N w hw m hm ξ hS hB _ ?_
  have := algActN_pScal_mem_WN N w hw s hs Φ hΦ
  rwa [algActN_hk] at this
theorem scal_mem_CN_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) (Φ : FunN N)
    (hΦ : Φ ∈ CN N w) : algActN N w (hk (pScal s) * ξ) Φ ∈ CN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ (WN_le_VN_trw N w (CN_le_WN N w hw hΦ))]
  refine algActN_mem_CN N w hw m hm1 hm ξ hS hA _ ?_
  have := algActN_pScal_mem_CN N w hw s hs Φ hΦ
  rwa [algActN_hk] at this
theorem trace_WN_eq_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (WN N w) (restrictOp (WN N w) (algActN N w (hk (pScal s) * ξ))) =
      LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w (hk (pScal s) * ξ))) -
        if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
  haveI := finiteDimensional_VN_trw N w
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hV : ∀ Φ ∈ VN N w, f Φ ∈ VN N w := scal_mem_VN_trw N w hw m hm s hs ξ hS
  have hW : ∀ Φ ∈ WN N w, f Φ ∈ WN N w := scal_mem_WN_trw N w hw m hm s hs ξ hS hB
  have hB' := PropB.scal_trw s hB
  rw [restrictOp_eq_trw _ f hV, restrictOp_eq_trw _ f hW]
  set fV := f.restrict hV with hfV
  let AV : Submodule ℂ (VN N w) := (Asp_trw N w).comap (VN N w).subtype
  let BV : Submodule ℂ (VN N w) := (Bsp_trw N w).comap (VN N w).subtype
  have hAB : ∀ x ∈ AV, fV x ∈ BV := fun x hx => scal_A_to_B_trw N w hw hB' hV x hx
  have hBA : ∀ x ∈ BV, fV x ∈ AV := fun x hx => scal_B_to_A_trw N w hw hB' hV x hx
  have hK : AV ⊔ BV ≤ (AV ⊔ BV).comap fV := sup_le
    (fun x hx => Submodule.mem_sup_right (hAB x hx))
    (fun x hx => Submodule.mem_sup_left (hBA x hx))
  have hC : ∀ x ∈ AV ⊓ BV, fV x ∈ AV ⊓ BV := fun x hx => ⟨hBA x hx.2, hAB x hx.1⟩
  have key := trace_eq_inf_add_quot_trw AV BV fV hAB hBA hK hC
  have heq : AV ⊓ BV = (WN N w).comap (VN N w).subtype := by
    ext x
    rw [WN_eq_inf_trw]
    rfl
  have hcomap : ∀ x ∈ (WN N w).comap (VN N w).subtype, fV x ∈ (WN N w).comap (VN N w).subtype :=
    fun x hx => hW x hx
  have step1 : LinearMap.trace ℂ (AV ⊓ BV : Submodule ℂ (VN N w)) (fV.restrict hC) =
      LinearMap.trace ℂ (WN N w) (f.restrict hW) := by
    rw [trace_restrict_congr_trw heq fV hC hcomap]
    exact trace_comap_eq_trw (WN_le_VN_trw N w) f hV hW
  rw [step1] at key
  have hq : LinearMap.trace ℂ (VN N w ⧸ (AV ⊔ BV)) ((AV ⊔ BV).mapQ (AV ⊔ BV) fV hK) =
      if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl]
      let lV : VN N 0 →ₗ[ℂ] ℂ := (lamN_trw N).comp (VN N 0).subtype
      have hsurj : Function.Surjective lV := by
        intro c
        refine ⟨⟨eL_trw N ![0, 1] (C (c / 2)),
          eL_mem_VN_trw N 0 _ (addOrderOf_zero_one_trw N) _
            (mem_degreeLT.2 (lt_of_le_of_lt degree_C_le (by norm_num)))⟩, ?_⟩
        show lamN_trw N (eL_trw N ![0, 1] (C (c / 2))) = c
        rw [lamN_eL_trw]; simp; ring
      have hfl : ∀ x, lV (fV x) = (coeffSum_trw ξ : ℂ) * lV x := by
        intro x
        show lamN_trw N (f x) = _
        have e : lV x = lamN_trw N x.1 := rfl
        rw [e, hf, lamN_algActN_trw, coeffSum_mul_trw, coeffSum_hk_trw]
        push_cast
        ring
      have hKe : AV ⊔ BV = LinearMap.ker lV := by
        apply le_antisymm
        · exact sup_le (fun x hx => Asp_le_ker_lam_trw N hx) (fun x hx => Bsp_le_ker_lam_trw N hx)
        · intro x hx
          exact mem_sup_comap_trw N 0 x
            (ker_lam_le_sup_trw N ⟨x.2, hx⟩)
      exact trace_mapQ_of_functional_ker_trw lV hsurj fV _ hfl _ hKe hK
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      have htop : AV ⊔ BV = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact mem_sup_comap_trw N w x (VN_le_sup_of_pos_trw N w hw hw' x.2)
      haveI : Subsingleton (VN N w ⧸ (AV ⊔ BV)) :=
        Submodule.Quotient.subsingleton_iff.2 htop
      exact trace_of_subsingleton_trw _
  rw [hq] at key
  rw [key]
  ring
end
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N]
theorem matN_det_trw (M : Mat2) : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
  unfold matN
  exact ((Int.castRingHom (ZMod N)).map_det M).symm
variable {N}
theorem rowAct_cancel_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    Matrix.vecMul (rowAct N x M) (matN N M)⁻¹ = x := by
  have h : IsUnit (matN N M).det := by rw [matN_det_trw]; exact hM
  rw [rowAct, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one]
theorem rowAct_injective_trw {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    Function.Injective (fun x => rowAct N x M) := by
  intro x x' h
  have := congrArg (fun y => Matrix.vecMul y (matN N M)⁻¹) h
  simpa [rowAct_cancel_trw hM] using this
theorem actN_apply_of_eq_trw (w : ℕ) {M : Mat2} (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N)
    (z0 y : PVec N) (h : rowAct N z0 M = y) :
    actN N w M Φ y = polyActW w M (Φ z0) := by
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single z0]
  · intro z hz hne
    exfalso
    simp at hz
    exact hne (rowAct_injective_trw hM (hz.trans h.symm))
  · intro hz; simp at hz; exact absurd (by simpa using h) hz
end
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem algActN_finset_sum_trw {ι : Type*} (s : Finset ι) (g : ι → HeckeAlg) :
    algActN N w (∑ i ∈ s, g i) = ∑ i ∈ s, algActN N w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActN_zero_trw]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algActN_add, ih]
theorem heckeInfty_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : algActN N w (heckeInfty m) Φ ∈ VN N w := by
  unfold heckeInfty
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  have hdvd : a ∣ m := (Nat.mem_divisors.1 ha).1
  have : (!![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] : Mat2).det = m := by
    rw [Matrix.det_fin_two_of]
    have : (a : ℤ) * ((m / a : ℕ) : ℤ) = m := by exact_mod_cast Nat.mul_div_cancel' hdvd
    linarith
  rw [this]
  simpa using (ZMod.isUnit_iff_coprime m N).2 hm
theorem IndT_actN_T_trw (Q : FunN N) (hQ : Q ∈ IndT N w) : actN N w matT Q = Q := by
  have := hQ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at this
  exact this
theorem IndT_one_sub_T_trw (Q : FunN N) (hQ : Q ∈ IndT N w) : algActN N w (1 - hk matT) Q = 0 := by
  rw [algActN_one_sub_trw N w Q hQ.1, IndT_actN_T_trw N w Q hQ, sub_self]
theorem mem_IndT_of_trw (Q : FunN N) (hV : Q ∈ VN N w) (h : algActN N w (1 - hk matT) Q = 0) :
    Q ∈ IndT N w := by
  refine ⟨hV, ?_⟩
  rw [algActN_one_sub_trw N w Q hV, sub_eq_zero] at h
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact h.symm
theorem scalInfty_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (Q : FunN N) (hQ : Q ∈ VN N w) : algActN N w (hk (pScal s) * heckeInfty m) Q ∈ VN N w := by
  rw [algActN_scal_mul_trw N w s _ Q hQ]
  exact heckeInfty_mem_VN_trw N w hw m hm _ (actN_pScal_mem_VN_trw N w hw s hs Q hQ)
theorem scalInfty_mem_IndT_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk (pScal s) * heckeInfty m) Q ∈ IndT N w := by
  refine mem_IndT_of_trw N w _ (scalInfty_mem_VN_trw N w hw m hm s hs Q hQ.1) ?_
  obtain ⟨η, hη⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := PMEq.mul_left_trw (hk (pScal s)) hη
  have e : hk (pScal s) * ((1 - hk matT) * η) = (1 - hk matT) * (hk (pScal s) * η) := by
    rw [← mul_assoc, hk_pScal_mul_comm_trw s (1 - hk matT), mul_assoc]
  rw [e] at h1
  rw [← algActN_mul N w _ _ Q hQ.1, mul_assoc, algActN_pmEq N w hw h1 Q hQ.1,
    algActN_mul N w _ _ Q hQ.1, IndT_one_sub_T_trw N w Q hQ, map_zero]
theorem scal_lc_trw (s : ℕ) (y z : HeckeAlg) :
    y * (hk (pScal s) * z) = hk (pScal s) * (y * z) := by
  rw [← mul_assoc, ← hk_pScal_mul_comm_trw s y, mul_assoc]
theorem intertwine_alg_trw (s : ℕ) (ξ T η : HeckeAlg) :
    (hk matS - 1) * (hk (pScal s) * ξ) - (hk (pScal s) * T) * (hk matS - 1) =
      -(hk (pScal s) * ((1 - hk matS) * ξ - T * (1 - hk matS) - (1 - hk matT) * η)) -
        (1 - hk matT) * (hk (pScal s) * η) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, scal_lc_trw]
  noncomm_ring
theorem intertwine_trw (hw : Even w) (m : ℕ) (s : ℕ) (ξ : HeckeAlg) (hA : PropA m ξ)
    (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk matS - 1) (algActN N w (hk (pScal s) * heckeInfty m) Q) =
      algActN N w (hk (pScal s) * ξ) (algActN N w (hk matS - 1) Q) := by
  obtain ⟨η, hη⟩ := hA
  rw [← algActN_mul N w _ _ Q hQ.1, ← algActN_mul N w _ _ Q hQ.1]
  have h := intertwine_alg_trw s ξ (heckeInfty m) η
  have hD : hk (pScal s) * ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
      (1 - hk matT) * η) ∈ pmSpan := mul_mem_pmSpan_trw _ _ hη
  have h0 : algActN N w (hk (pScal s) * ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
      (1 - hk matT) * η)) Q = 0 := algActN_of_pmEq_zero_trw N w hw (by simpa [PMEq] using hD) Q hQ.1
  have h2 : algActN N w ((1 - hk matT) * (hk (pScal s) * η)) Q = 0 := by
    rw [algActN_mul N w _ _ Q hQ.1, IndT_one_sub_T_trw N w Q hQ, map_zero]
  have h3 := congrArg (fun x => algActN N w x Q) h
  simp only [algActN_sub_trw, algActN_neg_trw, LinearMap.sub_apply, LinearMap.neg_apply, h0, h2] at h3
  exact (sub_eq_zero.1 (by simpa using h3)).symm
end
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem IndT_phi_eq_trw (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_hk, algActN_one N w Q hQ.1]
theorem actN_eq_of_phi_zero_trw (hw : Even w) (Q : FunN N) (hQ : Q ∈ IndT N w)
    (h : algActN N w (hk matS - 1) Q = 0) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    actN N w (g : Mat2) Q = Q := by
  rw [IndT_phi_eq_trw N w Q hQ, sub_eq_zero] at h
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact h
    · exact IndT_actN_T_trw N w Q hQ
  | one => exact actN_one_trw N w Q hQ.1
  | mul x y _ _ hx hy => rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Q hQ.1, hx, hy]
  | inv x _ hx =>
    calc actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q
        = actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) (actN N w (x : Mat2) Q) := by
          rw [hx]
      _ = actN N w ((x * x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Q := by
          rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Q hQ.1]
      _ = Q := by
          rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]; exact actN_one_trw N w Q hQ.1
theorem det_matTN_trw (N : ℕ) : (matTN_trw N).det = 1 := by simp [matTN_trw, Matrix.det_fin_two]
theorem det_matLN_trw (N : ℕ) : (matLN_trw N).det = 1 := by simp [matLN_trw, Matrix.det_fin_two]
theorem IndT_ker_zero_trw (hw : Even w) (hw0 : 0 < w) (Q : FunN N) (hQ : Q ∈ IndT N w)
    (h : algActN N w (hk matS - 1) Q = 0) : Q = 0 := by
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matTN_trw N, det_matTN_trw N⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matLN_trw N, det_matLN_trw N⟩
  have h1 := actN_eq_of_phi_zero_trw N w hw Q hQ h gT
  have h2 := actN_eq_of_phi_zero_trw N w hw Q hQ h gL
  funext y
  have e1 := actN_apply_of_eq_trw w (M := matTN_trw N) (by rw [det_matTN_trw]; simp) Q y y
    (rowAct_matTN_trw N y)
  have e2 := actN_apply_of_eq_trw w (M := matLN_trw N) (by rw [det_matLN_trw]; simp) Q y y
    (rowAct_matLN_trw N y)
  have h1' : actN N w (matTN_trw N) Q = Q := h1
  have h2' : actN N w (matLN_trw N) Q = Q := h2
  rw [h1'] at e1
  rw [h2'] at e2
  exact fixed_zero_trw N w (NeZero.ne N) hw0 (Q y) (hQ.1 y).1 e1.symm e2.symm
end
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section
variable (N : ℕ) [NeZero N]
variable (w : ℕ)
theorem IndT_le_VN_trw : IndT N w ≤ VN N w := fun _ h => h.1
theorem trace_CN_eq_trw (hw : Even w) (hw0 : 0 < w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    LinearMap.trace ℂ (CN N w) (restrictOp (CN N w) (algActN N w (hk (pScal s) * ξ))) =
      bdryTr N w s m := by
  haveI := finiteDimensional_VN_trw N w
  haveI : FiniteDimensional ℂ (IndT N w) := Submodule.finiteDimensional_of_le (IndT_le_VN_trw N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hCN : ∀ x ∈ CN N w, f x ∈ CN N w := scal_mem_CN_trw N w hw m hm1 hm s hs ξ hS hA
  have hInd : ∀ x ∈ IndT N w, algActN N w (hk (pScal s) * heckeInfty m) x ∈ IndT N w :=
    scalInfty_mem_IndT_trw N w hw m hm1 hm s hs
  rw [restrictOp_eq_trw _ f hCN]
  unfold bdryTr
  rw [restrictOp_eq_trw _ _ hInd]
  set g := (algActN N w (hk (pScal s) * heckeInfty m)).restrict hInd with hg
  let ψ : IndT N w →ₗ[ℂ] CN N w := (algActN N w (hk matS - 1)).restrict (p := IndT N w)
    (q := CN N w) (fun x hx => Submodule.mem_map_of_mem hx)
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcomm : ∀ x, ψ (g x) = (f.restrict hCN) (ψ x) := by
    intro x
    apply Subtype.ext
    exact intertwine_trw N w hw m s ξ hA x.1 x.2
  have key := trace_eq_ker_add_trw ψ hψ g (f.restrict hCN) hcomm
  have kt : ∀ hkk : (∀ x ∈ LinearMap.ker ψ, g x ∈ LinearMap.ker ψ),
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict hkk) = 0 := by
    intro hkk
    have hker : ∀ x : LinearMap.ker ψ, algActN N w (hk matS - 1) x.1.1 = 0 := by
      intro x
      have := x.2
      rw [LinearMap.mem_ker] at this
      exact congrArg Subtype.val this
    haveI : Subsingleton (LinearMap.ker ψ) := ⟨fun a b => by
      have ha := IndT_ker_zero_trw N w hw hw0 a.1.1 a.1.2 (hker a)
      have hb := IndT_ker_zero_trw N w hw hw0 b.1.1 b.1.2 (hker b)
      exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
    rw [Subsingleton.elim (g.restrict hkk) 0, map_zero]
  rw [key, kt]
  ring
end
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem trace_mapQ_congr_trw {M : Type*} [AddCommGroup M] [Module ℂ M] (p : Submodule ℂ M)
    (F F' : M →ₗ[ℂ] M) (h : F = F') (hF : p ≤ p.comap F) (hF' : p ≤ p.comap F') :
    LinearMap.trace ℂ (M ⧸ p) (p.mapQ p F hF) = LinearMap.trace ℂ (M ⧸ p) (p.mapQ p F' hF') := by
  subst h; rfl
theorem trace_opV_eq (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (hw0 : 0 < w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w (hk (pScal s) * ξ))) -
        bdryTr N w s m := by
  haveI := finiteDimensional_VN_trw N w
  haveI : FiniteDimensional ℂ (WN N w) := Submodule.finiteDimensional_of_le (WN_le_VN_trw N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hW : ∀ Φ ∈ WN N w, f Φ ∈ WN N w := scal_mem_WN_trw N w hw m hm s hs ξ hS hB
  have hC : ∀ Φ ∈ CN N w, f Φ ∈ CN N w := scal_mem_CN_trw N w hw m hm1 hm s hs ξ hS hA
  have hr := restrictOp_eq_trw (WN N w) f hW
  have hle : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) f) := by
    rw [hr]; exact fun x hx => hC x.1 hx
  have hle' : CNW N w ≤ (CNW N w).comap (f.restrict hW) := fun x hx => hC x.1 hx
  have hop : LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * ξ)) =
      LinearMap.trace ℂ (WN N w ⧸ CNW N w) ((CNW N w).mapQ (CNW N w) (f.restrict hW) hle') := by
    unfold opV
    rw [dite_eq_left hle]
    exact trace_mapQ_congr_trw _ _ _ hr _ _
  have hsplit := trace_eq_restrict_add_mapQ (CNW N w) (f.restrict hW) hle'
  have hCNW := trace_comap_eq_trw (CN_le_WN N w hw) f hW hC
  have hWN := trace_WN_eq_trw N w hw m hm s hs ξ hS hB
  have hCN := trace_CN_eq_trw N w hw hw0 m hm1 hm s hs ξ hS hA
  rw [restrictOp_eq_trw _ f hW] at hWN
  rw [restrictOp_eq_trw _ f hC] at hCN
  rw [hop]
  have e : LinearMap.trace ℂ (WN N w ⧸ CNW N w) ((CNW N w).mapQ (CNW N w) (f.restrict hW) hle') =
      LinearMap.trace ℂ (WN N w) (f.restrict hW) -
        LinearMap.trace ℂ (CNW N w) ((f.restrict hW).restrict hle') := by
    rw [hsplit]; ring
  rw [e]
  have e2 : LinearMap.trace ℂ (CNW N w) ((f.restrict hW).restrict hle') =
      LinearMap.trace ℂ (CN N w) (f.restrict hC) := hCNW
  rw [e2, hWN, hCN, ite_eq_right hw0.ne', sub_zero]
end RamanujanPeterssonGeneral
end

end

section

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
lemma pScal_mul (s : ℕ) (M : Mat2) : pScal s * M = (s : ℤ) • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two]
lemma coeff_hk_pScal_mul_smul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) (M : Mat2) :
    (hk (pScal s) * ξ).coeff ((s : ℤ) • M) = ξ.coeff M := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_eq_mul_coeff M, one_mul]
  intro m' _
  rw [pScal_mul]
  exact ⟨fun h => smul_right_injective _ hs0 h, fun h => by rw [h]⟩
lemma coeff_hk_pScal_mul_of_not (s : ℕ) (ξ : HeckeAlg) (M' : Mat2)
    (h : ¬ ∃ M : Mat2, M' = (s : ℤ) • M) : (hk (pScal s) * ξ).coeff M' = 0 := by
  rw [hk, MonoidAlgebra.of_apply]
  exact MonoidAlgebra.single_mul_apply_of_not_exists_mul _ _ (by
    rintro ⟨d, hd⟩; exact h ⟨d, by rw [hd, pScal_mul]⟩)
lemma support_hk_pScal_mul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) :
    (hk (pScal s) * ξ).coeff.support = ξ.coeff.support.image (fun M => (s : ℤ) • M) := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  ext M'
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro h
    by_cases hex : ∃ M : Mat2, M' = (s : ℤ) • M
    · obtain ⟨M, rfl⟩ := hex
      exact ⟨M, by rwa [← coeff_hk_pScal_mul_smul s hs], rfl⟩
    · exact absurd (coeff_hk_pScal_mul_of_not s ξ M' hex) h
  · rintro ⟨M, hM, rfl⟩
    rwa [coeff_hk_pScal_mul_smul s hs]
lemma supportedDet_hk_pScal_mul (s m : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) (h : SupportedDet m ξ) :
    SupportedDet (s ^ 2 * m) (hk (pScal s) * ξ) := by
  intro M' hM'
  rw [support_hk_pScal_mul s hs, Finset.mem_image] at hM'
  obtain ⟨M, hM, rfl⟩ := hM'
  rw [Matrix.det_fin_two] at *
  have := h M hM
  rw [Matrix.det_fin_two] at this
  push_cast
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← this]; ring
lemma sum_support_hk_pScal_mul (s : ℕ) (hs : 1 ≤ s) (ξ : HeckeAlg) {α : Type*} [AddCommMonoid α]
    (f : Mat2 → ℚ → α) :
    ∑ M' ∈ (hk (pScal s) * ξ).coeff.support, f M' ((hk (pScal s) * ξ).coeff M') =
      ∑ M ∈ ξ.coeff.support, f ((s : ℤ) • M) (ξ.coeff M) := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [support_hk_pScal_mul s hs, Finset.sum_image (fun a _ b _ h => smul_right_injective _ hs0 h)]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [coeff_hk_pScal_mul_smul s hs]
end RamanujanPeterssonGeneral
end

namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset TrVN

lemma univ_PVec_one : (Finset.univ : Finset (PVec 1)) = {0} := by
  ext y
  exact iff_of_true (mem_univ _) (mem_singleton.mpr (Subsingleton.elim y 0))

lemma Kfull_one (M : Mat2) : ∑ y, Kfull 1 M y y = 1 := by
  rw [univ_PVec_one, sum_singleton]
  have h : rowAct 1 0 M = 0 := Subsingleton.elim _ _
  norm_num [Kfull, h]

lemma KB_one (f : FnB_bdtr 1) : f ∈ KB_bdtr 1 := by
  refine ⟨fun y hy => ?_, fun y => congrArg f (Subsingleton.elim _ _),
    fun y => congrArg f (Subsingleton.elim _ _)⟩
  exact (hy (by rw [Subsingleton.elim y (0 : PVec 1), addOrderOf_zero])).elim

lemma push_proj_one (M : Mat2) :
    pushB_bdtr 1 M (projB_bdtr 1 (Pi.single 0 1)) 0 = 1 := by
  rw [projB_of_mem_bdtr 1 (KB_one _)]
  have h : rowAct 1 0 M = 0 := Subsingleton.elim _ _
  simp [pushB_bdtr, h]
  exact Subsingleton.elim _ _

theorem bdryTr_one (w : ℕ) (hw : Even w) (s m : ℕ) (hm : 1 ≤ m) :
    bdryTr 1 w s m = (s : ℂ)^w * (ArithmeticFunction.sigma (w+1) m : ℂ) := by
  have hg : ∀ Q ∈ IndT 1 w, algActN 1 w (hk (pScal s) * heckeInfty m) Q ∈ IndT 1 w := by
    intro Q hQ
    rw [algActN_mul 1 w _ _ Q hQ.1]
    exact IndT_heckeInfty_bdtr 1 w hw m hm (Nat.coprime_one_right _)
      (IndT_pScal_bdtr 1 w hw s (Nat.coprime_one_right _) hQ)
  unfold bdryTr
  rw [trace_IndT_bdtr 1 w _ hg (fB_bdtr 1 w s m) (fun c hc => rhoB_g_iota_bdtr 1 w s m hc),
    univ_PVec_one, sum_singleton, ArithmeticFunction.sigma_apply]
  push_cast
  rw [← Nat.sum_div_divisors m (fun d => (d : ℂ) ^ (w+1)), Finset.mul_sum]
  simp only [fB_bdtr, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, push_proj_one, mul_one, sum_const, card_range, nsmul_eq_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul, mul_pow, pow_succ]
  ring

theorem trace_opV_one_scaled (w : ℕ) (hw : Even w) (hw0 : 0 < w) (s m : ℕ)
    (hs : 1 ≤ s) (hm : 1 ≤ m) :
    LinearMap.trace ℂ (VMod 1 w) (opV 1 w (hk (pScal s) * pzT m)) =
      (s : ℂ)^w * (-(∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace w t m : ℂ) * (hurwitz (4 * m - t ^ 2) : ℂ)) - (minDivSum (w+1) m : ℂ)) := by
  have hS := pzT_supported hm
  have hC : PropC m (pzT m) := by rw [pzT_of_pos hm]; exact pzElem_propC m hm
  have hS' := supportedDet_hk_pScal_mul s m hs (pzT m) hS
  rw [trace_opV_eq 1 w hw hw0 m hm (Nat.coprime_one_right _) s hs (Nat.coprime_one_right _)
    (pzT m) hS (pzT_propA hm) (pzT_propB hm),
    trace_restrict_VN 1 Kfull_one w hw (s ^ 2 * m) (Nat.coprime_one_right _) _ hS',
    sum_support_hk_pScal_mul s hs (pzT m)
      (fun M' c => (c : ℂ) * (symTrace w M'.trace M'.det : ℂ)), bdryTr_one w hw s m hm]
  have key : ∑ M ∈ (pzT m).coeff.support, ((pzT m).coeff M : ℂ) *
        (symTrace w ((s : ℤ) • M).trace ((s : ℤ) • M).det : ℂ) =
      (s : ℂ) ^ w * ∑ M ∈ (pzT m).coeff.support, ((pzT m).coeff M : ℂ) *
        (symTrace w M.trace m : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hd : ((s : ℤ) • M).det = ((s : ℤ) ^ 2 * m : ℤ) := by
      rw [Matrix.det_smul, hS M hM]; simp
    have ht : ((s : ℤ) • M).trace = (s : ℤ) * M.trace := by rw [Matrix.trace_smul, smul_eq_mul]
    rw [hd, ht, symTrace_mul_sq]
    push_cast
    ring
  have hc := congrArg (fun x : ℚ => (x : ℂ))
    (RamanujanPeterssonGeneral.class_sum_trace w hw m hm (pzT m) hS hC)
  have hE := congrArg (fun x : ℚ => (x : ℂ))
    (RamanujanPeterssonGeneral.sum_symTrace_hurwitzExt_sub w hw m hm)
  push_cast at hc hE
  simp only [mul_sub, Finset.sum_sub_distrib] at hE
  rw [key, hc]
  linear_combination (-(s : ℂ)^w) * hE

lemma trace_opV_one (w : ℕ) (hw : Even w) (hw0 : 0 < w) (m : ℕ) (hm : 1 ≤ m) :
    LinearMap.trace ℂ (VMod 1 w) (opV 1 w (pzT m)) =
      -(∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace w t m : ℂ) * (hurwitz (4 * m - t ^ 2) : ℂ)) - (minDivSum (w+1) m : ℂ) := by
  have h := trace_opV_one_scaled w hw hw0 1 m le_rfl hm
  have h1 : pScal 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pScal]
  rw [h1, hk_one, one_mul, Nat.cast_one, one_pow, one_mul] at h
  exact h

end RamanujanPeterssonGeneral
end

section

namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset

theorem trace_heckeSeq_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (w : ℕ) (hw : Even w) (hw0 : 0 < w) (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.trace ℂ (VMod 1 w)
      (heckeSeq (opV 1 w (pzT p)) (opV 1 w (Dalg p w)) p ((w : ℤ) + 2) n) =
      -(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace w t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ)) - 2 := by
  have hp : p.Prime := Fact.out
  have hpN : ¬ p ∣ 1 := hp.not_dvd_one
  have hES := trace_opV_one w hw hw0 (p ^ n) (Nat.one_le_pow _ _ hp.pos)
  have hA4 : LinearMap.trace ℂ (VMod 1 w)
      (heckeSeq (opV 1 w (pzT p)) (opV 1 w (Dalg p w)) p ((w : ℤ) + 2) n) =
      LinearMap.trace ℂ (VMod 1 w) (opV 1 w (pzT (p^n))) -
        if 2 ≤ n then (p : ℂ) ^ (w+1) *
          LinearMap.trace ℂ (VMod 1 w) (opV 1 w (pzT (p^(n-2)))) else 0 := by
    by_cases h2 : 2 ≤ n
    · have hq : 1 ≤ p ^ (n-2) := Nat.one_le_pow _ _ hp.pos
      rw [ite_eq_left h2, heckeSeq_opV 1 w hw p hpN n h2, map_sub, map_smul, smul_eq_mul,
        trace_opV_one_scaled w hw hw0 p _ hp.pos hq, trace_opV_one w hw hw0 _ hq, pow_succ]
      ring
    · have : n = 1 := by omega
      subst n
      rw [ite_eq_right h2, sub_zero, heckeSeq, pow_one]
  have hD3a := RamanujanPeterssonGeneral.minDivSum_prime_pow (w+1) p hp n hn
  have hD3b := congrArg (fun x : ℚ => (x : ℂ))
    (RamanujanPeterssonGeneral.sum_symTrace_hurwitz_div w p hp hp5 n hn)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hD3b
  have hsplit : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace w t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace w t (p ^ n) : ℂ) * (hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) -
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), (symTrace w t (p ^ n) : ℂ) *
        ((if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0 : ℚ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold hurwitzP
    push_cast
    rw [← mul_sub]
  rw [hsplit, hD3b]
  push_cast at hES
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2]
    push_cast
    have hES' := trace_opV_one w hw hw0 (p ^ (n - 2)) (Nat.one_le_pow _ _ hp.pos)
    push_cast at hES'
    rw [ite_eq_left h2] at hA4
    rw [ite_eq_left h2] at hD3a
    have hD3a' : (minDivSum (w+1) (p ^ n) : ℂ) - (p : ℂ) ^ (w+1) * minDivSum (w+1) (p ^ (n - 2)) = 2 := by
      exact_mod_cast hD3a
    rw [hA4, hES, hES']
    linear_combination (-1) * hD3a'
  · rw [ite_eq_right h2] at hA4 ⊢
    rw [Rat.cast_zero]
    rw [ite_eq_right h2] at hD3a
    have hD3a' : (minDivSum (w+1) (p ^ n) : ℂ) = 2 := by
      have : (minDivSum (w+1) (p ^ n) : ℤ) = 2 := by simpa using hD3a
      exact_mod_cast this
    rw [sub_zero] at hA4
    rw [hA4, hES]
    linear_combination (-1) * hD3a'

end RamanujanPeterssonGeneral
end
end

-- RTLinear. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section
namespace RamanujanPeterssonGeneral
def hsScalar (q t d : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => t
  | (n + 2) => t * hsScalar q t d (n + 1) - q * d * hsScalar q t d n
theorem hsScalar_eq_pow_add_pow (q t d α β : ℂ) (h1 : α + β = t) (h2 : α * β = q * d) (n : ℕ) :
    hsScalar q t d n = α ^ n + β ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hsScalar]; norm_num
  | one => simp [hsScalar, h1]
  | more n ih1 ih2 =>
    rw [hsScalar, ih1, ih2, ← h1, ← h2]; ring
theorem exists_roots (q t d : ℂ) : ∃ y : ℂ × ℂ, y.1 + y.2 = t ∧ y.1 * y.2 = q * d := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4 * (q * d))
  refine ⟨((t + s) / 2, (t - s) / 2), by ring, ?_⟩
  simp only
  linear_combination (1 / 4 : ℂ) * hs
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem heckeSeq_intertwine (φ : V →ₗ[ℂ] W) (T D : V →ₗ[ℂ] V) (T' D' : W →ₗ[ℂ] W) (p : ℕ) (k : ℤ)
    (hT : φ ∘ₗ T = T' ∘ₗ φ) (hD : φ ∘ₗ D = D' ∘ₗ φ) (n : ℕ) :
    φ ∘ₗ heckeSeq T D p k n = heckeSeq T' D' p k n ∘ₗ φ := by
  induction n using Nat.twoStepInduction with
  | zero => ext x; simp [heckeSeq]
  | one => simpa [heckeSeq] using hT
  | more n ih1 ih2 =>
    rw [heckeSeq, heckeSeq]
    ext x
    have a := congr($ih1 x)
    have b := congr($ih2 x)
    have c := congr($hT (heckeSeq T D p k (n + 1) x))
    have d := congr($hD (heckeSeq T D p k n x))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      map_smul] at a b c d ⊢
    rw [c, d, a, b]
theorem heckeSeq_scalar (c d : ℂ) (p : ℕ) (k : ℤ) (n : ℕ) :
    heckeSeq (c • (LinearMap.id : V →ₗ[ℂ] V)) (d • LinearMap.id) p k n
      = hsScalar ((p : ℂ) ^ (k - 1)) c d n • LinearMap.id := by
  induction n using Nat.twoStepInduction with
  | zero => simp [heckeSeq, hsScalar]
  | one => simp [heckeSeq, hsScalar]
  | more n ih1 ih2 =>
    rw [heckeSeq, ih1, ih2, hsScalar]
    ext x
    simp [mul_smul, sub_smul]
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open Module Submodule
section aux
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem span_le_comap_of_eigen (T : V →ₗ[ℂ] V) {v : V} {c : ℂ} (h : T v = c • v) :
    span ℂ {v} ≤ (span ℂ {v}).comap T := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  rw [mem_comap, map_smul, h, smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_span_singleton_self v))
theorem commute_mapQ {N : Submodule ℂ V} {T D : V →ₗ[ℂ] V} (hc : Commute T D)
    (hT : N ≤ N.comap T) (hD : N ≤ N.comap D) :
    Commute (N.mapQ N T hT) (N.mapQ N D hD) := by
  have : ∀ x : V, (N.mapQ N T hT * N.mapQ N D hD) (N.mkQ x) = (N.mapQ N D hD * N.mapQ N T hT) (N.mkQ x) := by
    intro x
    have := DFunLike.congr_fun hc.eq x
    simp only [Module.End.mul_apply, mapQ_apply, mkQ_apply] at this ⊢
    rw [this]
  exact LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    exact this x
theorem exists_common_eigenvector [FiniteDimensional ℂ V] [Nontrivial V] (T D : V →ₗ[ℂ] V)
    (hc : Commute T D) : ∃ w : V, w ≠ 0 ∧ ∃ t d : ℂ, T w = t • w ∧ D w = d • w := by
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue T
  let E := Module.End.eigenspace T t
  have hE : ∀ x ∈ E, D x ∈ E := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have := DFunLike.congr_fun hc.eq x
    simp only [Module.End.mul_apply] at this
    rw [this, hx, map_smul]
  haveI : Nontrivial E := ht.exists_hasEigenvector.elim fun w hw =>
    ⟨⟨w, hw.1⟩, 0, fun h => hw.2 (congrArg Subtype.val h)⟩
  obtain ⟨d, hd⟩ := Module.End.exists_eigenvalue (D.restrict hE)
  obtain ⟨w, hw⟩ := hd.exists_hasEigenvector
  refine ⟨(w : V), fun h => hw.2 (Subtype.ext h), t, d, Module.End.mem_eigenspace_iff.mp w.2, ?_⟩
  have := congrArg Subtype.val hw.apply_eq_smul
  simpa using this
end aux
variable (p : ℕ) (k : ℤ)
theorem trace_heckeSeq_split {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Tp D : V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0) (c d : ℂ) (hT : Tp v = c • v) (hD : D v = d • v)
    (n : ℕ) :
    LinearMap.trace ℂ V (heckeSeq Tp D p k n) =
      hsScalar ((p : ℂ) ^ (k - 1)) c d n +
        LinearMap.trace ℂ (V ⧸ span ℂ {v})
          (heckeSeq ((span ℂ {v}).mapQ _ Tp (span_le_comap_of_eigen Tp hT))
            ((span ℂ {v}).mapQ _ D (span_le_comap_of_eigen D hD)) p k n) := by
  set N := span ℂ {v} with hN
  have hT' := span_le_comap_of_eigen Tp hT
  have hD' := span_le_comap_of_eigen D hD
  have rT : ∀ x ∈ N, Tp x = c • x := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, hT, smul_comm]
  have rD : ∀ x ∈ N, D x = d • x := by
    intro x hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul, hD, smul_comm]
  have h1 : Tp ∘ₗ N.subtype = N.subtype ∘ₗ (c • LinearMap.id) := by
    ext x; simp [rT x x.2]
  have h2 : D ∘ₗ N.subtype = N.subtype ∘ₗ (d • LinearMap.id) := by
    ext x; simp [rD x x.2]
  have h3 : N.mkQ ∘ₗ Tp = N.mapQ N Tp hT' ∘ₗ N.mkQ := by ext x; simp
  have h4 : N.mkQ ∘ₗ D = N.mapQ N D hD' ∘ₗ N.mkQ := by ext x; simp
  have e1 := heckeSeq_intertwine N.subtype (c • LinearMap.id) (d • LinearMap.id) Tp D p k
    h1.symm h2.symm n
  have e2 := heckeSeq_intertwine N.mkQ Tp D (N.mapQ N Tp hT') (N.mapQ N D hD') p k h3 h4 n
  haveI : Nontrivial N := ⟨⟨⟨v, mem_span_singleton_self v⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hfr : finrank ℂ N = 1 := finrank_span_singleton hv
  rw [LinearMap.trace_eq_add_of_exact (R := ℂ) (i := N.subtype) (π := N.mkQ)
    N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    (fN := heckeSeq (c • LinearMap.id) (d • LinearMap.id) p k n)
    (fQ := heckeSeq (N.mapQ N Tp hT') (N.mapQ N D hD') p k n) e1.symm e2]
  congr 1
  rw [heckeSeq_scalar, map_smul, LinearMap.trace_id, hfr]
  simp
theorem exists_multiset_trace_aux : ∀ (m : ℕ) {V : Type _} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V], finrank ℂ V = m → ∀ (Tp D : V →ₗ[ℂ] V), Commute Tp D →
    ∃ M : Multiset (ℂ × ℂ), ∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) =
      (M.map fun x => hsScalar ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ _ _ hm Tp D hc
    rcases subsingleton_or_nontrivial V with hs | hnt
    · refine ⟨0, fun n => ?_⟩
      have : heckeSeq Tp D p k n = 0 := Subsingleton.elim _ _
      simp [this]
    · obtain ⟨w, hw, t, d, hT, hD⟩ := exists_common_eigenvector Tp D hc
      have hlt : finrank ℂ (V ⧸ span ℂ {w}) < m := by
        rw [← hm]
        have := Submodule.finrank_quotient_add_finrank (span ℂ {w}) (R := ℂ)
        have h1 : finrank ℂ (span ℂ {w}) = 1 := finrank_span_singleton hw
        omega
      obtain ⟨M, hM⟩ := ih _ hlt rfl
        ((span ℂ {w}).mapQ _ Tp (span_le_comap_of_eigen Tp hT))
        ((span ℂ {w}).mapQ _ D (span_le_comap_of_eigen D hD))
        (commute_mapQ hc _ _)
      refine ⟨(t, d) ::ₘ M, fun n => ?_⟩
      rw [trace_heckeSeq_split p k Tp D w hw t d hT hD n, hM n]
      simp
theorem exists_multiset_trace_heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Tp D : V →ₗ[ℂ] V) (hc : Commute Tp D) (p : ℕ) (k : ℤ) (c : ℂ)
    (v : V) (hv : v ≠ 0) (hTv : Tp v = c • v) (hDv : D v = v) :
    ∃ A : Multiset ℂ, (∀ n, LinearMap.trace ℂ V (heckeSeq Tp D p k n) = (A.map (· ^ n)).sum) ∧
      ∃ α β : ℂ, α + β = c ∧ α * β = (p : ℂ) ^ (k - 1) ∧ ({α, β} : Multiset ℂ) ≤ A := by
  have hD1 : D v = (1 : ℂ) • v := by rw [hDv, one_smul]
  set N := span ℂ {v} with hN
  obtain ⟨M, hM⟩ := exists_multiset_trace_aux p k (finrank ℂ (V ⧸ N)) (V := V ⧸ N) rfl
    (N.mapQ _ Tp (span_le_comap_of_eigen Tp hTv)) (N.mapQ _ D (span_le_comap_of_eigen D hD1))
    (commute_mapQ hc _ _)
  have hr : ∀ x : ℂ × ℂ, ∃ y : ℂ × ℂ, y.1 + y.2 = x.1 ∧ y.1 * y.2 = (p : ℂ) ^ (k - 1) * x.2 :=
    fun x => exists_roots _ x.1 x.2
  choose r hr1 hr2 using hr
  refine ⟨{(r (c, 1)).1, (r (c, 1)).2} +
    M.bind (fun x => ({(r x).1, (r x).2} : Multiset ℂ)), ?_, (r (c, 1)).1, (r (c, 1)).2,
    hr1 (c, 1), by simpa using hr2 (c, 1), Multiset.le_add_right _ _⟩
  intro n
  rw [trace_heckeSeq_split p k Tp D v hv c 1 hTv hD1 n, hM n,
    hsScalar_eq_pow_add_pow _ c 1 _ _ (hr1 (c, 1)) (hr2 (c, 1))]
  have key : (M.map fun x => hsScalar ((p : ℂ) ^ (k - 1)) x.1 x.2 n).sum =
      (M.map fun x => (r x).1 ^ n + (r x).2 ^ n).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun x _ =>
      hsScalar_eq_pow_add_pow _ x.1 x.2 _ _ (hr1 x) (hr2 x) n)
  rw [key]
  simp [Multiset.map_bind, Multiset.sum_bind]
  ring
end RamanujanPeterssonGeneral
end
end
