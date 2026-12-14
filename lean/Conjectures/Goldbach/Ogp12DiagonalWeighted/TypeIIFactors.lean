import Conjectures.Goldbach.Ogp12DiagonalWeighted.Vaughan
import Conjectures.Goldbach.Ogp12DiagonalWeighted.FormComposition

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction Matrix
open scoped Classical
noncomputable section

abbrev FormQuad :=
  Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ ×
  Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ

def IsPrimitiveForm (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Nat.gcd (M 0 0).natAbs (Nat.gcd (2 * (M 0 1).natAbs) (M 1 1).natAbs) = 1

def FormEquiv (M N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ U.transpose * M * U = N

lemma formEquiv_refl (M : Matrix (Fin 2) (Fin 2) ℤ) : FormEquiv M M :=
  ⟨1, Matrix.det_one, by simp⟩

lemma formEquiv_symm {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : FormEquiv M N) : FormEquiv N M := by
  obtain ⟨U, hU, rfl⟩ := h
  refine ⟨adj2 U, adj2_det hU, ?_⟩
  have h1 : (adj2 U).transpose * (U.transpose * M * U) * adj2 U =
      (U * adj2 U).transpose * M * (U * adj2 U) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, self_mul_adj2 hU, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma formEquiv_trans {L M N : Matrix (Fin 2) (Fin 2) ℤ}
    (h1 : FormEquiv L M) (h2 : FormEquiv M N) : FormEquiv L N := by
  obtain ⟨U, hU, rfl⟩ := h1
  obtain ⟨V, hV, rfl⟩ := h2
  refine ⟨U * V, by rw [Matrix.det_mul, hU, hV, mul_one], ?_⟩
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

lemma dvd_quad_of_dvd_coeffs {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.transpose = M)
    {g : ℤ} (h0 : g ∣ M 0 0) (h1 : g ∣ 2 * M 0 1) (h2 : g ∣ M 1 1) (z : Fin 2 → ℤ) :
    g ∣ quadForm M z := by
  rw [quadForm_expand M hM]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left h0 _) ?_) (dvd_mul_of_dvd_left h2 _)
  rw [mul_assoc (2 * M 0 1)]
  exact dvd_mul_of_dvd_left h1 _

lemma dvd_bilin_two_of_dvd_coeffs {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.transpose = M)
    {g : ℤ} (h0 : g ∣ M 0 0) (h1 : g ∣ 2 * M 0 1) (h2 : g ∣ M 1 1) (x y : Fin 2 → ℤ) :
    g ∣ 2 * dotProduct x (M.mulVec y) := by
  have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hM
  have heq : 2 * dotProduct x (M.mulVec y) =
      M 0 0 * (2 * x 0 * y 0) + (2 * M 0 1) * (x 0 * y 1 + x 1 * y 0) +
      M 1 1 * (2 * x 1 * y 1) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, h10]
    ring
  rw [heq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _))
    (dvd_mul_of_dvd_left h2 _)

lemma isPrimitiveForm_of_congr {M U : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M.transpose = M) (hU : U.det = 1) (hp : IsPrimitiveForm M) :
    IsPrimitiveForm (U.transpose * M * U) := by
  set N := U.transpose * M * U
  have hN : N.transpose = N := by
    simp only [N, Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
  have hM_eq : (adj2 U).transpose * N * adj2 U = M := by
    have h1 : (adj2 U).transpose * (U.transpose * M * U) * adj2 U =
        (U * adj2 U).transpose * M * (U * adj2 U) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, self_mul_adj2 hU, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  set g : ℕ := Nat.gcd (N 0 0).natAbs (Nat.gcd (2 * (N 0 1).natAbs) (N 1 1).natAbs)
  have hg0 : (g : ℤ) ∣ N 0 0 :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg1 : (g : ℤ) ∣ 2 * N 0 1 := by
    have h : g ∣ 2 * (N 0 1).natAbs :=
      (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have h' : (g : ℤ) ∣ (2 * (N 0 1).natAbs : ℕ) := Int.natCast_dvd_natCast.mpr h
    rw [Nat.cast_mul, Nat.cast_ofNat] at h'
    rcases Int.natAbs_eq (N 0 1) with he | he
    · rw [he]; exact h'
    · rw [he, mul_neg]; exact dvd_neg.mpr h'
  have hg2 : (g : ℤ) ∣ N 1 1 :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hM0 : (g : ℤ) ∣ M 0 0 := by
    have he : M 0 0 = quadForm N ((adj2 U).mulVec ![1, 0]) := by
      rw [← quadForm_congr, hM_eq]
      simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
    rw [he]
    exact dvd_quad_of_dvd_coeffs hN hg0 hg1 hg2 _
  have hM2 : (g : ℤ) ∣ M 1 1 := by
    have he : M 1 1 = quadForm N ((adj2 U).mulVec ![0, 1]) := by
      rw [← quadForm_congr, hM_eq]
      simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
    rw [he]
    exact dvd_quad_of_dvd_coeffs hN hg0 hg1 hg2 _
  have hM1 : (g : ℤ) ∣ 2 * M 0 1 := by
    have he : 2 * M 0 1 = 2 * dotProduct ((adj2 U).mulVec ![1, 0])
        (N.mulVec ((adj2 U).mulVec ![0, 1])) := by
      have hdot : dotProduct ((adj2 U).mulVec ![1, 0]) (N.mulVec ((adj2 U).mulVec ![0, 1])) =
          dotProduct ![1, 0] (((adj2 U).transpose * N * adj2 U).mulVec ![0, 1]) := by
        calc
          dotProduct ((adj2 U).mulVec ![1, 0]) (N.mulVec ((adj2 U).mulVec ![0, 1]))
            = dotProduct ![1, 0] ((adj2 U).transpose.mulVec (N.mulVec ((adj2 U).mulVec ![0, 1]))) :=
              (dot_mulVec_transpose (adj2 U) ![1, 0] _).symm
          _ = dotProduct ![1, 0] (((adj2 U).transpose * N * adj2 U).mulVec ![0, 1]) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hdot, hM_eq]
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [he]
    exact dvd_bilin_two_of_dvd_coeffs hN hg0 hg1 hg2 _ _
  have hg_dvd : g ∣ Nat.gcd (M 0 0).natAbs (Nat.gcd (2 * (M 0 1).natAbs) (M 1 1).natAbs) := by
    refine Nat.dvd_gcd (Int.natCast_dvd.mp hM0) (Nat.dvd_gcd ?_ (Int.natCast_dvd.mp hM2))
    have h1 := Int.natCast_dvd.mp hM1
    rwa [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h1
  rw [hp] at hg_dvd
  exact Nat.dvd_one.mp hg_dvd

lemma isPrimitiveForm_of_coprime_det {a b : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M.transpose = M) (hdet : M.det = (a : ℤ) * b)
    (hodd : Odd (M 0 0).natAbs) (hcop : (M 0 0).natAbs.Coprime (a * b)) :
    IsPrimitiveForm M := by
  set g := Nat.gcd (M 0 0).natAbs (Nat.gcd (2 * (M 0 1).natAbs) (M 1 1).natAbs)
  have hg0 : g ∣ (M 0 0).natAbs := Nat.gcd_dvd_left _ _
  have hg1 : g ∣ 2 * (M 0 1).natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hg2 : g ∣ (M 1 1).natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hgodd : Odd g := hodd.of_dvd_nat hg0
  have hg_cop2 : g.Coprime 2 := by
    rw [Nat.coprime_comm]
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => ?_
    have h1 := Nat.odd_iff.mp hgodd
    omega
  have hg01 : g ∣ (M 0 1).natAbs := hg_cop2.dvd_of_dvd_mul_left hg1
  have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hM
  have hdet' : M 0 0 * M 1 1 - M 0 1 ^ 2 = (a : ℤ) * b := by
    rw [Matrix.det_fin_two, h10] at hdet
    linear_combination hdet
  have hgab : (g : ℤ) ∣ (a : ℤ) * b := by
    rw [← hdet']
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hg0) _)
      (dvd_pow (Int.natCast_dvd.mpr hg01) (by decide : 2 ≠ 0))
  have hgab' : g ∣ a * b := by exact_mod_cast hgab
  exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hg0 hgab')

def primReducedForms (a b : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  (reducedForms a b).filter IsPrimitiveForm

def formClassRep (a b : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if h : ((primReducedForms a b).filter fun R => FormEquiv R M).Nonempty
  then h.choose else 0

def canonicalForms (a b : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  (primReducedForms a b).image (formClassRep a b)

lemma formClassRep_congr (a b : ℕ) {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : FormEquiv M N) :
    formClassRep a b M = formClassRep a b N := by
  have hf : (primReducedForms a b).filter (fun R => FormEquiv R M) =
      (primReducedForms a b).filter (fun R => FormEquiv R N) := by
    ext R
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h1 => formEquiv_trans h1 h,
      fun h1 => formEquiv_trans h1 (formEquiv_symm h)⟩
  unfold formClassRep
  rw [hf]

lemma formClassRep_mem_and_equiv {a b : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ primReducedForms a b) :
    formClassRep a b M ∈ primReducedForms a b ∧ FormEquiv (formClassRep a b M) M := by
  have hne : ((primReducedForms a b).filter fun R => FormEquiv R M).Nonempty :=
    ⟨M, mem_filter.mpr ⟨hM, formEquiv_refl M⟩⟩
  have hc := hne.choose_spec
  rw [mem_filter] at hc
  simpa [formClassRep, dif_pos hne] using hc

lemma canonicalForms_subset (a b : ℕ) : canonicalForms a b ⊆ primReducedForms a b := by
  intro A hA
  obtain ⟨M, hM, rfl⟩ := mem_image.mp hA
  exact (formClassRep_mem_and_equiv hM).1

lemma canonicalForms_unique {a b : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A ∈ canonicalForms a b) (hB : B ∈ canonicalForms a b) (he : FormEquiv A B) :
    A = B := by
  obtain ⟨M, hM, rfl⟩ := mem_image.mp hA
  obtain ⟨N, hN, rfl⟩ := mem_image.mp hB
  have h1 := (formClassRep_mem_and_equiv hM).2
  have h2 := (formClassRep_mem_and_equiv hN).2
  exact formClassRep_congr a b (formEquiv_trans (formEquiv_symm h1) (formEquiv_trans he h2))

lemma exists_canonical_equiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.transpose = M) (hdet : M.det = (a : ℤ) * b)
    (hpos : 0 < M 0 0) (hp : IsPrimitiveForm M) :
    ∃ A ∈ canonicalForms a b, FormEquiv A M := by
  obtain ⟨U, hU, hR⟩ := exists_reduced_equiv (by exact_mod_cast ha) (by exact_mod_cast hb)
    M hM hdet hpos
  have hprim : IsPrimitiveForm (U.transpose * M * U) := isPrimitiveForm_of_congr hM hU hp
  have hmem : U.transpose * M * U ∈ primReducedForms a b :=
    mem_filter.mpr ⟨(mem_reducedForms ha hb).mpr hR, hprim⟩
  refine ⟨formClassRep a b (U.transpose * M * U), mem_image.mpr ⟨_, hmem, rfl⟩, ?_⟩
  exact formEquiv_trans (formClassRep_mem_and_equiv hmem).2 (formEquiv_symm ⟨U, hU, rfl⟩)

def autForm (A : Matrix (Fin 2) (Fin 2) ℤ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  (matBox (2 * A 1 1)).filter fun U => U.det = 1 ∧ U.transpose * A * U = A

lemma mem_autForm {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {U : Matrix (Fin 2) (Fin 2) ℤ} :
    U ∈ autForm A ↔ U.det = 1 ∧ U.transpose * A * U = A := by
  rw [autForm, mem_filter, and_iff_right_iff_imp]
  rintro ⟨_, hU⟩
  have hA11 : 0 ≤ A 1 1 := le_trans hA.pos.le hA.le_diag
  have hcol (j : Fin 2) : quadForm A (fun i => U i j) = A j j := by
    have h := congrFun (congrFun hU j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h
    simp only [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
    linarith
  have hbd (i j : Fin 2) : -(2 * A 1 1) ≤ U i j ∧ U i j ≤ 2 * A 1 1 := by
    have h1 := isReduced_sq_le hA (fun k => U k j)
    rw [hcol j] at h1
    have hAjj : A j j ≤ A 1 1 := by fin_cases j <;> [exact hA.le_diag; exact le_rfl]
    have h2 : (U i j) ^ 2 ≤ (U 0 j) ^ 2 + (U 1 j) ^ 2 := by
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (U 0 j), sq_nonneg (U 1 j)]
    constructor <;> nlinarith
  exact mem_matBox (hbd 0 0) (hbd 0 1) (hbd 1 0) (hbd 1 1)

lemma one_mem_autForm {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A) :
    (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ autForm A :=
  (mem_autForm hA).mpr ⟨Matrix.det_one, by simp⟩

lemma autForm_card_pos {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A) :
    0 < (autForm A).card :=
  Finset.card_pos.mpr ⟨1, one_mem_autForm hA⟩

lemma autForm_mul {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {U V : Matrix (Fin 2) (Fin 2) ℤ} (hU : U ∈ autForm A) (hV : V ∈ autForm A) :
    U * V ∈ autForm A := by
  obtain ⟨hUd, hUa⟩ := (mem_autForm hA).mp hU
  obtain ⟨hVd, hVa⟩ := (mem_autForm hA).mp hV
  refine (mem_autForm hA).mpr ⟨by rw [Matrix.det_mul, hUd, hVd, mul_one], ?_⟩
  calc
    (U * V).transpose * A * (U * V) = V.transpose * (U.transpose * A * U) * V := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hUa, hVa]

lemma autForm_pow {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : U ∈ autForm A) (k : ℕ) :
    U ^ k ∈ autForm A := by
  induction k with
  | zero => simpa using one_mem_autForm hA
  | succ k ih => rw [pow_succ]; exact autForm_mul hA ih hU

lemma autForm_free {a b : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : U ∈ autForm A) {z : Fin 2 → ℤ}
    (hz : z ≠ 0) (hfix : U.mulVec z = z) : U = 1 := by
  obtain ⟨hdet, _⟩ := (mem_autForm hA).mp hU
  have h0 : (U 0 0 - 1) * z 0 + U 0 1 * z 1 = 0 := by
    have := congrFun hfix 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  have h1 : U 1 0 * z 0 + (U 1 1 - 1) * z 1 = 0 := by
    have := congrFun hfix 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  have htr : U 0 0 + U 1 1 = 2 := by
    have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
      rw [Matrix.det_fin_two] at hdet; exact hdet
    have he0 : ((U 0 0 - 1) * (U 1 1 - 1) - U 0 1 * U 1 0) * z 0 = 0 := by
      linear_combination (U 1 1 - 1) * h0 - U 0 1 * h1
    have he1 : ((U 0 0 - 1) * (U 1 1 - 1) - U 0 1 * U 1 0) * z 1 = 0 := by
      linear_combination -U 1 0 * h0 + (U 0 0 - 1) * h1
    have hnz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hz
      ext i; fin_cases i <;> [exact h.1; exact h.2]
    have hdet0 : (U 0 0 - 1) * (U 1 1 - 1) - U 0 1 * U 1 0 = 0 := by
      rcases hnz with h | h
      · exact (mul_eq_zero.mp he0).resolve_right h
      · exact (mul_eq_zero.mp he1).resolve_right h
    linarith
  let N : Matrix (Fin 2) (Fin 2) ℤ := U - 1
  have hNsq : N * N = 0 := by
    have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
      rw [Matrix.det_fin_two] at hdet; exact hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination U 0 0 * htr - hdet'
    · linear_combination U 0 1 * htr
    · linear_combination U 1 0 * htr
    · linear_combination U 1 1 * htr - hdet'
  have hpow (k : ℕ) : U ^ k = 1 + (k : ℤ) • N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hUeq : U = 1 + N := by simp [N]
      rw [pow_succ, ih, hUeq]
      calc
        (1 + (k : ℤ) • N) * (1 + N) = 1 + (k : ℤ) • N + N + (k : ℤ) • (N * N) := by
          simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, add_assoc]
        _ = 1 + ((k + 1 : ℕ) : ℤ) • N := by
          rw [hNsq, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
  have hN0 : N = 0 := by
    by_contra hne
    have hex : ∃ i j : Fin 2, N i j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (Matrix.ext fun i j => h i j)
    obtain ⟨i, j, hij⟩ := hex
    set B : ℤ := 2 * A 1 1
    have hB : 0 ≤ B := by dsimp [B]; linarith [hA.pos, hA.le_diag]
    let k : ℕ := (B + 2).toNat
    have hk : (k : ℤ) = B + 2 := Int.toNat_of_nonneg (by omega)
    have hmem := autForm_pow hA hU k
    have hbox : U ^ k ∈ matBox B := (mem_filter.mp hmem).1
    rw [matBox, mem_image] at hbox
    obtain ⟨x, hx, hxe⟩ := hbox
    have hentry : -B ≤ (U ^ k) i j ∧ (U ^ k) i j ≤ B := by
      rw [← hxe]
      simp only [mem_product, mem_Icc] at hx
      fin_cases i <;> fin_cases j <;> simp [mat2]
      · exact hx.1.1
      · exact hx.1.2
      · exact hx.2.1
      · exact hx.2.2
    rw [hpow k] at hentry
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hk] at hentry
    have h1ij : -1 ≤ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ∧ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    have h1 : 1 ≤ |N i j| := Int.one_le_abs hij
    rcases le_or_gt 0 (N i j) with hpos | hneg
    · have h2 : 1 ≤ N i j := by omega
      nlinarith
    · have h2 : N i j ≤ -1 := by omega
      nlinarith
  exact sub_eq_zero.mp hN0

def canonicalQuadruples (a b : ℕ) : Finset FormQuad :=
  (reducedQuadruples a b).filter fun Q => Q.1 ∈ canonicalForms a b ∧ Q.2.1 ∈ canonicalForms a b

lemma mem_canonicalQuadruples {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {Q : FormQuad} :
    Q ∈ canonicalQuadruples a b ↔
      Q.1 ∈ canonicalForms a b ∧ Q.2.1 ∈ canonicalForms a b ∧
      IsReduced a b Q.1 ∧ IsReduced a b Q.2.1 ∧ IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2 := by
  rw [canonicalQuadruples, mem_filter, mem_reducedQuadruples ha hb]
  tauto

def radForm (M : Matrix (Fin 2) (Fin 2) ℤ) (z : ℤ × ℤ) : ℕ := (quadForm M (vec2 z)).toNat

def projForm (C : Matrix (Fin 2) (Fin 2) ℤ) (w z : ℤ × ℤ) : ℤ :=
  dotProduct (vec2 z) (C.mulVec (vec2 w))

def orthForm (H : Matrix (Fin 2) (Fin 2) ℤ) (w z : ℤ × ℤ) : ℤ :=
  dotProduct (vec2 z) ((JMat * H).mulVec (vec2 w))

def vecToPair (z : Fin 2 → ℤ) : ℤ × ℤ := (z 0, z 1)

lemma vec2_vecToPair (z : Fin 2 → ℤ) : vec2 (vecToPair z) = z := by
  ext i; fin_cases i <;> rfl

lemma vecToPair_vec2 (z : ℤ × ℤ) : vecToPair (vec2 z) = z := rfl

lemma radForm_int {a b : ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsReduced a b M) (z : ℤ × ℤ) :
    (radForm M z : ℤ) = quadForm M (vec2 z) :=
  Int.toNat_of_nonneg (isReduced_nonneg hM (vec2 z))

lemma mulVec_eq_first_col (U : Matrix (Fin 2) (Fin 2) ℤ) :
    U.mulVec ![1, 0] = ![U 0 0, U 1 0] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma exists_sl2_first_col {z : Fin 2 → ℤ} (hprim : Int.gcd (z 0) (z 1) = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ U.mulVec ![1, 0] = z := by
  have hbez := Int.gcd_eq_gcd_ab (z 0) (z 1)
  rw [hprim, Nat.cast_one] at hbez
  refine ⟨!![z 0, -Int.gcdB (z 0) (z 1); z 1, Int.gcdA (z 0) (z 1)], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp; linarith
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

lemma gcd_of_dot_pair {C H : Matrix (Fin 2) (Fin 2) ℤ} {z w : Fin 2 → ℤ}
    (hprim : Int.gcd (dotProduct z (C.mulVec w)) (dotProduct z ((JMat * H).mulVec w)) = 1) :
    Int.gcd (z 0) (z 1) = 1 ∧ Int.gcd (w 0) (w 1) = 1 := by
  constructor
  · set g := Int.gcd (z 0) (z 1)
    have hg0 : (g : ℤ) ∣ z 0 := Int.gcd_dvd_left _ _
    have hg1 : (g : ℤ) ∣ z 1 := Int.gcd_dvd_right _ _
    have hd1 : (g : ℤ) ∣ dotProduct z (C.mulVec w) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left hg0 _) (dvd_mul_of_dvd_left hg1 _)
    have hd2 : (g : ℤ) ∣ dotProduct z ((JMat * H).mulVec w) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left hg0 _) (dvd_mul_of_dvd_left hg1 _)
    have hd : g ∣ Int.gcd (dotProduct z (C.mulVec w)) (dotProduct z ((JMat * H).mulVec w)) :=
      Int.dvd_gcd hd1 hd2
    rw [hprim] at hd
    exact Nat.dvd_one.mp hd
  · set g := Int.gcd (w 0) (w 1)
    have hg0 : (g : ℤ) ∣ w 0 := Int.gcd_dvd_left _ _
    have hg1 : (g : ℤ) ∣ w 1 := Int.gcd_dvd_right _ _
    have hmv (M : Matrix (Fin 2) (Fin 2) ℤ) (i : Fin 2) : (g : ℤ) ∣ M.mulVec w i := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_right hg0 _) (dvd_mul_of_dvd_right hg1 _)
    have hd1 : (g : ℤ) ∣ dotProduct z (C.mulVec w) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_right (hmv C 0) _) (dvd_mul_of_dvd_right (hmv C 1) _)
    have hd2 : (g : ℤ) ∣ dotProduct z ((JMat * H).mulVec w) := by
      simp only [dotProduct, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_right (hmv (JMat * H) 0) _)
        (dvd_mul_of_dvd_right (hmv (JMat * H) 1) _)
    have hd : g ∣ Int.gcd (dotProduct z (C.mulVec w)) (dotProduct z ((JMat * H).mulVec w)) :=
      Int.dvd_gcd hd1 hd2
    rw [hprim] at hd
    exact Nat.dvd_one.mp hd

private lemma dot_JH_congr {U V H : Matrix (Fin 2) (Fin 2) ℤ} (hU : U.det = 1) (x y : Fin 2 → ℤ) :
    dotProduct x ((JMat * (adj2 U * H * V)).mulVec y) =
      dotProduct (U.mulVec x) ((JMat * H).mulVec (V.mulVec y)) := by
  have h1 : (JMat * (adj2 U * H * V)).mulVec y = (JMat * adj2 U * H).mulVec (V.mulVec y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1]
  have hmul : U.transpose * ((adj2 U).transpose * JMat * adj2 U * H) = JMat * adj2 U * H := by
    have hU' : U.transpose * (adj2 U).transpose = 1 := by
      rw [← Matrix.transpose_mul, adj2_mul_self hU, Matrix.transpose_one]
    calc
      U.transpose * ((adj2 U).transpose * JMat * adj2 U * H)
        = (U.transpose * (adj2 U).transpose) * (JMat * adj2 U * H) := by simp only [Matrix.mul_assoc]
      _ = JMat * adj2 U * H := by rw [hU', Matrix.one_mul]
  calc
    dotProduct x ((JMat * adj2 U * H).mulVec (V.mulVec y))
      = dotProduct x ((U.transpose * ((adj2 U).transpose * JMat * adj2 U * H)).mulVec (V.mulVec y)) := by
        rw [hmul]
    _ = dotProduct (U.mulVec x) (((adj2 U).transpose * JMat * adj2 U * H).mulVec (V.mulVec y)) := by
        rw [← Matrix.mulVec_mulVec, dot_mulVec_transpose]
    _ = dotProduct (U.mulVec x) ((JMat * H).mulVec (V.mulVec y)) := by
        rw [transpose_mul_J_mul (adj2_det hU)]

lemma exists_equiv_to_raw {a b m d : ℕ} {u v r s : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hm : 0 < m) (hd : 0 < d) (hu : 0 < u) (hv : v ≠ 0)
    (hprim : Int.gcd u v = 1) (hcop : (m * d).Coprime (a * b))
    (hbez : u * s - v * r = 1) (hrep : (a : ℤ) * u ^ 2 + b * v ^ 2 = m * d)
    {A B H C : Matrix (Fin 2) (Fin 2) ℤ} {z w : Fin 2 → ℤ}
    (hQ : IsFormQuadruple a b A B H C)
    (hAz : quadForm A z = m) (hBw : quadForm B w = d)
    (hCu : dotProduct z (C.mulVec w) = u) (hHv : dotProduct z ((JMat * H).mulVec w) = v) :
    let t := (a : ℤ) * u * r + b * v * s
    let l := (a : ℤ) * r ^ 2 + b * s ^ 2
    let A₀ : Matrix (Fin 2) (Fin 2) ℤ := !![(m : ℤ), t; t, (d : ℤ) * l]
    let B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![(d : ℤ), -t; -t, (m : ℤ) * l]
    let H₀ : Matrix (Fin 2) (Fin 2) ℤ := !![(d : ℤ) * s, -t * s - a * r; -v, (m : ℤ) * s]
    let C₀ : Matrix (Fin 2) (Fin 2) ℤ := !![u, -(m : ℤ) * r; (d : ℤ) * r, b * s - t * r]
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ,
      U.det = 1 ∧ V.det = 1 ∧
      U.mulVec ![1, 0] = z ∧ V.mulVec ![1, 0] = w ∧
      U.transpose * A * U = A₀ ∧ V.transpose * B * V = B₀ ∧
      adj2 U * H * V = H₀ ∧ U.transpose * C * V = C₀ := by
  intro t l A₀ B₀ H₀ C₀
  have hzw := gcd_of_dot_pair (hCu.symm ▸ hHv.symm ▸ hprim)
  obtain ⟨U₁, hU₁d, hU₁z⟩ := exists_sl2_first_col hzw.1
  obtain ⟨V₁, hV₁d, hV₁w⟩ := exists_sl2_first_col hzw.2
  have hQ₁ := quadruple_equiv hQ hU₁d hV₁d
  set A₁ := U₁.transpose * A * U₁
  set B₁ := V₁.transpose * B * V₁
  set H₁ := adj2 U₁ * H * V₁
  set C₁ := U₁.transpose * C * V₁
  have hA₁00 : A₁ 0 0 = m := by
    have h0 : A₁ 0 0 = quadForm A₁ ![1, 0] := by simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
    rw [h0, quadForm_congr, hU₁z, hAz]
  have hB₁00 : B₁ 0 0 = d := by
    have h0 : B₁ 0 0 = quadForm B₁ ![1, 0] := by simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two]
    rw [h0, quadForm_congr, hV₁w, hBw]
  have hC₁00 : C₁ 0 0 = u := by
    have : dotProduct ![1, 0] (C₁.mulVec ![1, 0]) = dotProduct (U₁.mulVec ![1, 0]) (C.mulVec (V₁.mulVec ![1, 0])) := by
      dsimp [C₁]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, ← Matrix.mulVec_mulVec]
    rw [hU₁z, hV₁w, hCu] at this
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using this
  have hH₁10 : H₁ 1 0 = -v := by
    have := dot_JH_congr (H := H) (V := V₁) hU₁d ![1, 0] ![1, 0]
    rw [hU₁z, hV₁w, hHv] at this
    have h' : -H₁ 1 0 = v := by
      simpa [H₁, JMat, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two] using this
    linarith
  have hA₁01_mod : (m : ℤ) ∣ t - A₁ 0 1 := by
    have hint := congrFun (congrFun hQ₁.intertwine 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hC₁00, hA₁00,
      hH₁10] at hint
    have hraw := (raw_factorization (a := a) (b := b) (m := m) (d := d) hbez hrep).1.intertwine
    have hint0 := congrFun (congrFun hraw 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] at hint0
    have hmul : (m : ℤ) ∣ (t - A₁ 0 1) * v := by
      refine ⟨(d : ℤ) * s - H₁ 0 0, ?_⟩
      dsimp [t] at hint0 ⊢
      linear_combination hint0 - hint
    have hcop_mv : Int.gcd (m : ℤ) v = 1 := by
      set g := Int.gcd (m : ℤ) v
      have hgm : (g : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left _ _
      have hgv : (g : ℤ) ∣ v := Int.gcd_dvd_right _ _
      have hgau : (g : ℤ) ∣ (a : ℤ) * u ^ 2 := by
        have : (a : ℤ) * u ^ 2 = (m : ℤ) * d - b * v ^ 2 := by linarith
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left hgm _) (dvd_mul_of_dvd_right (dvd_pow hgv (by decide : 2 ≠ 0)) _)
      have hg_cop_a : g.Coprime a :=
        ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hcop).1).1).coprime_dvd_left
          (Int.natCast_dvd_natCast.mp hgm)
      have hgu2 : g ∣ u.natAbs ^ 2 := by
        have h' : g ∣ a * u.natAbs ^ 2 := by
          have := Int.natCast_dvd.mp hgau
          rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at this
        exact hg_cop_a.dvd_of_dvd_mul_left h'
      have hgu : (g.gcd u.natAbs) = g := by
        -- if prime p | g then p | u^2 so p | u and p | v, contradicting gcd(u, v) = 1
        by_contra hne
        have : ∃ p, p.Prime ∧ p ∣ g := by
          by_cases hg1 : g = 1
          · exact absurd (by simp [hg1]) hne
          · exact Nat.exists_prime_and_dvd hg1
        obtain ⟨p, hp, hpg⟩ := this
        have hpu : p ∣ u.natAbs := hp.dvd_of_dvd_pow (hpg.trans hgu2)
        have hpv : p ∣ v.natAbs := hpg.trans (Int.natCast_dvd.mp hgv)
        have hp1 : p ∣ Int.gcd u v := by
          rw [Int.gcd_eq_natAbs]; exact Nat.dvd_gcd hpu hpv
        rw [hprim] at hp1
        exact hp.ne_one (Nat.dvd_one.mp hp1)
      have hgu' : g ∣ u.natAbs := hgu ▸ Nat.gcd_dvd_right g u.natAbs
      have hg1 : g ∣ Int.gcd u v := by
        rw [Int.gcd_eq_natAbs]; exact Nat.dvd_gcd hgu' (Int.natCast_dvd.mp hgv)
      rw [hprim] at hg1
      exact Nat.dvd_one.mp hg1
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcop_mv).dvd_of_dvd_mul_right hmul
  obtain ⟨k, hk⟩ := hA₁01_mod
  let Tk : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
  have hTkd : Tk.det = 1 := by rw [Matrix.det_fin_two]; simp [Tk]
  let U := U₁ * Tk
  have hUd : U.det = 1 := by rw [Matrix.det_mul, hU₁d, hTkd, mul_one]
  have hUz : U.mulVec ![1, 0] = z := by
    dsimp [U]; rw [← Matrix.mulVec_mulVec]
    have : Tk.mulVec ![1, 0] = ![1, 0] := by ext i; fin_cases i <;> simp [Tk, mulVec, dotProduct, Fin.sum_univ_two]
    rw [this, hU₁z]
  have hUA : U.transpose * A * U = A₀ := by
    have heq : U.transpose * A * U = Tk.transpose * A₁ * Tk := by
      simp only [U, A₁, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [heq]
    have hA₁10 : A₁ 1 0 = A₁ 0 1 := congrArg (fun N => N 0 1) hQ₁.symA
    have h00 : (Tk.transpose * A₁ * Tk) 0 0 = m := by
      simp [Tk, Matrix.mul_apply, Fin.sum_univ_two, hA₁00]
    have h01 : (Tk.transpose * A₁ * Tk) 0 1 = t := by
      simp [Tk, Matrix.mul_apply, Fin.sum_univ_two, hA₁00]
      linarith
    have h10 : (Tk.transpose * A₁ * Tk) 1 0 = t := by
      simp [Tk, Matrix.mul_apply, Fin.sum_univ_two, hA₁00, hA₁10]
      linarith
    have hdet' : (Tk.transpose * A₁ * Tk).det = (a : ℤ) * b := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hTkd, hQ₁.detA]; ring
    have hdet0 : (m : ℤ) * ((d : ℤ) * l) - t ^ 2 = (a : ℤ) * b := by
      dsimp [t, l]; linear_combination -l * hrep + (a : ℤ) * b * (u * s - v * r + 1) * hbez
    have h11 : (Tk.transpose * A₁ * Tk) 1 1 = (d : ℤ) * l := by
      rw [Matrix.det_fin_two, h00, h01, h10] at hdet'
      have hm0 : (m : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hm0
      linear_combination hdet' - hdet0
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, h00, h01, h10, h11]
  -- Now set H₂, C₂ with U and V₁
  have hQ₂ := quadruple_equiv hQ hUd hV₁d
  set H₂ := adj2 U * H * V₁
  set C₂ := U.transpose * C * V₁
  have hC₂00 : C₂ 0 0 = u := by
    have : dotProduct ![1, 0] (C₂.mulVec ![1, 0]) = dotProduct (U.mulVec ![1, 0]) (C.mulVec (V₁.mulVec ![1, 0])) := by
      dsimp [C₂]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hUz, hV₁w, hCu] at this
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using this
  have hH₂10 : H₂ 1 0 = -v := by
    have := dot_JH_congr (H := H) (V := V₁) hUd ![1, 0] ![1, 0]
    rw [hUz, hV₁w, hHv] at this
    have h' : -H₂ 1 0 = v := by
      simpa [H₂, JMat, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two] using this
    linarith
  have hH₂00 : H₂ 0 0 = (d : ℤ) * s := by
    have hint := congrFun (congrFun hQ₂.intertwine 0) 0
    rw [hUA] at hint
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hC₂00, hH₂10,
      A₀] at hint
    have hm0 : (m : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hm0
    dsimp [t] at hint ⊢
    linear_combination -hint + s * hrep - (a : ℤ) * u * hbez
  obtain ⟨hH₂C₂, hdetC₂, _, _⟩ := quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQ₂
  have hC₂10 : C₂ 1 0 = (d : ℤ) * r := by
    have hH₂C₂' : H₂.transpose * C₂ = B₁ := hH₂C₂
    have h00 := congrFun (congrFun hH₂C₂' 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h00
    rw [hH₂00, hH₂10, hC₂00, hB₁00] at h00
    apply mul_left_cancel₀ hv
    linear_combination -h00 + (d : ℤ) * hbez
  have hB₁01_mod : (d : ℤ) ∣ -t - B₁ 0 1 := by
    have hH₂C₂' : H₂.transpose * C₂ = B₁ := hH₂C₂
    have h01 := congrFun (congrFun hH₂C₂' 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h01
    rw [hH₂00, hH₂10] at h01
    rw [Matrix.det_fin_two, hC₂00, hC₂10] at hdetC₂
    have hmul : (d : ℤ) ∣ u * (-t - B₁ 0 1) := by
      refine ⟨-(m : ℤ) * r - C₂ 0 1, ?_⟩
      dsimp [t]
      linear_combination -r * hrep - (b : ℤ) * v * hbez + u * h01 + v * hdetC₂ -
        (d : ℤ) * C₂ 0 1 * hbez
    have hcop_du : Int.gcd (d : ℤ) u = 1 := by
      set g := Int.gcd (d : ℤ) u
      have hgd : (g : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_left _ _
      have hgu : (g : ℤ) ∣ u := Int.gcd_dvd_right _ _
      have hgbv : (g : ℤ) ∣ (b : ℤ) * v ^ 2 := by
        have : (b : ℤ) * v ^ 2 = (m : ℤ) * d - a * u ^ 2 := by linarith
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right hgd _) (dvd_mul_of_dvd_right (dvd_pow hgu (by decide : 2 ≠ 0)) _)
      have hg_cop_b : g.Coprime b :=
        ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hcop).2).2).coprime_dvd_left
          (Int.natCast_dvd_natCast.mp hgd)
      have hgv2 : g ∣ v.natAbs ^ 2 := by
        have h' : g ∣ b * v.natAbs ^ 2 := by
          have := Int.natCast_dvd.mp hgbv
          rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at this
        exact hg_cop_b.dvd_of_dvd_mul_left h'
      by_contra hg1
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
      have hpv : p ∣ v.natAbs := hp.dvd_of_dvd_pow (hpg.trans hgv2)
      have hpu : p ∣ u.natAbs := hpg.trans (Int.natCast_dvd.mp hgu)
      have hp1 : p ∣ Int.gcd u v := by
        rw [Int.gcd_eq_natAbs]; exact Nat.dvd_gcd hpu hpv
      rw [hprim] at hp1
      exact hp.ne_one (Nat.dvd_one.mp hp1)
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcop_du).dvd_of_dvd_mul_left hmul
  obtain ⟨j, hj⟩ := hB₁01_mod
  let Tj : Matrix (Fin 2) (Fin 2) ℤ := !![1, j; 0, 1]
  have hTjd : Tj.det = 1 := by rw [Matrix.det_fin_two]; simp [Tj]
  let V := V₁ * Tj
  have hVd : V.det = 1 := by rw [Matrix.det_mul, hV₁d, hTjd, mul_one]
  have hVw : V.mulVec ![1, 0] = w := by
    dsimp [V]; rw [← Matrix.mulVec_mulVec]
    have : Tj.mulVec ![1, 0] = ![1, 0] := by ext i; fin_cases i <;> simp [Tj, mulVec, dotProduct, Fin.sum_univ_two]
    rw [this, hV₁w]
  have hVB : V.transpose * B * V = B₀ := by
    have heq : V.transpose * B * V = Tj.transpose * B₁ * Tj := by
      simp only [V, B₁, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [heq]
    have hB₁10 : B₁ 1 0 = B₁ 0 1 := congrArg (fun N => N 0 1) hQ₁.symB
    have h00 : (Tj.transpose * B₁ * Tj) 0 0 = d := by
      simp [Tj, Matrix.mul_apply, Fin.sum_univ_two, hB₁00]
    have h01 : (Tj.transpose * B₁ * Tj) 0 1 = -t := by
      simp [Tj, Matrix.mul_apply, Fin.sum_univ_two, hB₁00]
      linarith
    have h10 : (Tj.transpose * B₁ * Tj) 1 0 = -t := by
      simp [Tj, Matrix.mul_apply, Fin.sum_univ_two, hB₁00, hB₁10]
      linarith
    obtain ⟨_, _, hdetB₁, _⟩ := quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hab) hQ₁
    have hdet' : (Tj.transpose * B₁ * Tj).det = (a : ℤ) * b := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hTjd, hdetB₁]; ring
    have hdet0 : (d : ℤ) * ((m : ℤ) * l) - (-t) ^ 2 = (a : ℤ) * b := by
      dsimp [t, l]; linear_combination -l * hrep + (a : ℤ) * b * (u * s - v * r + 1) * hbez
    have h11 : (Tj.transpose * B₁ * Tj) 1 1 = (m : ℤ) * l := by
      rw [Matrix.det_fin_two, h00, h01, h10] at hdet'
      have hd0 : (d : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hd0
      linear_combination hdet' - hdet0
    ext i j'; fin_cases i <;> fin_cases j' <;> simp [B₀, h00, h01, h10, h11]
  have hQ₃ := quadruple_equiv hQ hUd hVd
  set H₃ := adj2 U * H * V
  set C₃ := U.transpose * C * V
  obtain ⟨hH₃C₃, hdetC₃, _, _⟩ := quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQ₃
  have hH₃_eq : H₃ = H₂ * Tj := by simp only [H₃, H₂, V, Matrix.mul_assoc]
  have hC₃_eq : C₃ = C₂ * Tj := by simp only [C₃, C₂, V, Matrix.mul_assoc]
  have hC₃00 : C₃ 0 0 = u := by simp [hC₃_eq, Tj, Matrix.mul_apply, Fin.sum_univ_two, hC₂00]
  have hC₃10 : C₃ 1 0 = (d : ℤ) * r := by simp [hC₃_eq, Tj, Matrix.mul_apply, Fin.sum_univ_two, hC₂10]
  have hH₃00 : H₃ 0 0 = (d : ℤ) * s := by simp [hH₃_eq, Tj, Matrix.mul_apply, Fin.sum_univ_two, hH₂00]
  have hH₃10 : H₃ 1 0 = -v := by simp [hH₃_eq, Tj, Matrix.mul_apply, Fin.sum_univ_two, hH₂10]
  have hC₃01 : C₃ 0 1 = -(m : ℤ) * r := by
    have hH₃C₃' : H₃.transpose * C₃ = B₀ := by rw [hH₃C₃, hVB]
    have h01 := congrFun (congrFun hH₃C₃' 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h01
    rw [hH₃00, hH₃10] at h01
    have hB₀01 : B₀ 0 1 = -t := rfl
    rw [hB₀01] at h01
    rw [Matrix.det_fin_two, hC₃00, hC₃10] at hdetC₃
    have hd0 : (d : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hd0
    dsimp [t] at h01 ⊢
    linear_combination u * h01 + v * hdetC₃ - r * hrep - (b : ℤ) * v * hbez -
      (d : ℤ) * C₃ 0 1 * hbez
  have hC₃11 : C₃ 1 1 = (b : ℤ) * s - t * r := by
    rw [Matrix.det_fin_two, hC₃00, hC₃10, hC₃01] at hdetC₃
    have hu0 : u ≠ 0 := by omega
    apply mul_left_cancel₀ hu0
    dsimp [t]
    linear_combination hdetC₃ + r ^ 2 * hrep - (b : ℤ) * (1 - v * r) * hbez
  have hC₃_final : C₃ = C₀ := by
    ext i j'; fin_cases i <;> fin_cases j' <;> simp [C₀, hC₃00, hC₃01, hC₃10, hC₃11]
  have hH₃_final : H₃ = H₀ := by
    have hint₃ := hQ₃.intertwine
    rw [hUA, hC₃_final] at hint₃
    have hint₀ := (raw_factorization (a := a) (b := b) (m := m) (d := d) hbez hrep).1.intertwine
    have hprod : A₀ * (H₃ - H₀) = 0 := by
      rw [Matrix.mul_sub, ← hint₃, ← hint₀, sub_self]
    have hmul : adj2 A₀ * (A₀ * (H₃ - H₀)) = 0 := by rw [hprod, Matrix.mul_zero]
    have hdetA₀ : A₀.det = (a : ℤ) * b :=
      (raw_factorization (a := a) (b := b) (m := m) (d := d) hbez hrep).1.detA
    have hadj : adj2 A₀ * A₀ = ((a : ℤ) * b) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [Matrix.det_fin_two] at hdetA₀
      ext i j'; fin_cases i <;> fin_cases j' <;>
        simp [adj2, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdetA₀
      · ring
      · ring
      · linear_combination hdetA₀
    rw [← Matrix.mul_assoc, hadj, Matrix.smul_mul, Matrix.one_mul] at hmul
    have hab0 : (a : ℤ) * b ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hzero : H₃ - H₀ = 0 := by
      ext i j'
      have := congrFun (congrFun hmul i) j'
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hab0
    exact sub_eq_zero.mp hzero
  exact ⟨U, V, hUd, hVd, hUz, hVw, hUA, hVB, hH₃_final, hC₃_final⟩

lemma small_factor {X : ℝ} (hx : 1 ≤ X) {m d : ℕ} (hm : largeCut X < m)
    (hn : m * d ≤ ⌊X⌋₊) : (d : ℝ) < X ^ (3 / 8 : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hm' : X ^ (5 / 8 : ℝ) < (m : ℝ) := (Nat.floor_lt (by positivity)).mp hm
  have hn' : (m : ℝ) * d ≤ X := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hx0.le)
  by_contra! hd
  have he : X ^ (5 / 8 : ℝ) * X ^ (3 / 8 : ℝ) = X := by
    rw [← Real.rpow_add hx0, show (5 / 8 + 3 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact (mul_lt_mul_of_pos_right hm' (by positivity : 0 < X ^ (3 / 8 : ℝ))).not_ge
    ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)).trans (hn'.trans_eq he.symm))

lemma primitive_of_split {a b : ℕ} {t : ℕ × ℤ} {m d : ℕ} (hp : t.1.Prime) (hm : Squarefree m)
    (hd : 0 < d) (hsmall : d < t.1) (hn : normSq a b t = m * d) : t.1.Coprime t.2.natAbs := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hv
  have hdiv : t.1 ^ 2 ∣ m * d := by
    rw [← hn, normSq_eq]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_refl _) a)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv 2) b)
  have hcop := (Nat.coprime_of_lt_prime hd.ne' hsmall hp).pow_left 2
  exact Nat.squarefree_iff_prime_squarefree.mp hm t.1 hp (by
    rw [← sq]; exact hcop.dvd_of_dvd_mul_right hdiv)

def active (a b : ℕ) (X θ : ℝ) (t : ℕ × ℤ) : Finset ℕ :=
  (normSq a b t).divisors.filter fun m =>
    largeCut X < m ∧ Squarefree m ∧ smallCut X θ < normSq a b t / m

def indices (a b : ℕ) (X θ : ℝ) (q c : ℕ) : Finset (Σ _ : ℕ × ℤ, ℕ) :=
  (primitivePairs a b X q c).sigma (active a b X θ)

def quadPairs (a b : ℕ) (Q : FormQuad) (X θ : ℝ) (q c : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (((formBall Q.1 ⌊X⌋₊).image vecToPair) ×ˢ ((formBall Q.2.1 ⌊X⌋₊).image vecToPair)).filter fun p =>
    Odd (radForm Q.1 p.1) ∧ (radForm Q.1 p.1).Coprime (a * b) ∧ Squarefree (radForm Q.1 p.1) ∧
    Odd (radForm Q.2.1 p.2) ∧ (radForm Q.2.1 p.2).Coprime (a * b) ∧
    largeCut X < radForm Q.1 p.1 ∧ smallCut X θ < radForm Q.2.1 p.2 ∧
    radForm Q.1 p.1 * radForm Q.2.1 p.2 ≤ ⌊X⌋₊ ∧
    radForm Q.1 p.1 * radForm Q.2.1 p.2 % q = c % q ∧
    (projForm Q.2.2.2 p.2 p.1).toNat.Prime ∧
    X ^ (3 / 8 : ℝ) < ((projForm Q.2.2.2 p.2 p.1).toNat : ℝ)

lemma mem_quadPairs {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    {X θ : ℝ} {q c : ℕ} {p : (ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ quadPairs a b Q X θ q c ↔
      Odd (radForm Q.1 p.1) ∧ (radForm Q.1 p.1).Coprime (a * b) ∧ Squarefree (radForm Q.1 p.1) ∧
      Odd (radForm Q.2.1 p.2) ∧ (radForm Q.2.1 p.2).Coprime (a * b) ∧
      largeCut X < radForm Q.1 p.1 ∧ smallCut X θ < radForm Q.2.1 p.2 ∧
      radForm Q.1 p.1 * radForm Q.2.1 p.2 ≤ ⌊X⌋₊ ∧
      radForm Q.1 p.1 * radForm Q.2.1 p.2 % q = c % q ∧
      (projForm Q.2.2.2 p.2 p.1).toNat.Prime ∧
      X ^ (3 / 8 : ℝ) < ((projForm Q.2.2.2 p.2 p.1).toNat : ℝ) := by
  rw [quadPairs, mem_filter, mem_product, and_iff_right_iff_imp]
  rintro ⟨_, _, _, _, _, hm, hd, hle, _, _, _⟩
  have hm0 : 0 < radForm Q.1 p.1 := by omega
  have hd0 : 0 < radForm Q.2.1 p.2 := by omega
  constructor
  · rw [mem_image]
    refine ⟨vec2 p.1, (mem_formBall hA).mpr ?_, rfl⟩
    rw [← radForm_int hA]
    exact_mod_cast (Nat.le_mul_of_pos_right _ hd0).trans hle
  · rw [mem_image]
    refine ⟨vec2 p.2, (mem_formBall hB).mpr ?_, rfl⟩
    rw [← radForm_int hB]
    exact_mod_cast (Nat.le_mul_of_pos_left _ hm0).trans hle

def indexOfQ (Q : FormQuad) (p : (ℤ × ℤ) × (ℤ × ℤ)) : Σ _ : ℕ × ℤ, ℕ :=
  ⟨((projForm Q.2.2.2 p.2 p.1).toNat, orthForm Q.2.2.1 p.2 p.1), radForm Q.1 p.1⟩

lemma indexOfQ_norm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : Q ∈ canonicalQuadruples a b)
    {X θ : ℝ} {q c : ℕ} {p : (ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ quadPairs a b Q X θ q c) :
    normSq a b (indexOfQ Q p).1 = radForm Q.1 p.1 * radForm Q.2.1 p.2 := by
  obtain ⟨_, _, hA, hB, hQuad⟩ := (mem_canonicalQuadruples ha hb).mp hQ
  obtain ⟨_, _, _, _, _, _, _, _, _, hpr, _⟩ := (mem_quadPairs hA hB).mp hp
  have hpos : 0 < projForm Q.2.2.2 p.2 p.1 := by
    have := hpr.pos; omega
  have hid := (quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQuad).2.2.2 (vec2 p.1) (vec2 p.2) 0 1 |>.2.1
  apply Int.natCast_inj.mp
  rw [normSq_eq, Nat.cast_mul, radForm_int hA, radForm_int hB, hid]
  simp only [indexOfQ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]
  have hcast : ((projForm Q.2.2.2 p.2 p.1).toNat : ℤ) = projForm Q.2.2.2 p.2 p.1 :=
    Int.toNat_of_nonneg hpos.le
  rw [hcast]
  rfl

lemma indexOfQ_mem {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : Q ∈ canonicalQuadruples a b)
    {X θ : ℝ} (hx : 1 ≤ X) {q c : ℕ} {p : (ℤ × ℤ) × (ℤ × ℤ)}
    (hp : p ∈ quadPairs a b Q X θ q c) :
    indexOfQ Q p ∈ indices a b X θ q c := by
  obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
  obtain ⟨hom, hcm, hsf, hod, hcd, hbig, hsm, hle, hmod, hpr, hgt⟩ := (mem_quadPairs hA hB).mp hp
  have he := indexOfQ_norm ha hb hab hQ hp
  have hm0 : 0 < radForm Q.1 p.1 := by omega
  have hd0 : 0 < radForm Q.2.1 p.2 := by omega
  have hpair : (indexOfQ Q p).1 ∈ pairs a b X q c := by
    rw [mem_pairs]
    have hu_le : (indexOfQ Q p).1.1 ≤ ⌊X⌋₊ := by
      have h1 : (indexOfQ Q p).1.1 ≤ normSq a b (indexOfQ Q p).1 := by
        rw [normSq_eq]
        have h2 : (indexOfQ Q p).1.1 ≤ (indexOfQ Q p).1.1 ^ 2 := Nat.le_self_pow (by decide) _
        nlinarith [ha]
      exact h1.trans (he.trans_le hle)
    have hv_le : (indexOfQ Q p).1.2.natAbs ≤ ⌊X⌋₊ := by
      have h1 : (indexOfQ Q p).1.2.natAbs ≤ normSq a b (indexOfQ Q p).1 := by
        rw [normSq_eq]
        have : (indexOfQ Q p).1.2.natAbs ≤ (indexOfQ Q p).1.2.natAbs ^ 2 := Nat.le_self_pow (by decide) _
        nlinarith [hb]
      exact h1.trans (he.trans_le hle)
    have hv_bd : -(⌊X⌋₊ : ℤ) ≤ (indexOfQ Q p).1.2 ∧ (indexOfQ Q p).1.2 ≤ ⌊X⌋₊ := by
      rcases Int.natAbs_eq (indexOfQ Q p).1.2 with h | h <;> omega
    exact ⟨hpr.pos, hu_le, hv_bd.1, hv_bd.2, he.trans_le hle, by rw [he]; exact hmod⟩
  have hret : (indexOfQ Q p).1 ∈ retained a b X q c :=
    mem_filter.mpr ⟨hpair, hpr, hgt⟩
  have hl : radForm Q.2.1 p.2 < (indexOfQ Q p).1.1 :=
    Nat.cast_lt.mp ((small_factor hx hbig hle).trans hgt)
  have hprim : (indexOfQ Q p).1 ∈ primitivePairs a b X q c :=
    mem_filter.mpr ⟨hret, primitive_of_split hpr hsf hd0 hl he,
      by rw [he]; exact hom.mul hod, by rw [he]; exact hcm.mul_left hcd⟩
  refine mem_sigma.mpr ⟨hprim, mem_filter.mpr ⟨?_, hbig, hsf, ?_⟩⟩
  · rw [he]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos hm0 hd0).ne'⟩
  · change smallCut X θ < normSq a b (indexOfQ Q p).1 / radForm Q.1 p.1
    rw [he, Nat.mul_div_cancel_left _ hm0]
    exact hsm

def allQuadPairs (a b : ℕ) (X θ : ℝ) (q c : ℕ) : Finset (Σ _ : FormQuad, (ℤ × ℤ) × (ℤ × ℤ)) :=
  (canonicalQuadruples a b).sigma fun Q => quadPairs a b Q X θ q c

def indexWeight (a b : ℕ) (X θ : ℝ) (i : Σ _ : ℕ × ℤ, ℕ) : ℝ :=
  Real.log i.1.1 * ((moebius i.2 : ℝ) * beta (smallCut X θ) (normSq a b i.1 / i.2))

def bilinearQ (a b : ℕ) (Q : FormQuad) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ p ∈ quadPairs a b Q X θ q c,
    Real.log (projForm Q.2.2.2 p.2 p.1).toNat *
      ((moebius (radForm Q.1 p.1) : ℝ) * beta (smallCut X θ) (radForm Q.2.1 p.2))

lemma secondSum_eq_indices (a b : ℕ) (X θ : ℝ) (q c : ℕ) :
    secondSum a b X θ q c = ∑ i ∈ indices a b X θ q c, indexWeight a b X θ i := by
  rw [secondSum, indices, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [typeII, mul_sum]
  symm
  refine sum_subset (s₁ := active a b X θ t) ?_ ?_
  · intro m hm
    obtain ⟨hd, hl, _⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hd, hl⟩
  · intro m hm hnot
    obtain ⟨hd, hl⟩ := mem_filter.mp hm
    by_cases hs : Squarefree m
    · have ht : normSq a b t / m ≤ smallCut X θ :=
        le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hd, hl, hs, h⟩)
      simp only [indexWeight, beta_zero ht, mul_zero]
    · simp [indexWeight, moebius_eq_zero_of_not_squarefree hs]

set_option maxHeartbeats 800000 in
lemma fiber_weight_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X θ : ℝ} {q c : ℕ} {i : Σ _ : ℕ × ℤ, ℕ} (hi : i ∈ indices a b X θ q c) :
    ∑ x ∈ (allQuadPairs a b X θ q c).filter (fun x => indexOfQ x.1 x.2 = i),
      (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) = 1 := by
  rcases i with ⟨t, m⟩
  obtain ⟨ht, hm_act⟩ := mem_sigma.mp hi
  obtain ⟨hret, hprim_uv, hodd_n, hcop_n⟩ := mem_filter.mp ht
  obtain ⟨hpair, hu_pr, hu_gt⟩ := mem_filter.mp hret
  obtain ⟨_, _, _, _, hn_le, hn_mod⟩ := mem_pairs.mp hpair
  obtain ⟨hm_dvd, hbig, hsf, hsm⟩ := mem_filter.mp hm_act
  set d := normSq a b t / m
  have hmd_eq : m * d = normSq a b t := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm_dvd)
  have hm0 : 0 < m := Nat.pos_of_mem_divisors hm_dvd
  have hn0 : 0 < normSq a b t := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm_dvd).2
  have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hm_dvd)) hm0
  have hodd_md : Odd (m * d) := hmd_eq.symm ▸ hodd_n
  have hcop_md : (m * d).Coprime (a * b) := hmd_eq.symm ▸ hcop_n
  have hodd_m : Odd m := (Nat.odd_mul.mp hodd_md).1
  have hodd_d : Odd d := (Nat.odd_mul.mp hodd_md).2
  have hcop_m : m.Coprime (a * b) := (Nat.coprime_mul_iff_left.mp hcop_md).1
  have hcop_d : d.Coprime (a * b) := (Nat.coprime_mul_iff_left.mp hcop_md).2
  have hprim_int : Int.gcd (t.1 : ℤ) t.2 = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact hprim_uv
  have hv_ne : t.2 ≠ 0 := by
    intro hz
    rw [hz, Int.gcd_zero_right, Int.natAbs_natCast] at hprim_int
    exact hu_pr.ne_one hprim_int
  have hrep : (a : ℤ) * (t.1 : ℤ) ^ 2 + b * t.2 ^ 2 = (m : ℤ) * d := by
    have := congrArg (Nat.cast (R := ℤ)) hmd_eq.symm
    rw [normSq_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Int.natAbs_sq, Nat.cast_mul] at this
    exact this
  have hbez0 := Int.gcd_eq_gcd_ab (t.1 : ℤ) t.2
  rw [hprim_int, Nat.cast_one] at hbez0
  set r : ℤ := -Int.gcdB (t.1 : ℤ) t.2
  set s : ℤ := Int.gcdA (t.1 : ℤ) t.2
  have hbez : (t.1 : ℤ) * s - t.2 * r = 1 := by dsimp [r, s]; linarith
  obtain ⟨hQ₀, hA₀m, hB₀d, hC₀u, hH₀v⟩ := raw_factorization (a := a) (b := b) (m := m) (d := d) hbez hrep
  set tt := (a : ℤ) * t.1 * r + b * t.2 * s
  set ll := (a : ℤ) * r ^ 2 + b * s ^ 2
  set A₀ : Matrix (Fin 2) (Fin 2) ℤ := !![(m : ℤ), tt; tt, (d : ℤ) * ll]
  set B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![(d : ℤ), -tt; -tt, (m : ℤ) * ll]
  set H₀ : Matrix (Fin 2) (Fin 2) ℤ := !![(d : ℤ) * s, -tt * s - a * r; -t.2, (m : ℤ) * s]
  set C₀ : Matrix (Fin 2) (Fin 2) ℤ := !![(t.1 : ℤ), -(m : ℤ) * r; (d : ℤ) * r, b * s - tt * r]
  have hdetB₀ : B₀.det = (a : ℤ) * b := by
    have h := hQ₀.detA
    rw [Matrix.det_fin_two] at h ⊢
    dsimp [A₀, B₀] at h ⊢; linear_combination h
  have hprimA₀ : IsPrimitiveForm A₀ := isPrimitiveForm_of_coprime_det hQ₀.symA hQ₀.detA
    (by simpa [A₀] using hodd_m) (by simpa [A₀] using hcop_m)
  have hprimB₀ : IsPrimitiveForm B₀ := isPrimitiveForm_of_coprime_det hQ₀.symB hdetB₀
    (by simpa [B₀] using hodd_d) (by simpa [B₀] using hcop_d)
  obtain ⟨A, hA_can, U₀, hU₀d, hU₀A⟩ := exists_canonical_equiv ha hb hQ₀.symA hQ₀.detA
    (by simpa [A₀] using hm0) hprimA₀
  obtain ⟨B, hB_can, V₀, hV₀d, hV₀B⟩ := exists_canonical_equiv ha hb hQ₀.symB hdetB₀
    (by simpa [B₀] using hd0) hprimB₀
  have hA_red : IsReduced a b A := (mem_reducedForms ha hb).mp (mem_filter.mp (canonicalForms_subset a b hA_can)).1
  have hB_red : IsReduced a b B := (mem_reducedForms ha hb).mp (mem_filter.mp (canonicalForms_subset a b hB_can)).1
  -- Build base element (Q_base, p_base) in the fiber
  let U₀i := adj2 U₀
  let V₀i := adj2 V₀
  have hU₀id : U₀i.det = 1 := adj2_det hU₀d
  have hV₀id : V₀i.det = 1 := adj2_det hV₀d
  have hA_eq : U₀i.transpose * A₀ * U₀i = A := by
    rw [← hU₀A]
    have : U₀i.transpose * (U₀.transpose * A * U₀) * U₀i = (U₀ * U₀i).transpose * A * (U₀ * U₀i) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [this, self_mul_adj2 hU₀d, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hB_eq : V₀i.transpose * B₀ * V₀i = B := by
    rw [← hV₀B]
    have : V₀i.transpose * (V₀.transpose * B * V₀) * V₀i = (V₀ * V₀i).transpose * B * (V₀ * V₀i) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [this, self_mul_adj2 hV₀d, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  let H_base := adj2 U₀i * H₀ * V₀i
  let C_base := U₀i.transpose * C₀ * V₀i
  let Q_base : FormQuad := (A, B, H_base, C_base)
  let z_base : ℤ × ℤ := vecToPair (U₀.mulVec ![1, 0])
  let w_base : ℤ × ℤ := vecToPair (V₀.mulVec ![1, 0])
  have hQ_base_quad : IsFormQuadruple a b A B H_base C_base := by
    have := quadruple_equiv hQ₀ hU₀id hV₀id
    rwa [hA_eq, hB_eq] at this
  have hQ_base_mem : Q_base ∈ canonicalQuadruples a b :=
    (mem_canonicalQuadruples ha hb).mpr ⟨hA_can, hB_can, hA_red, hB_red, hQ_base_quad⟩
  have hU₀i_z : U₀i.mulVec (vec2 z_base) = ![1, 0] := by
    rw [vec2_vecToPair, Matrix.mulVec_mulVec, adj2_mul_self hU₀d, Matrix.one_mulVec]
  have hV₀i_w : V₀i.mulVec (vec2 w_base) = ![1, 0] := by
    rw [vec2_vecToPair, Matrix.mulVec_mulVec, adj2_mul_self hV₀d, Matrix.one_mulVec]
  have hz_norm : quadForm A (vec2 z_base) = m := by
    rw [← hA_eq, quadForm_congr, hU₀i_z, hA₀m]
  have hw_norm : quadForm B (vec2 w_base) = d := by
    rw [← hB_eq, quadForm_congr, hV₀i_w, hB₀d]
  have hrad_z : radForm A z_base = m := by rw [radForm, hz_norm]; exact Int.toNat_natCast m
  have hrad_w : radForm B w_base = d := by rw [radForm, hw_norm]; exact Int.toNat_natCast d
  have hproj_base : projForm C_base w_base z_base = t.1 := by
    dsimp [projForm, C_base]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, ← Matrix.mulVec_mulVec,
      hU₀i_z, hV₀i_w, hC₀u]
  have horth_base : orthForm H_base w_base z_base = t.2 := by
    dsimp [orthForm, H_base]
    rw [← Matrix.mul_assoc JMat (adj2 U₀i * H₀) V₀i, ← Matrix.mul_assoc JMat (adj2 U₀i) H₀,
      ← Matrix.mulVec_mulVec, hV₀i_w]
    have htmp : dotProduct (vec2 z_base) ((JMat * adj2 U₀i * H₀).mulVec ![1, 0]) =
        dotProduct (U₀i.mulVec (vec2 z_base)) (((adj2 U₀i).transpose * JMat * adj2 U₀i * H₀).mulVec ![1, 0]) := by
      rw [← dot_mulVec_transpose, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hmul : U₀i.transpose * (adj2 U₀i).transpose = 1 := by
        rw [← Matrix.transpose_mul, adj2_mul_self hU₀id, Matrix.transpose_one]
      rw [← Matrix.mul_assoc U₀i.transpose, hmul, Matrix.one_mul]
    rw [htmp, hU₀i_z, transpose_mul_J_mul (adj2_det hU₀id), hH₀v]
  -- Action of autForm A ×ˢ autForm B on (Q_base, (z_base, w_base))
  let act : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ →
      Σ _ : FormQuad, (ℤ × ℤ) × (ℤ × ℤ) := fun PR =>
    ⟨(A, B, adj2 PR.1 * H_base * PR.2, PR.1.transpose * C_base * PR.2),
      (vecToPair ((adj2 PR.1).mulVec (vec2 z_base)),
       vecToPair ((adj2 PR.2).mulVec (vec2 w_base)))⟩
  let F := (allQuadPairs a b X θ q c).filter fun x => indexOfQ x.1 x.2 = ⟨t, m⟩
  have hAcard_ne : ((autForm A).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (autForm_card_pos hA_red).ne'
  have hBcard_ne : ((autForm B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (autForm_card_pos hB_red).ne'
  have hsum_eq : ∑ x ∈ F, (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) =
      ∑ _PR ∈ autForm A ×ˢ autForm B, (1 / (((autForm A).card : ℝ) * ((autForm B).card : ℝ))) := by
    symm
    refine sum_bij (fun PR _ => act PR) ?_ ?_ ?_ ?_
    · intro PR hPR
      obtain ⟨hP, hR⟩ := mem_product.mp hPR
      obtain ⟨hPd, hPA⟩ := (mem_autForm hA_red).mp hP
      obtain ⟨hRd, hRB⟩ := (mem_autForm hB_red).mp hR
      have hQ_act : IsFormQuadruple a b A B (adj2 PR.1 * H_base * PR.2) (PR.1.transpose * C_base * PR.2) := by
        have := quadruple_equiv hQ_base_quad hPd hRd
        rwa [hPA, hRB] at this
      have hPz : PR.1.mulVec (vec2 (act PR).2.1) = vec2 z_base := by
        dsimp [act]; rw [vec2_vecToPair, Matrix.mulVec_mulVec, self_mul_adj2 hPd, Matrix.one_mulVec]
      have hRw : PR.2.mulVec (vec2 (act PR).2.2) = vec2 w_base := by
        dsimp [act]; rw [vec2_vecToPair, Matrix.mulVec_mulVec, self_mul_adj2 hRd, Matrix.one_mulVec]
      have hrad1 : radForm A (act PR).2.1 = m := by
        rw [radForm, ← hPA, quadForm_congr, hPz, hz_norm]; exact Int.toNat_natCast m
      have hrad2 : radForm B (act PR).2.2 = d := by
        rw [radForm, ← hRB, quadForm_congr, hRw, hw_norm]; exact Int.toNat_natCast d
      have hproj1 : projForm (PR.1.transpose * C_base * PR.2) (act PR).2.2 (act PR).2.1 = t.1 := by
        dsimp [projForm]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, ← Matrix.mulVec_mulVec,
          hPz, hRw]
        exact hproj_base
      have horth1 : orthForm (adj2 PR.1 * H_base * PR.2) (act PR).2.2 (act PR).2.1 = t.2 := by
        dsimp [orthForm]
        rw [← Matrix.mul_assoc JMat (adj2 PR.1 * H_base) PR.2, ← Matrix.mul_assoc JMat (adj2 PR.1) H_base,
          ← Matrix.mulVec_mulVec, hRw]
        have htmp : dotProduct (vec2 (act PR).2.1) ((JMat * adj2 PR.1 * H_base).mulVec (vec2 w_base)) =
            dotProduct (PR.1.mulVec (vec2 (act PR).2.1))
              (((adj2 PR.1).transpose * JMat * adj2 PR.1 * H_base).mulVec (vec2 w_base)) := by
          rw [← dot_mulVec_transpose, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
          have hmul : PR.1.transpose * (adj2 PR.1).transpose = 1 := by
            rw [← Matrix.transpose_mul, adj2_mul_self hPd, Matrix.transpose_one]
          rw [← Matrix.mul_assoc PR.1.transpose, hmul, Matrix.one_mul]
        rw [htmp, hPz, transpose_mul_J_mul (adj2_det hPd)]
        exact horth_base
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨(mem_canonicalQuadruples ha hb).mpr
        ⟨hA_can, hB_can, hA_red, hB_red, hQ_act⟩, (mem_quadPairs hA_red hB_red).mpr ?_⟩, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change Odd (radForm A (act PR).2.1); rwa [hrad1]
        · change (radForm A (act PR).2.1).Coprime (a * b); rwa [hrad1]
        · change Squarefree (radForm A (act PR).2.1); rwa [hrad1]
        · change Odd (radForm B (act PR).2.2); rwa [hrad2]
        · change (radForm B (act PR).2.2).Coprime (a * b); rwa [hrad2]
        · change largeCut X < radForm A (act PR).2.1; rwa [hrad1]
        · change smallCut X θ < radForm B (act PR).2.2; rwa [hrad2]
        · change radForm A (act PR).2.1 * radForm B (act PR).2.2 ≤ ⌊X⌋₊
          rw [hrad1, hrad2, hmd_eq]; exact hn_le
        · change radForm A (act PR).2.1 * radForm B (act PR).2.2 % q = c % q
          rw [hrad1, hrad2, hmd_eq]; exact hn_mod
        · change (projForm (PR.1.transpose * C_base * PR.2) (act PR).2.2 (act PR).2.1).toNat.Prime
          rw [hproj1, Int.toNat_natCast]; exact hu_pr
        · change X ^ (3 / 8 : ℝ) < ((projForm (PR.1.transpose * C_base * PR.2) (act PR).2.2 (act PR).2.1).toNat : ℝ)
          rw [hproj1, Int.toNat_natCast]; exact hu_gt
      · dsimp only [indexOfQ, act]
        exact Sigma.ext (Prod.ext (by rw [hproj1, Int.toNat_natCast]) horth1) (heq_of_eq hrad1)
    · intro PR₁ hPR₁ PR₂ hPR₂ heq
      obtain ⟨hP₁, hR₁⟩ := mem_product.mp hPR₁
      obtain ⟨hP₂, hR₂⟩ := mem_product.mp hPR₂
      obtain ⟨hP₁d, _⟩ := (mem_autForm hA_red).mp hP₁
      obtain ⟨hP₂d, _⟩ := (mem_autForm hA_red).mp hP₂
      obtain ⟨hR₁d, _⟩ := (mem_autForm hB_red).mp hR₁
      obtain ⟨hR₂d, _⟩ := (mem_autForm hB_red).mp hR₂
      have hp_eq : (act PR₁).2 = (act PR₂).2 := by
        have := congrArg Sigma.snd heq
        simpa using this
      have hz_eq : (adj2 PR₁.1).mulVec (vec2 z_base) = (adj2 PR₂.1).mulVec (vec2 z_base) := by
        have := congrArg (fun p => vec2 p.1) hp_eq
        simpa [act, vec2_vecToPair] using this
      have hw_eq : (adj2 PR₁.2).mulVec (vec2 w_base) = (adj2 PR₂.2).mulVec (vec2 w_base) := by
        have := congrArg (fun p => vec2 p.2) hp_eq
        simpa [act, vec2_vecToPair] using this
      have hz_ne : vec2 z_base ≠ 0 := by
        intro h0; rw [h0] at hz_norm; simp [quadForm] at hz_norm; omega
      have hw_ne : vec2 w_base ≠ 0 := by
        intro h0; rw [h0] at hw_norm; simp [quadForm] at hw_norm; omega
      have hP_adj : adj2 PR₁.1 ∈ autForm A := by
        refine (mem_autForm hA_red).mpr ⟨adj2_det hP₁d, ?_⟩
        obtain ⟨_, hPA⟩ := (mem_autForm hA_red).mp hP₁
        calc
          (adj2 PR₁.1).transpose * A * adj2 PR₁.1 =
              (adj2 PR₁.1).transpose * (PR₁.1.transpose * A * PR₁.1) * adj2 PR₁.1 := by rw [hPA]
          _ = (PR₁.1 * adj2 PR₁.1).transpose * A * (PR₁.1 * adj2 PR₁.1) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = A := by rw [self_mul_adj2 hP₁d, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hR_adj : adj2 PR₁.2 ∈ autForm B := by
        refine (mem_autForm hB_red).mpr ⟨adj2_det hR₁d, ?_⟩
        obtain ⟨_, hRB⟩ := (mem_autForm hB_red).mp hR₁
        calc
          (adj2 PR₁.2).transpose * B * adj2 PR₁.2 =
              (adj2 PR₁.2).transpose * (PR₁.2.transpose * B * PR₁.2) * adj2 PR₁.2 := by rw [hRB]
          _ = (PR₁.2 * adj2 PR₁.2).transpose * B * (PR₁.2 * adj2 PR₁.2) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = B := by rw [self_mul_adj2 hR₁d, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hP_fix : (PR₂.1 * adj2 PR₁.1).mulVec (vec2 z_base) = vec2 z_base := by
        rw [← Matrix.mulVec_mulVec, hz_eq, Matrix.mulVec_mulVec, self_mul_adj2 hP₂d, Matrix.one_mulVec]
      have hR_fix : (PR₂.2 * adj2 PR₁.2).mulVec (vec2 w_base) = vec2 w_base := by
        rw [← Matrix.mulVec_mulVec, hw_eq, Matrix.mulVec_mulVec, self_mul_adj2 hR₂d, Matrix.one_mulVec]
      have hP1 : PR₂.1 * adj2 PR₁.1 = 1 :=
        autForm_free hA_red (autForm_mul hA_red hP₂ hP_adj) hz_ne hP_fix
      have hR1 : PR₂.2 * adj2 PR₁.2 = 1 :=
        autForm_free hB_red (autForm_mul hB_red hR₂ hR_adj) hw_ne hR_fix
      refine Prod.ext ?_ ?_
      · calc PR₁.1 = 1 * PR₁.1 := (Matrix.one_mul _).symm
          _ = (PR₂.1 * adj2 PR₁.1) * PR₁.1 := by rw [hP1]
          _ = PR₂.1 * (adj2 PR₁.1 * PR₁.1) := Matrix.mul_assoc _ _ _
          _ = PR₂.1 := by rw [adj2_mul_self hP₁d, Matrix.mul_one]
      · calc PR₁.2 = 1 * PR₁.2 := (Matrix.one_mul _).symm
          _ = (PR₂.2 * adj2 PR₁.2) * PR₁.2 := by rw [hR1]
          _ = PR₂.2 * (adj2 PR₁.2 * PR₁.2) := Matrix.mul_assoc _ _ _
          _ = PR₂.2 := by rw [adj2_mul_self hR₁d, Matrix.mul_one]
    · intro x hx
      rcases x with ⟨⟨A', B', H', C'⟩, ⟨z', w'⟩⟩
      obtain ⟨hx_all, hx_idx⟩ := mem_filter.mp hx
      obtain ⟨hQ'_can, hp'⟩ := mem_sigma.mp hx_all
      obtain ⟨hA'_can, hB'_can, hA'_red, hB'_red, hQ'_quad⟩ := (mem_canonicalQuadruples ha hb).mp hQ'_can
      have hidx_fst : ((projForm C' w' z').toNat, orthForm H' w' z') = t :=
        congrArg Sigma.fst hx_idx
      have hidx_snd : radForm A' z' = m := congrArg Sigma.snd hx_idx
      have hnorm' := indexOfQ_norm ha hb hab hQ'_can hp'
      have hrad_w' : radForm B' w' = d := by
        rw [show (indexOfQ (A', B', H', C') (z', w')).1 = t from hidx_fst, hidx_snd] at hnorm'
        exact Nat.eq_of_mul_eq_mul_left hm0 (hnorm'.symm.trans hmd_eq.symm)
      have hproj_pos : 0 < projForm C' w' z' := by
        have hpr' := ((mem_quadPairs hA'_red hB'_red).mp hp').2.2.2.2.2.2.2.2.2.1.pos
        dsimp at hpr'; omega
      have hproj' : projForm C' w' z' = t.1 := by
        have := congrArg Prod.fst hidx_fst
        dsimp at this
        rw [← Int.toNat_of_nonneg hproj_pos.le, this]
      have horth' : orthForm H' w' z' = t.2 := congrArg Prod.snd hidx_fst
      obtain ⟨U, V, hUd, hVd, hUz, hVw, hUA, hVB, hUH, hUC⟩ :=
        exists_equiv_to_raw ha hb hab hm0 hd0 (by exact_mod_cast hu_pr.pos) hv_ne hprim_int hcop_md
          hbez hrep hQ'_quad
          (by rw [← radForm_int hA'_red, hidx_snd])
          (by rw [← radForm_int hB'_red, hrad_w'])
          hproj' horth'
      have hA_eq' : A' = A := canonicalForms_unique hA'_can hA_can
        (formEquiv_trans ⟨U, hUd, hUA⟩ (formEquiv_symm ⟨U₀, hU₀d, hU₀A⟩))
      have hB_eq' : B' = B := canonicalForms_unique hB'_can hB_can
        (formEquiv_trans ⟨V, hVd, hVB⟩ (formEquiv_symm ⟨V₀, hV₀d, hV₀B⟩))
      rcases hA_eq'.symm with rfl
      rcases hB_eq'.symm with rfl
      let P := U₀ * adj2 U
      let R := V₀ * adj2 V
      have hP : P ∈ autForm A := by
        refine (mem_autForm hA_red).mpr ⟨by rw [Matrix.det_mul, hU₀d, adj2_det hUd, mul_one], ?_⟩
        calc
          (U₀ * adj2 U).transpose * A * (U₀ * adj2 U) =
              (adj2 U).transpose * (U₀.transpose * A * U₀) * adj2 U := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (adj2 U).transpose * (U.transpose * A * U) * adj2 U := by rw [hU₀A, hUA]
          _ = (U * adj2 U).transpose * A * (U * adj2 U) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = A := by rw [self_mul_adj2 hUd, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hR : R ∈ autForm B := by
        refine (mem_autForm hB_red).mpr ⟨by rw [Matrix.det_mul, hV₀d, adj2_det hVd, mul_one], ?_⟩
        calc
          (V₀ * adj2 V).transpose * B * (V₀ * adj2 V) =
              (adj2 V).transpose * (V₀.transpose * B * V₀) * adj2 V := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (adj2 V).transpose * (V.transpose * B * V) * adj2 V := by rw [hV₀B, hVB]
          _ = (V * adj2 V).transpose * B * (V * adj2 V) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = B := by rw [self_mul_adj2 hVd, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hP_adj : adj2 P = U * adj2 U₀ := by
        have h1 : (U * adj2 U₀) * P = 1 := by
          dsimp [P]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adj2 U₀), adj2_mul_self hU₀d, Matrix.one_mul,
            self_mul_adj2 hUd]
        calc adj2 P = 1 * adj2 P := (Matrix.one_mul _).symm
          _ = ((U * adj2 U₀) * P) * adj2 P := by rw [h1]
          _ = (U * adj2 U₀) * (P * adj2 P) := Matrix.mul_assoc _ _ _
          _ = U * adj2 U₀ := by rw [self_mul_adj2 ((mem_autForm hA_red).mp hP).1, Matrix.mul_one]
      have hR_adj : adj2 R = V * adj2 V₀ := by
        have h1 : (V * adj2 V₀) * R = 1 := by
          dsimp [R]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adj2 V₀), adj2_mul_self hV₀d, Matrix.one_mul,
            self_mul_adj2 hVd]
        calc adj2 R = 1 * adj2 R := (Matrix.one_mul _).symm
          _ = ((V * adj2 V₀) * R) * adj2 R := by rw [h1]
          _ = (V * adj2 V₀) * (R * adj2 R) := Matrix.mul_assoc _ _ _
          _ = V * adj2 V₀ := by rw [self_mul_adj2 ((mem_autForm hB_red).mp hR).1, Matrix.mul_one]
      refine ⟨(P, R), mem_product.mpr ⟨hP, hR⟩, ?_⟩
      have hH_eq : adj2 P * H_base * R = H' := by
        have hU₀i_adj : adj2 U₀i = U₀ := by
          calc adj2 U₀i = (U₀ * U₀i) * adj2 U₀i := by rw [self_mul_adj2 hU₀d, Matrix.one_mul]
            _ = U₀ * (U₀i * adj2 U₀i) := Matrix.mul_assoc _ _ _
            _ = U₀ := by rw [self_mul_adj2 hU₀id, Matrix.mul_one]
        dsimp [H_base]
        rw [hP_adj, hU₀i_adj]
        dsimp [R, V₀i]
        calc
          (U * adj2 U₀) * (U₀ * H₀ * adj2 V₀) * (V₀ * adj2 V) =
              U * ((adj2 U₀ * U₀) * H₀ * (adj2 V₀ * V₀)) * adj2 V := by simp only [Matrix.mul_assoc]
          _ = U * H₀ * adj2 V := by rw [adj2_mul_self hU₀d, adj2_mul_self hV₀d, Matrix.one_mul, Matrix.mul_one]
          _ = U * (adj2 U * H' * V) * adj2 V := by
            have hUH' : adj2 U * H' * V = H₀ := hUH
            rw [← hUH']
          _ = (U * adj2 U) * H' * (V * adj2 V) := by simp only [Matrix.mul_assoc]
          _ = H' := by rw [self_mul_adj2 hUd, self_mul_adj2 hVd, Matrix.one_mul, Matrix.mul_one]
      have hC_eq : P.transpose * C_base * R = C' := by
        dsimp [C_base, P, R, U₀i, V₀i]
        calc
          (U₀ * adj2 U).transpose * ((adj2 U₀).transpose * C₀ * adj2 V₀) * (V₀ * adj2 V) =
              (adj2 U).transpose * ((adj2 U₀ * U₀).transpose * C₀ * (adj2 V₀ * V₀)) * adj2 V := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (adj2 U).transpose * C₀ * adj2 V := by
            rw [adj2_mul_self hU₀d, adj2_mul_self hV₀d, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
          _ = (adj2 U).transpose * (U.transpose * C' * V) * adj2 V := by
            have hUC' : U.transpose * C' * V = C₀ := hUC
            rw [← hUC']
          _ = (U * adj2 U).transpose * C' * (V * adj2 V) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = C' := by rw [self_mul_adj2 hUd, self_mul_adj2 hVd, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hz_eq' : vecToPair ((adj2 P).mulVec (vec2 z_base)) = z' := by
        rw [hP_adj, vec2_vecToPair, Matrix.mulVec_mulVec, Matrix.mul_assoc U, adj2_mul_self hU₀d,
          Matrix.mul_one, hUz, vecToPair_vec2]
      have hw_eq' : vecToPair ((adj2 R).mulVec (vec2 w_base)) = w' := by
        rw [hR_adj, vec2_vecToPair, Matrix.mulVec_mulVec, Matrix.mul_assoc V, adj2_mul_self hV₀d,
          Matrix.mul_one, hVw, vecToPair_vec2]
      simp only [act, hH_eq, hC_eq, hz_eq', hw_eq']
    · intro PR _
      rfl
  rw [hsum_eq, sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
  field_simp

theorem secondSum_eq_bilinear {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    secondSum a b X θ q c =
      ∑ Q ∈ canonicalQuadruples a b,
        (1 / (((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ))) *
          bilinearQ a b Q X θ q c := by
  rw [secondSum_eq_indices]
  have hm : ∀ x ∈ allQuadPairs a b X θ q c, indexOfQ x.1 x.2 ∈ indices a b X θ q c := by
    intro x hx_mem
    obtain ⟨hQ, hp⟩ := mem_sigma.mp hx_mem
    exact indexOfQ_mem ha hb hab hQ hx hp
  calc
    ∑ i ∈ indices a b X θ q c, indexWeight a b X θ i
      = ∑ i ∈ indices a b X θ q c,
          ∑ x ∈ (allQuadPairs a b X θ q c).filter (fun x => indexOfQ x.1 x.2 = i),
            (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) *
              indexWeight a b X θ (indexOfQ x.1 x.2) := by
        refine sum_congr rfl fun i hi => ?_
        have heq : ∑ x ∈ (allQuadPairs a b X θ q c).filter (fun x => indexOfQ x.1 x.2 = i),
            (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) *
              indexWeight a b X θ (indexOfQ x.1 x.2) =
            (∑ x ∈ (allQuadPairs a b X θ q c).filter (fun x => indexOfQ x.1 x.2 = i),
              (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ)))) *
              indexWeight a b X θ i := by
          rw [sum_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp hx).2]
        rw [heq, fiber_weight_sum ha hb hab hi, one_mul]
    _ = ∑ x ∈ allQuadPairs a b X θ q c,
          (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) *
            indexWeight a b X θ (indexOfQ x.1 x.2) :=
        sum_fiberwise_of_maps_to hm _
    _ = ∑ Q ∈ canonicalQuadruples a b,
          (1 / (((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ))) *
            bilinearQ a b Q X θ q c := by
        rw [allQuadPairs, sum_sigma]
        refine sum_congr rfl fun Q hQ => ?_
        rw [bilinearQ, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        congr 1
        obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
        have hm0 : 0 < radForm Q.1 p.1 := by
          have := (mem_quadPairs hA hB).mp hp |>.2.2.2.2.2.1; omega
        have hd : normSq a b (indexOfQ Q p).1 / (indexOfQ Q p).2 = radForm Q.2.1 p.2 := by
          rw [indexOfQ_norm ha hb hab hQ hp]
          exact Nat.mul_div_cancel_left _ hm0
        rw [indexWeight, hd]
        rfl

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
