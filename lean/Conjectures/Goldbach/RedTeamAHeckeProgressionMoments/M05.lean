import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.DirectSum.LinearMap
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M04

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.PZ.PropC
section
noncomputable section
namespace RamanujanPetersson
open UpperHalfPlane
open Classical in
theorem propC_sum_eq (n : ℕ) (hn : 1 ≤ n) (M₀ : Mat2) (hM₀ : M₀.det = n) :
    ∑ M ∈ (pzElem n hn).coeff.support with PMConj M₀ M, (pzElem n hn).coeff M
      = (1 / 2) * classSumHat pzFun M₀ := by
  have hcoeff : ∀ N, PMConj M₀ N → (pzElem n hn).coeff N = pzFun N := by
    intro N hN
    rw [coeff_pzElem, ite_eq_left ((pmConj_det hN).trans hM₀)]
  set t := (pzElem n hn).coeff.support.filter (fun M => PMConj M₀ M) with ht
  have hsum1 : ∑ M ∈ t, (pzElem n hn).coeff M = ∑ M ∈ t, pzFun M :=
    Finset.sum_congr rfl (fun M hM => hcoeff M (Finset.mem_filter.mp hM).2)
  have hinter : {N : Mat2 | PMConj M₀ N} ∩ Function.support pzFun
      = ↑t ∩ Function.support pzFun := by
    ext N
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe,
      ht, Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by rwa [hcoeff N h1], h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  have hA : ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzFun N = ∑ M ∈ t, pzFun M :=
    finsum_mem_eq_sum_of_inter_support_eq _ hinter
  have hfin : ({N : Mat2 | PMConj M₀ N} ∩ Function.support pzFun).Finite := by
    rw [hinter]; exact t.finite_toSet.inter_of_left _
  have hfin' := supp_fin_neg pzFun n (fun M hM h => pzFun_bound hn hM h) _ (class_det hM₀)
  unfold classSumHat pzHat
  rw [fm_add hfin hfin', finsum_class_neg, hA, hsum1]
  ring
def slOf (γ : Mat2) (hγ : γ.det = 1) : SL2Z := ⟨γ, hγ⟩
theorem classSumHat_shift_aux (_M₀ : Mat2) (g : Mat2 → ℚ) (P Q γ : Mat2) (hγ : γ.det = 1)
    (hPQ : ∀ N, P * N * Q = γ.adjugate * N * γ ∨ P * N * Q = -(γ.adjugate * N * γ)) :
    ∀ N, pzHat g (P * N * Q) = pzHat g (cj (slOf γ hγ) N) := by
  intro N
  have hadj : γ.adjugate = ((slOf γ hγ)⁻¹).1 :=
    (Matrix.SpecialLinearGroup.coe_inv (slOf γ hγ)).symm
  rcases hPQ N with h | h
  · rw [h, hadj]; rfl
  · rw [h, pzHat_neg, hadj]; rfl
theorem classSumHat_shift (n : ℕ) (M₀ : Mat2) (_hM₀ : M₀.det = n) (g : Mat2 → ℚ)
    (_hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (P Q γ : Mat2) (hγ : γ.det = 1)
    (hPQ : ∀ N, P * N * Q = γ.adjugate * N * γ ∨ P * N * Q = -(γ.adjugate * N * γ)) :
    ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzHat g (P * N * Q)
      = ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, pzHat g N := by
  have h := classSumHat_shift_aux M₀ g P Q γ hγ hPQ
  refine (finsum_mem_congr rfl (fun N _ => h N)).trans ?_
  refine finsum_mem_eq_of_bijOn (fun N => cj (slOf γ hγ) N) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro N hN; exact pmConj_conj hN _
  · intro a _ b _ hab
    have := congrArg (cj (slOf γ hγ)⁻¹) hab
    rwa [cj_cj_inv, cj_cj_inv] at this
  · intro N hN
    exact ⟨cj (slOf γ hγ)⁻¹ N, pmConj_conj hN _, cj_inv_cj _ _⟩
theorem classSumHat_shift_fin (n : ℕ) (M₀ : Mat2) (hM₀ : M₀.det = n) (g : Mat2 → ℚ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (P Q γ : Mat2) (hγ : γ.det = 1)
    (hPQ : ∀ N, P * N * Q = γ.adjugate * N * γ ∨ P * N * Q = -(γ.adjugate * N * γ)) :
    ({N : Mat2 | PMConj M₀ N} ∩ Function.support (fun N => pzHat g (P * N * Q))).Finite := by
  have h := classSumHat_shift_aux M₀ g P Q γ hγ hPQ
  set e := fun N => cj (slOf γ hγ) N with he
  have hinj : Function.Injective e := fun a b hab => by
    have := congrArg (cj (slOf γ hγ)⁻¹) hab
    simp only [he] at this
    rwa [cj_cj_inv, cj_cj_inv] at this
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (supp_fin_hat g n hg _ (class_det hM₀)).subset ?_
  rintro _ ⟨N, ⟨hN, hne⟩, rfl⟩
  refine ⟨pmConj_conj hN _, ?_⟩
  simp only [Function.mem_support] at hne ⊢
  rwa [h N] at hne
theorem matSinv_shift (N : Mat2) : matSinv * N * matSinv = (matSinv).adjugate * N * matSinv ∨
    matSinv * N * matSinv = -((matSinv).adjugate * N * matSinv) := by
  right
  rw [Matrix.eta_fin_two N]
  simp [matSinv, matS, Matrix.adjugate_fin_two]
theorem matUinv_shift (N : Mat2) :
    matUinv * matUinv * N * matUinv = (matUinv).adjugate * N * matUinv ∨
      matUinv * matUinv * N * matUinv = -((matUinv).adjugate * N * matUinv) := by
  right
  rw [Matrix.eta_fin_two N]
  simp only [matUinv, matU, Int.reduceNeg, Matrix.adjugate_fin_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, neg_neg,
    Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
    zero_smul, Matrix.tail_cons, one_smul, Matrix.empty_vecMul, add_zero, zero_add,
    Matrix.neg_cons, Matrix.neg_empty, Matrix.add_cons, neg_add_cancel,
    Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.smul_cons,
    Int.zsmul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, mul_neg, neg_add_rev, Matrix.neg_of,
    EmbeddingLike.apply_eq_iff_eq, Matrix.vecCons_inj, and_true]
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
theorem classSumHat_pzFun (n : ℕ) (hn : 1 ≤ n) (M₀ : Mat2) (hM₀ : M₀.det = n) :
    classSumHat pzFun M₀ = -classSumHat pzE M₀ + classSumHat pzH M₀ := by
  set C : Set Mat2 := {N : Mat2 | PMConj M₀ N} with hC
  have hCd := class_det hM₀
  have hE := supp_fin_hat pzE n (fun M hM h => pzE_bound hn hM h) C hCd
  have hH := supp_fin_hat pzH n (fun M hM h => pzH_bound hn hM h) C hCd
  have hX := supp_fin_hat pzX n (fun M hM h => pzX_bound hn hM h) C hCd
  have hY := supp_fin_hat pzY n (fun M hM h => pzY_bound hn hM h) C hCd
  have hZ := supp_fin_hat pzZ n (fun M hM h => pzZ_bound hn hM h) C hCd
  have detS : matSinv.det = 1 := by decide
  have detU : matUinv.det = 1 := by decide
  have hPS := matSinv_shift
  have hPU := matUinv_shift
  have hX' := classSumHat_shift_fin n M₀ hM₀ pzX (fun M hM h => pzX_bound hn hM h) _ _ _ detS hPS
  have hY' := classSumHat_shift_fin n M₀ hM₀ pzY (fun M hM h => pzY_bound hn hM h) _ _ _ detU hPU
  have hZ' := classSumHat_shift_fin n M₀ hM₀ pzZ (fun M hM h => pzZ_bound hn hM h) _ _ _ detU hPU
  have sX := classSumHat_shift n M₀ hM₀ pzX (fun M hM h => pzX_bound hn hM h) _ _ _ detS hPS
  have sY := classSumHat_shift n M₀ hM₀ pzY (fun M hM h => pzY_bound hn hM h) _ _ _ detU hPU
  have sZ := classSumHat_shift n M₀ hM₀ pzZ (fun M hM h => pzZ_bound hn hM h) _ _ _ detU hPU
  have hnE : (C ∩ Function.support (fun N => -pzHat pzE N)).Finite :=
    hE.subset (fun N ⟨h1, h2⟩ => ⟨h1, by simpa using h2⟩)
  have f1 := FS_add hnE hH
  have f2 := FS_add f1 (FS_sub hX hX')
  have f3 := FS_add f2 (FS_sub hY hY')
  unfold classSumHat
  rw [finsum_mem_congr rfl (fun N _ => pzFun_twelve N)]
  rw [fm_add (FS_add f2 (FS_sub hY hY')) (FS_sub hZ hZ'), fm_add f2 (FS_sub hY hY'),
    fm_add f1 (FS_sub hX hX'), fm_add hnE hH, fm_sub hX hX', fm_sub hY hY', fm_sub hZ hZ', sX, sY,
    sZ, fm_neg]
  ring
theorem isElliptic_of_pmConj {M N : Mat2} (h : PMConj M N) : IsElliptic N ↔ IsElliptic M := by
  unfold IsElliptic; rw [pmConj_trace_sq h, pmConj_det h]
theorem pmConj_disc {M N : Mat2} (h : PMConj M N) :
    N.trace ^ 2 - 4 * N.det = M.trace ^ 2 - 4 * M.det := by
  rw [pmConj_trace_sq h, pmConj_det h]
theorem classSumHat_E_of_not_elliptic (M₀ : Mat2) (h : ¬ IsElliptic M₀) :
    classSumHat pzE M₀ = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero (fun N hN => ?_)
  have hN' : PMConj M₀ (-N) := pmConj_neg.mpr hN
  have h1 : pzE N = 0 := by
    by_contra hne
    exact h ((isElliptic_of_pmConj hN).mp (pzE_ne_zero hne).1)
  have h2 : pzE (-N) = 0 := by
    by_contra hne
    exact h ((isElliptic_of_pmConj hN').mp (pzE_ne_zero hne).1)
  simp [pzHat, h1, h2]
theorem pzH_not_elliptic {N : Mat2} (h : pzH N ≠ 0) : ¬ IsElliptic N := by
  obtain ⟨h1, h2, h3, h4⟩ := pzH_ne_zero h
  unfold IsElliptic
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h1]
  nlinarith [sq_nonneg (N 0 0 - N 1 1)]
theorem classSumHat_H_of_elliptic (M₀ : Mat2) (h : IsElliptic M₀) :
    classSumHat pzH M₀ = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero (fun N hN => ?_)
  have hN' : PMConj M₀ (-N) := pmConj_neg.mpr hN
  have h1 : pzH N = 0 := by
    by_contra hne
    exact pzH_not_elliptic hne ((isElliptic_of_pmConj hN).mpr h)
  have h2 : pzH (-N) = 0 := by
    by_contra hne
    exact pzH_not_elliptic hne ((isElliptic_of_pmConj hN').mpr h)
  simp [pzHat, h1, h2]
theorem classSumHat_H_of_other (M₀ : Mat2)
    (_h1 : ¬ IsElliptic M₀) (h2 : ¬ (M₀ 0 1 = 0 ∧ M₀ 1 0 = 0 ∧ M₀ 0 0 = M₀ 1 1))
    (h3 : ¬ (0 < M₀.trace ^ 2 - 4 * M₀.det ∧ IsSquare (M₀.trace ^ 2 - 4 * M₀.det))) :
    classSumHat pzH M₀ = 0 := by
  have key : ∀ N, PMConj M₀ N → pzH N = 0 := by
    intro N hN
    by_contra hne
    obtain ⟨e1, e2, e3, e4⟩ := pzH_ne_zero hne
    have hD := pmConj_disc hN
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, e1] at hD
    by_cases had : N 0 0 = N 1 1
    · have hb : N 0 1 = 0 := by omega
      have hsc : N 0 1 = 0 ∧ N 1 0 = 0 ∧ N 0 0 = N 1 1 := ⟨hb, e1, had⟩
      apply h2
      rcases pmConj_scalar hsc (pmConj_symm hN) with h | h <;> rw [h] <;>
        simp [hsc.1, hsc.2.1, hsc.2.2]
    · apply h3
      refine ⟨?_, ⟨N 0 0 - N 1 1, ?_⟩⟩
      · rw [← hD]; have : N 0 0 - N 1 1 ≠ 0 := sub_ne_zero.mpr had
        nlinarith [sq_pos_of_ne_zero this]
      · rw [← hD]; ring
  refine finsum_mem_eq_zero_of_forall_eq_zero (fun N hN => ?_)
  simp [pzHat, key N hN, key (-N) (pmConj_neg.mpr hN)]
theorem pzHat_pzH_scalar (a : ℤ) (ha : a ≠ 0) : pzHat pzH !![a, 0; 0, a] = 1 / 6 := by
  rcases lt_or_gt_of_ne ha with h | h
  · have h1 : pzH !![a, 0; 0, a] = 0 := by
      by_contra hne
      have := (pzH_ne_zero hne).2.1
      simp at this; omega
    have h2 : (-(!![a, 0; 0, a] : Mat2)) = !![-a, 0; 0, -a] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [pzHat, h1, h2, pzH_scalar (-a) (by omega)]; simp
  · have h2 : pzH (-(!![a, 0; 0, a] : Mat2)) = 0 := by
      by_contra hne
      have := (pzH_ne_zero hne).2.1
      simp at this; omega
    rw [pzHat, h2, pzH_scalar a h]; simp
theorem classSumHat_H_scalar (M₀ : Mat2) (hdet : 0 < M₀.det)
    (h : M₀ 0 1 = 0 ∧ M₀ 1 0 = 0 ∧ M₀ 0 0 = M₀ 1 1) : classSumHat pzH M₀ = 1 / 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hM : M₀ = !![M₀ 0 0, 0; 0, M₀ 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  have ha : M₀ 0 0 ≠ 0 := by
    intro h0
    rw [Matrix.det_fin_two, h1, h2, h3] at hdet
    rw [h3] at h0; simp [h0] at hdet
  have hne : M₀ ≠ -M₀ := by
    intro he
    apply ha
    have := congrFun (congrFun he 0) 0
    simp at this; omega
  have hC : {N : Mat2 | PMConj M₀ N} = {M₀, -M₀} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hN; exact pmConj_scalar ⟨h1, h2, h3⟩ hN
    · rintro (rfl | rfl)
      · exact pmConj_refl _
      · exact pmConj_neg.mpr (pmConj_refl _)
  unfold classSumHat
  rw [hC, finsum_mem_pair hne, pzHat_neg]
  have : pzHat pzH M₀ = 1 / 6 := by rw [hM]; exact pzHat_pzH_scalar _ ha
  rw [this]; norm_num
theorem split_main (M₀ M₁ : Mat2) (l m : ℤ) (hl : 0 < l) (hlm : l < m) (hdet1 : M₁.det = l * m)
    (htr1 : M₁.trace = l + m) (hdet0 : 0 < M₀.det) (hC : ∀ N, PMConj M₀ N ↔ PMConj M₁ N) :
    classSumHat pzH M₀ = 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M₀.det = n := ⟨M₀.det.toNat, (Int.toNat_of_nonneg hdet0.le).symm⟩
  have hn1 : 1 ≤ n := by omega
  have hCd := class_det hn
  have hf1 := supp_fin pzH n (fun M hM h => pzH_bound hn1 hM h) _ hCd
  have hf2 := supp_fin_neg pzH n (fun M hM h => pzH_bound hn1 hM h) _ hCd
  have hset : {N : Mat2 | PMConj M₀ N} = {N : Mat2 | PMConj M₁ N} := Set.ext hC
  unfold classSumHat pzHat
  rw [fm_add hf1 hf2, finsum_class_neg, ← two_mul, hset, hyp_core l m hl hlm M₁ hdet1 htr1]
  norm_num
theorem classSumHat_H_split (M₀ : Mat2) (hdet : 0 < M₀.det)
    (hD : 0 < M₀.trace ^ 2 - 4 * M₀.det) (hsq : IsSquare (M₀.trace ^ 2 - 4 * M₀.det)) :
    classSumHat pzH M₀ = 2 := by
  obtain ⟨z0, hz0⟩ := hsq
  set z := |z0| with hzdef
  have hz : M₀.trace ^ 2 - 4 * M₀.det = z * z := by rw [hz0, hzdef, abs_mul_abs_self]
  have hzpos : 0 < z := by
    have : 0 ≤ z := abs_nonneg _
    rcases this.lt_or_eq with h | h
    · exact h
    · rw [← h] at hz; omega
  set t := M₀.trace with ht
  set δ := M₀.det with hδ
  have hab : (t - z) * (t + z) = 4 * δ := by linear_combination hz
  have heven : Even (t - z) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h2 : Odd (t + z) := by
      have : t + z = (t - z) + 2 * z := by ring
      rw [this]; exact hodd.add_even (even_two_mul _)
    have h3 := hodd.mul h2
    rw [hab] at h3
    exact (Int.not_even_iff_odd.2 h3) ⟨2 * δ, by ring⟩
  obtain ⟨k, hk⟩ := heven
  have htk : t = k + (k + z) := by omega
  have hkk : k * (k + z) = δ := by
    have : (t - z) * (t + z) = 4 * (k * (k + z)) := by rw [htk]; ring
    linarith
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0] at hz; nlinarith
  rcases lt_or_gt_of_ne ht0 with htn | htp
  · have hm0 : k + z < 0 := by
      by_contra hc; push Not at hc
      have : 0 < k := by
        by_contra hk0; push Not at hk0; nlinarith
      omega
    refine split_main M₀ (-M₀) (-(k + z)) (-k) (by omega) (by omega) ?_ ?_ hdet
      (fun N => pmConj_neg_left.symm)
    · rw [Matrix.det_neg]; simp [Matrix.det_fin_two] at *; nlinarith
    · rw [Matrix.trace_neg]; omega
  · have hl : 0 < k := by
      by_contra hk0; push Not at hk0
      have : 0 < k + z := by omega
      nlinarith
    refine split_main M₀ M₀ k (k + z) hl (by omega) hkk.symm (by omega) hdet
      (fun N => Iff.rfl)
theorem pzElem_propC (n : ℕ) (hn : 1 ≤ n) : PropC n (pzElem n hn) := by
  intro M₀ hM₀
  have hdet : 0 < M₀.det := by rw [hM₀]; exact_mod_cast hn
  rw [propC_sum_eq n hn M₀ hM₀, classSumHat_pzFun n hn M₀ hM₀]
  unfold pzWeight
  simp only
  by_cases hs : M₀ 0 1 = 0 ∧ M₀ 1 0 = 0 ∧ M₀ 0 0 = M₀ 1 1
  · rw [ite_eq_left hs]
    have hne : ¬ IsElliptic M₀ := by
      unfold IsElliptic
      rw [Matrix.trace_fin_two, Matrix.det_fin_two, hs.1, hs.2.1, ← hs.2.2]
      nlinarith
    rw [classSumHat_E_of_not_elliptic M₀ hne, classSumHat_H_scalar M₀ hdet hs]
    norm_num
  · rw [ite_eq_right hs]
    by_cases hell : IsElliptic M₀
    · have hD : M₀.trace ^ 2 - 4 * M₀.det < 0 := by unfold IsElliptic at hell; omega
      rw [ite_eq_left hD, classSumHat_E_elliptic M₀ hell, classSumHat_H_of_elliptic M₀ hell]
      ring
    · have hD : ¬ M₀.trace ^ 2 - 4 * M₀.det < 0 := by unfold IsElliptic at hell; omega
      rw [ite_eq_right hD, classSumHat_E_of_not_elliptic M₀ hell]
      by_cases hsp : 0 < M₀.trace ^ 2 - 4 * M₀.det ∧ IsSquare (M₀.trace ^ 2 - 4 * M₀.det)
      · rw [ite_eq_left hsp, classSumHat_H_split M₀ hdet hsp.1 hsp.2]; norm_num
      · rw [ite_eq_right hsp, classSumHat_H_of_other M₀ hell hs hsp]; norm_num
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZElement
section
section
namespace RamanujanPetersson
theorem exists_pzElement (n : ℕ) (hn : 1 ≤ n) :
    ∃ ξ : HeckeAlg, SupportedDet n ξ ∧ PropA n ξ ∧ PropB ξ ∧ PropC n ξ := by
  exact ⟨pzElem n hn, pzElem_supported n hn, pzElem_propA n hn, pzElem_propB n hn,
    pzElem_propC n hn⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ActionHom
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
def hom (m : ℕ) (s t : ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun f := ∑ j ∈ Finset.range (m + 1), C (f.coeff j) * (s ^ j * t ^ (m - j))
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [C_mul, RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul, coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
theorem hom_apply (m : ℕ) (s t f : ℂ[X]) :
    hom m s t f = ∑ j ∈ Finset.range (m + 1), C (f.coeff j) * (s ^ j * t ^ (m - j)) := rfl
theorem hom_C_mul (m : ℕ) (s t f : ℂ[X]) (c : ℂ) : hom m s t (C c * f) = C c * hom m s t f := by
  simp only [hom_apply, coeff_C_mul, C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hom_X_pow (m i : ℕ) (hi : i ≤ m) (s t : ℂ[X]) :
    hom m s t (X ^ i) = s ^ i * t ^ (m - i) := by
  simp only [hom_apply, coeff_X_pow, MonoidWithZeroHom.map_ite_one_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_range, Order.lt_add_one_iff, ite_eq_left_iff, not_le,
    zero_eq_mul, pow_eq_zero_iff', ne_eq]
  intro h; omega
theorem hom_mul (m n : ℕ) (s t f g : ℂ[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    hom (m + n) s t (f * g) = hom m s t f * hom n s t g := by
  have hf' := as_sum_range_C_mul_X_pow f
  have hg' := as_sum_range_C_mul_X_pow g
  have hf2 : f = ∑ i ∈ Finset.range (m + 1), C (f.coeff i) * X ^ i := by
    conv_lhs => rw [as_sum_range' f (m + 1) (by omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [C_mul_X_pow_eq_monomial]
  have hg2 : g = ∑ i ∈ Finset.range (n + 1), C (g.coeff i) * X ^ i := by
    conv_lhs => rw [as_sum_range' g (n + 1) (by omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hf2, hg2]
  rw [hom_apply m, hom_apply n, Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  have : C (f.coeff i) * X ^ i * (C (g.coeff j) * X ^ j) =
      C (f.coeff i * g.coeff j) * X ^ (i + j) := by
    rw [C_mul, pow_add]; ring
  rw [this, hom_C_mul, hom_X_pow _ _ (by omega)]
  have e : m + n - (i + j) = (m - i) + (n - j) := by omega
  rw [e, C_mul]; ring
theorem hom_pow (s t f : ℂ[X]) (hf : f.natDegree ≤ 1) (k : ℕ) :
    hom k s t (f ^ k) = (hom 1 s t f) ^ k := by
  induction k with
  | zero => simp [hom_apply]
  | succ k ih =>
    have h1 : (f ^ k).natDegree ≤ k := by
      refine (natDegree_pow_le).trans ?_
      nlinarith
    rw [pow_succ, hom_mul k 1 s t _ _ h1 hf, ih, pow_succ]
theorem polyAct_eq_hom (M : Mat2) (P : ℂ[X]) :
    polyAct M P =
      hom 10 (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) P := by
  simp only [polyAct, hom_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hom_polyAct (M : Mat2) (s t P : ℂ[X]) :
    hom 10 s t (polyAct M P) =
      hom 10 (C (M 0 0 : ℂ) * s + C (M 0 1 : ℂ) * t) (C (M 1 0 : ℂ) * s + C (M 1 1 : ℂ) * t) P := by
  have hlin : ∀ a b : ℂ, hom 1 s t (C a * X + C b) = C a * s + C b * t := by
    intro a b
    simp [hom_apply, Finset.sum_range_succ, coeff_C_mul, coeff_X, coeff_C]
    ring
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyAct_eq_hom M P]
  conv_rhs => rw [hom_apply 10 _ _ P]
  conv_lhs => rw [hom_apply 10 _ _ P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [hom_C_mul]
  have hm := hom_mul i (10 - i) s t ((C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    ((C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)]))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)]))
  rw [Nat.add_sub_cancel' (by omega)] at hm
  rw [hm, hom_pow _ _ _ (hdeg _ _), hom_pow _ _ _ (hdeg _ _), hlin, hlin]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.Action
section
section
namespace RamanujanPetersson
open Polynomial
theorem algAct_eq_sum (ξ : HeckeAlg) (s : Finset Mat2) (h : ξ.coeff.support ⊆ s) :
    algAct ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) • polyAct M := by
  unfold algAct
  refine Finset.sum_subset h fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]; simp
theorem algAct_smul (r : ℚ) (ξ : HeckeAlg) : algAct (r • ξ) = (r : ℂ) • algAct ξ := by
  classical
  rw [algAct_eq_sum (r • ξ) ξ.coeff.support (by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul)]
  unfold algAct
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul]; push_cast; rfl
theorem algAct_add (ξ η : HeckeAlg) : algAct (ξ + η) = algAct ξ + algAct η := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algAct_eq_sum (ξ + η) _ hs, algAct_eq_sum ξ (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_left, algAct_eq_sum η (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]; push_cast; rw [add_smul]
theorem algAct_zero : algAct 0 = 0 := by
  have := algAct_add 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this
theorem algAct_sub (ξ η : HeckeAlg) : algAct (ξ - η) = algAct ξ - algAct η := by
  have := algAct_add (ξ - η) η
  rw [sub_add_cancel] at this
  rw [this]; abel
theorem algAct_hk (M : Mat2) : algAct (hk M) = polyAct M := by
  classical
  have hs : (hk M).coeff.support ⊆ {M} := by
    simp only [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset
  rw [algAct_eq_sum _ _ hs, Finset.sum_singleton]
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
theorem polyAct_mem_V10 (M : Mat2) (P : ℂ[X]) : polyAct M P ∈ V10 := by
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  unfold V10
  rw [polyAct_eq_hom, hom_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := 10) ?_) (by norm_num)
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_pow_le (p := C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (n := i)
  have h2 := natDegree_pow_le (p := C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) (n := 10 - i)
  have h3 := hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)
  have h4 := hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)
  have h5 := natDegree_mul_le (p := (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    (q := (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i))
  have h6 : (C (P.coeff i)).natDegree = 0 := natDegree_C _
  have : i * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)).natDegree ≤ i := by nlinarith
  have : (10 - i) * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)).natDegree ≤ 10 - i := by nlinarith
  omega
theorem algAct_mem_V10 (ξ : HeckeAlg) (P : ℂ[X]) : algAct ξ P ∈ V10 := by
  unfold algAct
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun M _ => by
    rw [LinearMap.smul_apply]
    exact V10.smul_mem _ (polyAct_mem_V10 M P)
theorem polyAct_mul (M N : Mat2) (P : ℂ[X]) (_hP : P ∈ V10) :
    polyAct (M * N) P = polyAct N (polyAct M P) := by
  rw [polyAct_eq_hom N, hom_polyAct, polyAct_eq_hom (M * N)]
  refine congrArg₂ (fun x y : ℂ[X] => hom 10 x y P) ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem algAct_mul (ξ η : HeckeAlg) (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (ξ * η) P = algAct η (algAct ξ P) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    induction η using MonoidAlgebra.induction_on with
    | of N =>
      have : hk M * hk N = hk (M * N) := (map_mul (MonoidAlgebra.of ℚ Mat2) M N).symm
      rw [this, algAct_hk, algAct_hk, algAct_hk, polyAct_mul M N P hP]
    | add x y hx hy =>
      rw [mul_add, algAct_add, algAct_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    | smul r x hx =>
      rw [mul_smul_comm, algAct_smul, algAct_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | add x y hx hy =>
    rw [add_mul, algAct_add, algAct_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, algAct_smul, algAct_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hx]
theorem algAct_one (P : ℂ[X]) (hP : P ∈ V10) : algAct 1 P = P := by
  have h1 : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
  rw [h1, algAct_hk]
  by_cases hP0 : P = 0
  · subst hP0; simp [polyAct]
  have hd : P.natDegree < 11 := by
    unfold V10 at hP
    rw [mem_degreeLT] at hP
    exact (natDegree_lt_iff_degree_lt hP0).mpr hP
  conv_rhs => rw [as_sum_range' P 11 hd]
  simp [polyAct, ← C_mul_X_pow_eq_monomial]
theorem polyAct_neg (M : Mat2) : polyAct (-M) = polyAct M := by
  refine LinearMap.ext fun P => ?_
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have e1 : C (((-M) 0 0 : ℤ) : ℂ) * X + C (((-M) 0 1 : ℤ) : ℂ) =
      -(C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) := by simp; ring
  have e2 : C (((-M) 1 0 : ℤ) : ℂ) * X + C (((-M) 1 1 : ℤ) : ℂ) =
      -(C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) := by simp; ring
  rw [e1, e2, neg_pow, neg_pow _ (10 - i)]
  have : ((-1 : ℂ[X]) ^ i * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i) * C (P.coeff i) *
      ((-1) ^ (10 - i) * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i)) = _ := rfl
  have h10 : (-1 : ℂ[X]) ^ i * (-1) ^ (10 - i) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num
  calc _ = C (P.coeff i) * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
        (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i) *
        ((-1 : ℂ[X]) ^ i * (-1) ^ (10 - i)) := by ring
    _ = _ := by rw [h10, mul_one]
theorem algAct_eq_of_pmEq {ξ η : HeckeAlg} (h : PMEq ξ η) (P : ℂ[X]) (_hP : P ∈ V10) :
    algAct ξ P = algAct η P := by
  have key : ∀ x ∈ pmSpan, algAct x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, rfl⟩ := hx
      rw [algAct_sub, algAct_hk, algAct_hk, polyAct_neg, sub_self]
    | zero => exact algAct_zero
    | add x y _ _ hx hy => rw [algAct_add, hx, hy, add_zero]
    | smul r x _ hx => rw [algAct_smul, hx, smul_zero]
  have := key _ h
  rw [algAct_sub] at this
  have := congrArg (fun L => L P) this
  simpa [sub_eq_zero] using this
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.TraceWAux
section
section
namespace RamanujanPetersson
open Module LinearMap
section SubQuot
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
theorem trace_eq_restrict_add_mapQ (W : Submodule K M) (f : M →ₗ[K] M) (hf : W ≤ W.comap f) :
    trace K M f = trace K W (f.restrict hf) + trace K (M ⧸ W) (W.mapQ W f hf) := by
  classical
  let m := Module.Free.ChooseBasisIndex K W
  let bW : Basis m K W := Module.Free.chooseBasis K W
  let n := Module.Free.ChooseBasisIndex K (M ⧸ W)
  let bQ : Basis n K (M ⧸ W) := Module.Free.chooseBasis K (M ⧸ W)
  let b := Basis.sumQuot bW bQ
  let A : Matrix m m K := LinearMap.toMatrix bW bW (f.restrict hf)
  let B : Matrix m n K := Matrix.of fun i l ↦
    ((Basis.sumQuot bW bQ).repr (f ((Basis.sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n K := LinearMap.toMatrix bQ bQ (W.mapQ W f hf)
  have key : LinearMap.toMatrix b b f = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp only [b, Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
        apply Basis.sumQuot_repr_inl_of_mem
      | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr j =>
      cases v with
      | inl k =>
        suffices W.mkQ (f (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hf (Submodule.coe_mem (bW k))
      | inr l =>
        simp only [LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr,
          Matrix.fromBlocks_apply₂₂, b, D]
        rw [← Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
        simp
  rw [LinearMap.trace_eq_matrix_trace K b, key, LinearMap.trace_eq_matrix_trace K bW,
    LinearMap.trace_eq_matrix_trace K bQ]
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks, A, D]
theorem trace_inf_eq_trace (A B : Submodule K M) (f : M →ₗ[K] M)
    (hAB : ∀ x ∈ A, f x ∈ B) (hBA : ∀ x ∈ B, f x ∈ A) (htop : A ⊔ B = ⊤)
    (hC : ∀ x ∈ A ⊓ B, f x ∈ A ⊓ B) :
    trace K (A ⊓ B : Submodule K M) (f.restrict hC) = trace K M f := by
  classical
  set C := A ⊓ B with hCdef
  have hf : C ≤ C.comap f := fun x hx => hC x hx
  rw [trace_eq_restrict_add_mapQ C f hf]
  suffices h0 : trace K (M ⧸ C) (C.mapQ C f hf) = 0 by rw [h0, add_zero]
  let N : Bool → Submodule K (M ⧸ C) := fun i => if i then A.map C.mkQ else B.map C.mkQ
  have hint : DirectSum.IsInternal N := by
    rw [DirectSum.isInternal_submodule_iff_isCompl N (i := true) (j := false) (by simp)
      (by ext b; cases b <;> simp)]
    simp only [N, ite_true, Bool.false_eq_true, ite_false]
    constructor
    · rw [disjoint_iff]
      refine eq_bot_iff.2 ?_
      rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have h1 : a - b ∈ C := by
        rw [← Submodule.Quotient.mk_eq_zero]
        simp only [Submodule.mkQ_apply] at hab
        rw [Submodule.Quotient.mk_sub, hab, sub_self]
      have h2 : a ∈ C := ⟨ha, by simpa using B.add_mem hb (h1.2)⟩
      simp [(Submodule.Quotient.mk_eq_zero C).2 h2]
    · rw [codisjoint_iff, ← Submodule.map_sup, htop, Submodule.map_top, Submodule.range_mkQ]
  refine LinearMap.trace_eq_zero_of_mapsTo_ne hint (fun b => !b) (by simp) ?_
  intro b
  cases b
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hBA x hx, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hAB x hx, by simp⟩
end SubQuot
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.TraceWHelp
section
noncomputable section
namespace RamanujanPetersson
open Polynomial
theorem one_eq_hk : (1 : HeckeAlg) = hk 1 := by
  simp [hk, MonoidAlgebra.one_def]
theorem polyAct_neg_apply (M : Mat2) (P : ℂ[X]) (_hP : P ∈ V10) :
    polyAct (-M) P = polyAct M P := by
  rw [polyAct_neg]
theorem polyAct_one (P : ℂ[X]) (hP : P ∈ V10) : polyAct 1 P = P := by
  rw [← algAct_hk, ← one_eq_hk, algAct_one P hP]
theorem matS_mul_matS : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
theorem matU_mul_matU_mul_matU : matU * matU * matU = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem matU_mul_matS : matU * matS = -matT := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matU, matS, matT, Matrix.mul_apply, Fin.sum_univ_two]
theorem polyAct_S_S (P : ℂ[X]) (hP : P ∈ V10) : polyAct matS (polyAct matS P) = P := by
  rw [← polyAct_mul _ _ _ hP, matS_mul_matS, polyAct_neg_apply _ _ hP, polyAct_one _ hP]
theorem polyAct_U_U (P : ℂ[X]) (hP : P ∈ V10) :
    polyAct (matU * matU) P = polyAct matU (polyAct matU P) :=
  polyAct_mul _ _ _ hP
theorem polyAct_U_U_U (P : ℂ[X]) (hP : P ∈ V10) :
    polyAct matU (polyAct matU (polyAct matU P)) = P := by
  rw [← polyAct_U_U _ hP, ← polyAct_mul _ _ _ hP, matU_mul_matU_mul_matU, polyAct_neg_apply _ _ hP,
    polyAct_one _ hP]
theorem algAct_one_add_S (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matS) P = P + polyAct matS P := by
  rw [algAct_add, LinearMap.add_apply, algAct_one P hP, algAct_hk]
theorem algAct_one_add_U (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (1 + hk matU + hk (matU * matU)) P =
      P + polyAct matU P + polyAct (matU * matU) P := by
  rw [algAct_add, algAct_add, LinearMap.add_apply, LinearMap.add_apply, algAct_one P hP,
    algAct_hk, algAct_hk]
def A10 : Submodule ℂ ℂ[X] := V10 ⊓ LinearMap.ker (algAct (1 + hk matS))
def B10 : Submodule ℂ ℂ[X] := V10 ⊓ LinearMap.ker (algAct (1 + hk matU + hk (matU * matU)))
theorem W10_eq : W10 = A10 ⊓ B10 := by
  ext P
  simp only [W10, A10, B10, Submodule.mem_inf]
  tauto
theorem sub_S_mem_A10 (P : ℂ[X]) (hP : P ∈ V10) : P - polyAct matS P ∈ A10 := by
  have h1 : polyAct matS P ∈ V10 := polyAct_mem_V10 _ _
  have h2 : P - polyAct matS P ∈ V10 := V10.sub_mem hP h1
  refine ⟨h2, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, algAct_one_add_S _ h2, map_sub, polyAct_S_S _ hP]
  abel
theorem sub_U_mem_B10 (P : ℂ[X]) (hP : P ∈ V10) : P - polyAct matU P ∈ B10 := by
  have h1 : polyAct matU P ∈ V10 := polyAct_mem_V10 _ _
  have h2 : P - polyAct matU P ∈ V10 := V10.sub_mem hP h1
  refine ⟨h2, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, algAct_one_add_U _ h2, polyAct_U_U _ h2, map_sub,
    map_sub, polyAct_U_U_U _ hP]
  abel
theorem polyAct_T_eq (P : ℂ[X]) (hP : P ∈ V10) :
    polyAct matT P = polyAct matS (polyAct matU P) := by
  rw [← polyAct_mul _ _ _ hP, matU_mul_matS, polyAct_neg_apply _ _ hP]
theorem sub_T_mem (P : ℂ[X]) (hP : P ∈ V10) : P - polyAct matT P ∈ A10 ⊔ B10 := by
  have h1 : polyAct matU P ∈ V10 := polyAct_mem_V10 _ _
  have : P - polyAct matT P =
      (P - polyAct matU P) + (polyAct matU P - polyAct matS (polyAct matU P)) := by
    rw [polyAct_T_eq _ hP]; abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (sub_U_mem_B10 _ hP))
    (Submodule.mem_sup_left (sub_S_mem_A10 _ h1))
theorem X_pow_mem_V10 {i : ℕ} (hi : i ≤ 10) : (X : ℂ[X]) ^ i ∈ V10 := by
  rw [V10, mem_degreeLT, degree_X_pow]
  exact_mod_cast Nat.lt_succ_of_le hi
theorem polyAct_T_X_pow {i : ℕ} (hi : i ≤ 10) : polyAct matT ((X : ℂ[X]) ^ i) = (X + 1) ^ i := by
  have hi' : i ∈ Finset.range 11 := Finset.mem_range.2 (by omega)
  simp [polyAct, matT, coeff_X_pow, hi']
theorem polyAct_S_one : polyAct matS (1 : ℂ[X]) = X ^ 10 := by
  rw [polyAct_eq_hom, ← pow_zero (X : ℂ[X]), hom_X_pow 10 0 (by decide)]
  simp [matS]
theorem binom_expand (j : ℕ) :
    ((X : ℂ[X]) + 1) ^ (j + 1) - X ^ (j + 1) =
      ∑ k ∈ Finset.range j, ((j + 1).choose k : ℂ) • (X : ℂ[X]) ^ k +
        ((j + 1 : ℕ) : ℂ) • X ^ j := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [Nat.choose_succ_self_right, smul_eq_C_mul, mul_comm]
theorem X_pow_mem_sup : ∀ j, j ≤ 10 → (X : ℂ[X]) ^ j ∈ A10 ⊔ B10 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases h10 : j = 10
    · subst h10
      have h1 : (1 : ℂ[X]) ∈ A10 ⊔ B10 := by simpa using ih 0 (by omega) (by omega)
      have h2 : (1 : ℂ[X]) - polyAct matS 1 ∈ A10 ⊔ B10 :=
        Submodule.mem_sup_left (sub_S_mem_A10 1 (by simpa using X_pow_mem_V10 (i := 0) (by omega)))
      rw [polyAct_S_one] at h2
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    · have hD := sub_T_mem (X ^ (j + 1)) (X_pow_mem_V10 (by omega))
      rw [polyAct_T_X_pow (by omega)] at hD
      have hsum : ∑ k ∈ Finset.range j, ((j + 1).choose k : ℂ) • (X : ℂ[X]) ^ k ∈ A10 ⊔ B10 :=
        Submodule.sum_mem _ fun k hk =>
          Submodule.smul_mem _ _
            (ih k (Finset.mem_range.1 hk) (by have := Finset.mem_range.1 hk; omega))
      have hc : ((j + 1 : ℕ) : ℂ) • (X : ℂ[X]) ^ j ∈ A10 ⊔ B10 := by
        have := Submodule.sub_mem _ (Submodule.neg_mem _ hD) hsum
        convert this using 1
        rw [neg_sub, binom_expand j]
        abel
      have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have := Submodule.smul_mem _ (((j + 1 : ℕ) : ℂ)⁻¹) hc
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.TraceW
section
section
namespace RamanujanPetersson
theorem V10_le_sup : V10 ≤ A10 ⊔ B10 := by
  rw [V10, Polynomial.degreeLT_eq_span_X_pow, Submodule.span_le]
  intro x hx
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact X_pow_mem_sup k (by omega)
theorem A10_sup_B10 : A10 ⊔ B10 = V10 :=
  le_antisymm (sup_le inf_le_left inf_le_left) V10_le_sup
theorem algAct_A_to_B (ξ : HeckeAlg) (hB : PropB ξ) (P : Polynomial ℂ) (hP : P ∈ A10) :
    algAct ξ P ∈ B10 := by
  obtain ⟨η, hη⟩ := hB.2
  refine ⟨algAct_mem_V10 ξ P, ?_⟩
  have h1 : algAct (1 + hk matS) P = 0 := hP.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algAct_mul ξ _ P hP.1,
    algAct_eq_of_pmEq hη P hP.1, algAct_mul _ _ P hP.1, h1, map_zero]
theorem algAct_B_to_A (ξ : HeckeAlg) (hB : PropB ξ) (P : Polynomial ℂ) (hP : P ∈ B10) :
    algAct ξ P ∈ A10 := by
  obtain ⟨η, hη⟩ := hB.1
  refine ⟨algAct_mem_V10 ξ P, ?_⟩
  have h1 : algAct (1 + hk matU + hk (matU * matU)) P = 0 := hP.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algAct_mul ξ _ P hP.1,
    algAct_eq_of_pmEq hη P hP.1, algAct_mul _ _ P hP.1, h1, map_zero]
theorem algAct_mem_W10 (ξ : HeckeAlg) (hB : PropB ξ) (P : Polynomial ℂ) (hP : P ∈ W10) :
    algAct ξ P ∈ W10 := by
  rw [W10_eq] at hP ⊢
  exact ⟨algAct_B_to_A ξ hB P hP.2, algAct_A_to_B ξ hB P hP.1⟩
theorem trace_W10_eq_trace_V10 (ξ : HeckeAlg) (hB : PropB ξ) :
    LinearMap.trace ℂ W10 ((algAct ξ).restrict (algAct_mem_W10 ξ hB)) =
      LinearMap.trace ℂ V10 ((algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P)) := by
  have : FiniteDimensional ℂ V10 :=
    LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℂ 11).symm
  set T : V10 →ₗ[ℂ] V10 := (algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P) with hT
  let A' : Submodule ℂ V10 := A10.comap V10.subtype
  let B' : Submodule ℂ V10 := B10.comap V10.subtype
  have hAB : ∀ x ∈ A', T x ∈ B' := fun x hx => algAct_A_to_B ξ hB x hx
  have hBA : ∀ x ∈ B', T x ∈ A' := fun x hx => algAct_B_to_A ξ hB x hx
  have htop : A' ⊔ B' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (V10_le_sup hx)
    have : (⟨x, hx⟩ : V10) = ⟨a, ha.1⟩ + ⟨b, hb.1⟩ := Subtype.ext hab.symm
    rw [this]
    exact Submodule.add_mem_sup (show (⟨a, ha.1⟩ : V10) ∈ A' from ha)
      (show (⟨b, hb.1⟩ : V10) ∈ B' from hb)
  have hC : ∀ x ∈ A' ⊓ B', T x ∈ A' ⊓ B' := fun x hx => ⟨hBA x hx.2, hAB x hx.1⟩
  have key := trace_inf_eq_trace A' B' T hAB hBA htop hC
  rw [← key]
  have hle : W10 ≤ V10 := fun P hP => hP.1.1
  have hcomap : A' ⊓ B' = W10.comap V10.subtype := by
    ext x
    rw [W10_eq]
    rfl
  let e : (A' ⊓ B' : Submodule ℂ V10) ≃ₗ[ℂ] W10 :=
    (LinearEquiv.ofEq _ _ hcomap).trans (Submodule.comapSubtypeEquivOfLe hle)
  have hc' := LinearMap.trace_conj' (R := ℂ) (M := ↥(A' ⊓ B' : Submodule ℂ V10)) (N := ↥W10) (T.restrict hC) e
  have ha : (algAct ξ).restrict (algAct_mem_W10 ξ hB) = e.conj (T.restrict hC) := LinearMap.ext fun _ => rfl
  rw [ha]
  exact hc'
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.TraceVHelper
section
section
namespace RamanujanPetersson
open Polynomial Finset
lemma polyAct_X_pow (M : Mat2) (i : ℕ) (hi : i ≤ 10) :
    polyAct M (X ^ i) = (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
      (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i) := by
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
lemma coeff_lin_pow (a b : ℂ) (m k : ℕ) :
    ((C a * X + C b) ^ m).coeff k = a ^ k * b ^ (m - k) * (m.choose k : ℂ) := by
  rw [add_pow, finsetSum_coeff]
  have h : ∀ x ∈ Finset.range (m + 1),
      ((C a * X) ^ x * C b ^ (m - x) * (m.choose x : ℂ[X])).coeff k
        = if x = k then a ^ k * b ^ (m - k) * (m.choose k : ℂ) else 0 := by
    intro x _
    have : (C a * X) ^ x * C b ^ (m - x) * (m.choose x : ℂ[X]) =
        C (a ^ x * b ^ (m - x) * (m.choose x : ℂ)) * X ^ x := by
      simp only [mul_pow, ← C_pow, map_mul, map_natCast]; ring
    rw [this, coeff_C_mul, coeff_X_pow]
    by_cases hx : k = x
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp at hk
    simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]
lemma coeff_diag (M : Mat2) (i : ℕ) (hi : i ≤ 10) :
    (polyAct M (X ^ i)).coeff i =
      ∑ x ∈ Finset.range (i + 1), (M 0 0 : ℂ) ^ x * (M 0 1 : ℂ) ^ (i - x) * (i.choose x : ℂ) *
        ((M 1 0 : ℂ) ^ (i - x) * (M 1 1 : ℂ) ^ (10 - i - (i - x)) *
          ((10 - i).choose (i - x) : ℂ)) := by
  rw [polyAct_X_pow M i hi, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [coeff_lin_pow]
lemma trace_sum_eq (a b c d : ℤ) :
    ∑ i ∈ Finset.range 11, ∑ x ∈ Finset.range (i + 1),
        (a : ℂ) ^ x * (b : ℂ) ^ (i - x) * (i.choose x : ℂ) *
          ((c : ℂ) ^ (i - x) * (d : ℂ) ^ (10 - i - (i - x)) * ((10 - i).choose (i - x) : ℂ)) =
      (symTrace 10 (a + d) (a * d - b * c) : ℂ) := by
  simp [Finset.sum_range_succ, Nat.choose, symTrace]
  ring
noncomputable def V10basis : Module.Basis (Fin 11) ℂ (degreeLT ℂ 11) :=
  (Pi.basisFun ℂ (Fin 11)).map (Polynomial.degreeLTEquiv ℂ 11).symm
lemma V10basis_coe (i : Fin 11) : (V10basis i : ℂ[X]) = X ^ (i : ℕ) := by
  rw [V10basis, Module.Basis.map_apply]
  change (∑ j : Fin 11, monomial (j : ℕ) (Pi.basisFun ℂ (Fin 11) i j)) = X ^ (i : ℕ)
  simp [Pi.basisFun_apply, Pi.single_apply, ← C_mul_X_pow_eq_monomial]
lemma V10basis_repr (p : degreeLT ℂ 11) (i : Fin 11) :
    V10basis.repr p i = (p : ℂ[X]).coeff i := by
  simp [V10basis, Module.Basis.map_repr, Polynomial.degreeLTEquiv]
theorem trace_polyAct_aux (M : Mat2) (h : ∀ P, P ∈ degreeLT ℂ 11 → polyAct M P ∈ degreeLT ℂ 11) :
    LinearMap.trace ℂ (degreeLT ℂ 11) ((polyAct M).restrict h) =
      ∑ i : Fin 11, (polyAct M (X ^ (i : ℕ))).coeff i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ V10basis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, V10basis_repr]
  simp [V10basis_coe]
theorem trace_polyAct_eq (M : Mat2) (h : ∀ P, P ∈ V10 → polyAct M P ∈ V10) :
    LinearMap.trace ℂ V10 ((polyAct M).restrict h) =
      (symTrace 10 M.trace M.det : ℂ) := by
  have := trace_polyAct_aux M h
  refine this.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (polyAct M (X ^ i)).coeff i) 11]
  rw [Finset.sum_congr rfl fun i hi => coeff_diag M i (by have := Finset.mem_range.1 hi; omega)]
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  exact trace_sum_eq _ _ _ _
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.HypTotal
section
section
namespace RamanujanPetersson
open Finset
theorem hyp_total (n t u : ℕ) (hn : 1 ≤ n) (hu : 0 < u) (h : (t : ℤ) ^ 2 - 4 * n = (u : ℤ) ^ 2) :
    ∃ R : Finset Mat2, (∀ r ∈ R, r.det = n ∧ r.trace.natAbs = t) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = t → ∃ r ∈ R, PMConj r M) ∧
      (∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') ∧ ∑ r ∈ R, pzWeight r = u := by
  have hab : ((t : ℤ) - u) * ((t : ℤ) + u) = 4 * n := by linear_combination h
  have heven : Even ((t : ℤ) - u) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h2 : Odd ((t : ℤ) + u) := by
      have : (t : ℤ) + u = ((t : ℤ) - u) + 2 * u := by ring
      rw [this]; exact hodd.add_even (even_two_mul _)
    have h3 := hodd.mul h2
    rw [hab] at h3
    exact (Int.not_even_iff_odd.2 h3) ⟨2 * n, by ring⟩
  obtain ⟨m, hm⟩ := heven
  set l : ℤ := m + u with hl
  have htlm : (t : ℤ) = l + m := by omega
  have hlm : m < l := by omega
  have hlmn : l * m = n := by
    have : (t : ℤ) = 2 * m + u := by omega
    rw [this] at h
    nlinarith
  have hmpos : 0 < m := by
    by_contra hm0
    push Not at hm0
    have : (0 : ℤ) ≤ l + m := by rw [← htlm]; positivity
    have : 0 < l * m := by rw [hlmn]; exact_mod_cast hn
    nlinarith
  have hupos : (0 : ℤ) < u := by exact_mod_cast hu
  have hlmu : l - m = u := by omega
  refine ⟨(Finset.range u).image (fun b : ℕ => hypRep l m b), ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hr
    refine ⟨by simp [hypRep, Matrix.det_fin_two, hlmn], ?_⟩
    simp [hypRep, Matrix.trace_fin_two]; omega
  · intro M hdet htr
    have hex : ∀ M : Mat2, M.det = n → M.trace = t → ∃ r ∈ (Finset.range u).image
        (fun b : ℕ => hypRep l m b), PMConj r M := by
      intro M hdet htr
      obtain ⟨γ, b, hb0, hb1, h⟩ :=
        exists_conj_rep l m hlm M (by rw [hdet, hlmn]) (by rw [htr, htlm])
      refine ⟨hypRep l m b, Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), ?_⟩,
        PMConj_of_mul_eq γ h⟩
      rw [Int.toNat_of_nonneg hb0]
    rcases Int.natAbs_eq M.trace with h1 | h1
    · exact hex M hdet (by rw [h1, htr])
    · obtain ⟨r, hr, hconj⟩ := hex (-M) (by rw [Matrix.det_neg]; simpa using hdet)
        (by rw [Matrix.trace_neg, h1, htr]; simp)
      exact ⟨r, hr, by simpa using hconj.neg_right⟩
  · intro r hr r' hr' hconj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hr'
    rw [Finset.mem_range] at hb hb'
    obtain ⟨δ, h | h⟩ := hconj
    · have := hypRep_inj l m b b' hlm (by positivity) (by omega) (by positivity) (by omega) δ
        (mul_eq_of_conj δ h).symm
      rw [this]
    · exfalso
      have := congrArg Matrix.trace h
      rw [Matrix.trace_neg, trace_conj'] at this
      simp [hypRep, Matrix.trace_fin_two] at this
      omega
  · rw [Finset.sum_image]
    · simp only [pzWeight_hypRep l m _ hlm]
      simp
    · intro b _ b' _ hbb
      have := congrFun (congrFun hbb 0) 1
      simpa [hypRep] using this
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.EllDict
section
section
namespace RamanujanPetersson
open Finset
def formOf (M : Mat2) : QF := (M 1 0, M 1 1 - M 0 0, -M 0 1)
def matOf (t : ℤ) (f : QF) : Mat2 := !![(t - f.2.1) / 2, -f.2.2; f.1, (t + f.2.1) / 2]
lemma formOf_conj (γ : SL2Z) (M : Mat2) :
    formOf ((γ⁻¹ : SL2Z).1 * M * γ.1) = fAct (formOf M) γ := by
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [formOf, fAct, fval, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩
lemma matOf_formOf (M : Mat2) : matOf M.trace (formOf M) = M := by
  apply mat2_eq_of_entries <;>
    simp only [matOf, formOf, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
    omega
lemma formOf_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) : formOf (matOf t f) = f := by
  obtain ⟨A, B, C⟩ := f
  simp only [formOf, matOf, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h ⊢
  refine Prod.ext rfl (Prod.ext ?_ (by simp))
  simp only
  omega
lemma trace_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) : (matOf t f).trace = t := by
  simp only [matOf, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  omega
lemma det_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) :
    4 * (matOf t f).det = t ^ 2 - (f.2.1 ^ 2 - 4 * f.1 * f.2.2) := by
  obtain ⟨k, hk⟩ : ∃ k, t - f.2.1 = 2 * k := ⟨(t - f.2.1) / 2, by omega⟩
  have h1 : (t - f.2.1) / 2 = k := by omega
  have h2 : (t + f.2.1) / 2 = t - k := by omega
  simp only [matOf, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [h1, h2]
  have : f.2.1 = t - 2 * k := by omega
  rw [this]
  ring
lemma centralizer_iff (M : Mat2) (γ : SL2Z) :
    γ.1 * M = M * γ.1 ↔ fAct (formOf M) γ = formOf M := by
  rw [← formOf_conj]
  constructor
  · intro h
    have : (γ⁻¹ : SL2Z).1 * M * γ.1 = M := by
      rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul]
    rw [this]
  · intro h
    have h2 : matOf M.trace (formOf ((γ⁻¹ : SL2Z).1 * M * γ.1)) = matOf M.trace (formOf M) := by
      rw [h]
    rw [matOf_formOf] at h2
    have h3 : ((γ⁻¹ : SL2Z).1 * M * γ.1).trace = M.trace := trace_conj γ M
    rw [← h3, matOf_formOf] at h2
    exact mul_eq_of_conj γ h2.symm
def negF (f : QF) : QF := (-f.1, -f.2.1, -f.2.2)
lemma fAct_neg (f : QF) (γ : SL2Z) : fAct (negF f) γ = negF (fAct f γ) := by
  simp only [fAct, fval, negF]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
lemma stab_neg (f : QF) (γ : SL2Z) : fAct (negF f) γ = negF f ↔ fAct f γ = f := by
  rw [fAct_neg]
  constructor
  · intro h
    have := congrArg negF h
    simpa [negF] using this
  · intro h; rw [h]
lemma centralizerCard_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) :
    centralizerCard (matOf t f) = Nat.card {γ : SL2Z // fAct f γ = f} / 2 := by
  unfold centralizerCard
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro γ
  rw [centralizer_iff, formOf_matOf t f h]
lemma pzWeight_matOf (t : ℤ) (f : QF) (h : (t - f.2.1) % 2 = 0) (hA : f.1 ≠ 0)
    (hD : f.2.1 ^ 2 - 4 * f.1 * f.2.2 < 0) :
    pzWeight (matOf t f) = -1 / ((Nat.card {γ : SL2Z // fAct f γ = f} / 2 : ℕ) : ℚ) := by
  have h4 := det_matOf t f h
  have htr := trace_matOf t f h
  have hD' : (matOf t f).trace ^ 2 - 4 * (matOf t f).det < 0 := by
    rw [htr]; nlinarith
  have h1 : ¬ ((matOf t f) 0 1 = 0 ∧ (matOf t f) 1 0 = 0 ∧ (matOf t f) 0 0 = (matOf t f) 1 1) := by
    intro ⟨_, h2, _⟩
    apply hA
    simpa [matOf] using h2
  simp only [pzWeight]
  rw [ite_eq_right h1, ite_eq_left hD', centralizerCard_matOf t f h]
lemma pzWeight_matOf_red (t : ℤ) (g : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (h : (t - g.2.1) % 2 = 0) (hD : g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0) :
    pzWeight (matOf t g) = -hurwitzWeight g.1 g.2.1 g.2.2 := by
  have hA := ((isReducedForm_iff _ _ _).1 hg).1
  rw [pzWeight_matOf t g h hA.ne' hD, stab_card g hg]
  unfold hurwitzWeight
  split_ifs <;> norm_num
lemma pzWeight_matOf_neg (t : ℤ) (g : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (h : (t - g.2.1) % 2 = 0) (hD : g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0) :
    pzWeight (matOf t (negF g)) = -hurwitzWeight g.1 g.2.1 g.2.2 := by
  have hA := ((isReducedForm_iff _ _ _).1 hg).1
  have h' : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
  rw [pzWeight_matOf t (negF g) h' (by simp only [negF]; omega) (by simp only [negF]; nlinarith),
    Nat.card_congr (Equiv.subtypeEquivRight (fun γ => stab_neg g γ)), stab_card g hg]
  unfold hurwitzWeight
  split_ifs <;> norm_num
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.EllAux
section
section
namespace RamanujanPetersson
open Finset
def redForms (N : ℤ) : Finset QF :=
  (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N).filter
    (fun x => IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N)
lemma hurwitz_eq_sum (N : ℤ) (hN : N ≠ 0) :
    hurwitz N = ∑ x ∈ redForms N, hurwitzWeight x.1 x.2.1 x.2.2 := by
  unfold hurwitz redForms
  rw [ite_eq_right hN]
lemma mem_redForms (N : ℤ) (hN : 0 < N) (g : QF) :
    g ∈ redForms N ↔ IsReducedForm g.1 g.2.1 g.2.2 ∧ 4 * g.1 * g.2.2 - g.2.1 ^ 2 = N := by
  unfold redForms
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨A, B, C⟩ := g
    have hr := (isReducedForm_iff _ _ _).1 h.1
    obtain ⟨h0, h1, h2, h3, h4⟩ := hr
    have e := h.2
    simp only at h0 h1 h2 h3 h4 e
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ⟨?_, ?_⟩, ⟨by omega, ?_⟩⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
lemma parity_of_disc (A B C t n : ℤ) (h : 4 * A * C - B ^ 2 = 4 * n - t ^ 2) :
    (t - B) % 2 = 0 := by
  have hab : (t - B) * (t + B) = 4 * (n - A * C) := by linear_combination h
  by_contra hodd
  have h1 : Odd (t - B) := by
    rw [Int.odd_iff]; omega
  have h2 : Odd (t + B) := by
    have : t + B = (t - B) + 2 * B := by ring
    rw [this]; exact h1.add_even (even_two_mul _)
  have h3 := h1.mul h2
  rw [hab] at h3
  exact (Int.not_even_iff_odd.2 h3) ⟨2 * (n - A * C), by ring⟩
lemma disc_formOf (M : Mat2) :
    (formOf M).2.1 ^ 2 - 4 * (formOf M).1 * (formOf M).2.2 = M.trace ^ 2 - 4 * M.det := by
  simp only [formOf, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
lemma core_pos (n t : ℕ) (M : Mat2) (hdet : M.det = n) (htr : M.trace = t) (hpos : 0 < M 1 0)
    (hlt : (t : ℤ) ^ 2 < 4 * n) :
    ∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t g) M := by
  have hD : (formOf M).2.1 ^ 2 - 4 * (formOf M).1 * (formOf M).2.2 < 0 := by
    rw [disc_formOf, hdet, htr]; linarith
  obtain ⟨γ, hγ⟩ := exists_reduced _ (formOf M) rfl hpos hD
  set g := fAct (formOf M) γ with hg
  have hdisc : g.2.1 ^ 2 - 4 * g.1 * g.2.2 = (t : ℤ) ^ 2 - 4 * n := by
    rw [hg, disc_fAct, disc_formOf, hdet, htr]
  have hpar := parity_of_disc g.1 g.2.1 g.2.2 t n (by linarith)
  refine ⟨g, (mem_redForms _ (by linarith) g).2 ⟨hγ, by linarith⟩, ?_⟩
  set M' : Mat2 := (γ⁻¹ : SL2Z).1 * M * γ.1 with hM'
  have hf : formOf M' = g := formOf_conj γ M
  have htr' : M'.trace = t := by rw [hM', trace_conj, htr]
  have hM'eq : matOf t g = M' := by
    rw [← htr', ← hf, matOf_formOf]
  rw [hM'eq]
  exact PMConj_of_mul_eq γ (mul_eq_of_conj γ hM').symm
lemma core_neg (n t : ℕ) (M : Mat2) (hdet : M.det = n) (htr : M.trace = t) (hneg : M 1 0 < 0)
    (hlt : (t : ℤ) ^ 2 < 4 * n) :
    ∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t (negF g)) M := by
  have hpos : 0 < (negF (formOf M)).1 := by simp only [negF, formOf]; omega
  have hD : (negF (formOf M)).2.1 ^ 2 - 4 * (negF (formOf M)).1 * (negF (formOf M)).2.2 < 0 := by
    have := disc_formOf M
    simp only [negF] at hpos ⊢
    rw [hdet, htr] at this
    nlinarith
  obtain ⟨γ, hγ⟩ := exists_reduced _ (negF (formOf M)) rfl hpos hD
  set g := fAct (negF (formOf M)) γ with hg
  have hgneg : fAct (formOf M) γ = negF g := by
    rw [hg, fAct_neg]; simp [negF]
  have hdisc : g.2.1 ^ 2 - 4 * g.1 * g.2.2 = (t : ℤ) ^ 2 - 4 * n := by
    have := disc_fAct (negF (formOf M)) γ
    rw [← hg] at this
    rw [this]
    simp only [negF]
    have := disc_formOf M
    rw [hdet, htr] at this
    nlinarith
  have hpar := parity_of_disc g.1 g.2.1 g.2.2 t n (by linarith)
  refine ⟨g, (mem_redForms _ (by linarith) g).2 ⟨hγ, by linarith⟩, ?_⟩
  set M' : Mat2 := (γ⁻¹ : SL2Z).1 * M * γ.1 with hM'
  have hf : formOf M' = negF g := by rw [formOf_conj, hgneg]
  have htr' : M'.trace = t := by rw [hM', trace_conj, htr]
  have hM'eq : matOf t (negF g) = M' := by
    rw [← htr', ← hf, matOf_formOf]
  rw [hM'eq]
  exact PMConj_of_mul_eq γ (mul_eq_of_conj γ hM').symm
lemma formOf_neg (X : Mat2) : formOf (-X) = negF (formOf X) := by
  simp only [formOf, negF, Matrix.neg_apply]
  refine Prod.ext rfl (Prod.ext (by ring) (by ring))
lemma pos_of_act (g : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2) (γ : SL2Z) :
    0 < (fAct g γ).1 := by
  obtain ⟨A, B, C⟩ := g
  have hA := ((isReducedForm_iff _ _ _).1 hg).1
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hne : γ.1 0 0 ≠ 0 ∨ γ.1 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hdet; simp at hdet
  have h1 := red_lower A B C (γ.1 0 0) (γ.1 1 0) hg
  have h2 := sq_sub_abs_ge_one _ _ hne
  simp only [fAct, fval] at h1 ⊢
  nlinarith
lemma red_unique (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (γ : SL2Z) (h : fAct g γ = g') : g' = g := by
  have := key_fAct g hg γ (by rw [h]; exact hg')
  rw [← h]; exact this.1
lemma inj_pp (t : ℤ) (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (hp : (t - g.2.1) % 2 = 0) (hp' : (t - g'.2.1) % 2 = 0)
    (h : PMConj (matOf t g) (matOf t g')) : g = g' := by
  obtain ⟨γ, hγ | hγ⟩ := h
  · have := congrArg formOf hγ
    rw [formOf_matOf t g' hp', formOf_conj, formOf_matOf t g hp] at this
    exact (red_unique g g' hg hg' γ this.symm).symm
  · have := congrArg formOf hγ
    rw [formOf_matOf t g' hp', formOf_neg, formOf_conj, formOf_matOf t g hp] at this
    have h1 := pos_of_act g hg γ
    have h2 := ((isReducedForm_iff _ _ _).1 hg').1
    rw [this] at h2
    simp only [negF] at h2
    omega
lemma inj_nn (t : ℤ) (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (hp : (t - g.2.1) % 2 = 0) (hp' : (t - g'.2.1) % 2 = 0)
    (h : PMConj (matOf t (negF g)) (matOf t (negF g'))) : g = g' := by
  have hp1 : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
  have hp1' : (t - (negF g').2.1) % 2 = 0 := by simp only [negF]; omega
  obtain ⟨γ, hγ | hγ⟩ := h
  · have := congrArg formOf hγ
    rw [formOf_matOf t _ hp1', formOf_conj, formOf_matOf t _ hp1, fAct_neg] at this
    have h2 : g' = fAct g γ := by
      have := congrArg negF this
      simpa [negF] using this
    exact (red_unique g g' hg hg' γ h2.symm).symm
  · have := congrArg formOf hγ
    rw [formOf_matOf t _ hp1', formOf_neg, formOf_conj, formOf_matOf t _ hp1, fAct_neg] at this
    have h1 := pos_of_act g hg γ
    have h2 := ((isReducedForm_iff _ _ _).1 hg').1
    have h3 := congrArg Prod.fst this
    simp only [negF] at h3
    omega
lemma no_pn (t : ℤ) (ht : t ≠ 0) (g g' : QF) (hg : IsReducedForm g.1 g.2.1 g.2.2)
    (hg' : IsReducedForm g'.1 g'.2.1 g'.2.2) (hp : (t - g.2.1) % 2 = 0) (hp' : (t - g'.2.1) % 2 = 0)
    (h : PMConj (matOf t g) (matOf t (negF g'))) : False := by
  have hp1' : (t - (negF g').2.1) % 2 = 0 := by simp only [negF]; omega
  obtain ⟨γ, hγ | hγ⟩ := h
  · have := congrArg formOf hγ
    rw [formOf_matOf t _ hp1', formOf_conj, formOf_matOf t g hp] at this
    have h1 := pos_of_act g hg γ
    have h2 := ((isReducedForm_iff _ _ _).1 hg').1
    have h3 := congrArg Prod.fst this
    simp only [negF] at h3
    omega
  · have := congrArg Matrix.trace hγ
    rw [trace_matOf t _ hp1', Matrix.trace_neg, trace_conj, trace_matOf t g hp] at this
    omega
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.EllTotal
section
section
namespace RamanujanPetersson
open Finset
lemma exists_rep (n t : ℕ) (hlt : (t : ℤ) ^ 2 < 4 * n) (M : Mat2) (hdet : M.det = n)
    (htr : M.trace = t) :
    (∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t g) M) ∨
      (∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t (negF g)) M) := by
  have hne : M 1 0 ≠ 0 := by
    intro h0
    have := disc_formOf M
    rw [hdet, htr] at this
    simp only [formOf, h0] at this
    nlinarith [sq_nonneg (M 1 1 - M 0 0)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (core_neg n t M hdet htr h hlt)
  · exact Or.inl (core_pos n t M hdet htr h hlt)
lemma pm_neg (r : Mat2) : PMConj r (-r) := ⟨1, Or.inr (by simp)⟩
lemma matOf_zero_neg (g : QF) (h : (0 - g.2.1) % 2 = 0) : matOf 0 (negF g) = -(matOf 0 g) := by
  apply mat2_eq_of_entries <;>
    simp only [matOf, negF, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one] <;> omega
theorem ell_total (n t : ℕ) (_hn : 1 ≤ n) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∃ R : Finset Mat2, (∀ r ∈ R, r.det = n ∧ r.trace.natAbs = t) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = t → ∃ r ∈ R, PMConj r M) ∧
      (∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') ∧
      ∑ r ∈ R, pzWeight r =
        if t = 0 then -hurwitz (4 * n) else -2 * hurwitz (4 * n - (t : ℤ) ^ 2) := by
  set N : ℤ := 4 * n - (t : ℤ) ^ 2 with hNdef
  have hN : 0 < N := by omega
  have hfacts : ∀ g ∈ redForms N, IsReducedForm g.1 g.2.1 g.2.2 ∧
      g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0 ∧ 4 * g.1 * g.2.2 - g.2.1 ^ 2 = 4 * n - t ^ 2 ∧
      (t - g.2.1) % 2 = 0 := by
    intro g hg
    rw [mem_redForms N hN] at hg
    exact ⟨hg.1, by linarith [hg.2], hg.2, parity_of_disc _ _ _ t n hg.2⟩
  have hdetp : ∀ g ∈ redForms N, (matOf t g).det = n := by
    intro g hg
    obtain ⟨_, _, h3, h4⟩ := hfacts g hg
    have := det_matOf t g h4
    linarith
  have hdetm : ∀ g ∈ redForms N, (matOf t (negF g)).det = n := by
    intro g hg
    obtain ⟨_, _, h3, h4⟩ := hfacts g hg
    have h5 : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
    have := det_matOf t (negF g) h5
    have e : (negF g).2.1 ^ 2 - 4 * (negF g).1 * (negF g).2.2 = g.2.1 ^ 2 - 4 * g.1 * g.2.2 := by
      simp only [negF]; ring
    rw [e] at this
    linarith
  have htrp : ∀ g ∈ redForms N, (matOf t g).trace = t := fun g hg =>
    trace_matOf t g (hfacts g hg).2.2.2
  have htrm : ∀ g ∈ redForms N, (matOf t (negF g)).trace = t := by
    intro g hg
    have h4 := (hfacts g hg).2.2.2
    exact trace_matOf t (negF g) (by simp only [negF]; omega)
  have hinjp : Set.InjOn (matOf t) (redForms N : Set QF) := by
    intro g hg g' hg' heq
    have h1 := (hfacts g hg).2.2.2
    have h2 := (hfacts g' hg').2.2.2
    have := congrArg formOf heq
    rwa [formOf_matOf t g h1, formOf_matOf t g' h2] at this
  have hinjm : Set.InjOn (fun g => matOf t (negF g)) (redForms N : Set QF) := by
    intro g hg g' hg' heq
    have h1 := (hfacts g hg).2.2.2
    have h2 := (hfacts g' hg').2.2.2
    have := congrArg formOf heq
    simp only at this
    rw [formOf_matOf t _ (by simp only [negF]; omega),
      formOf_matOf t _ (by simp only [negF]; omega)] at this
    have := congrArg negF this
    simpa [negF] using this
  have hsump : ∑ r ∈ (redForms N).image (matOf t), pzWeight r = -hurwitz N := by
    rw [Finset.sum_image hinjp, hurwitz_eq_sum N hN.ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    exact pzWeight_matOf_red t g h1 h4 h2
  have hsumm : ∑ r ∈ (redForms N).image (fun g => matOf t (negF g)), pzWeight r = -hurwitz N := by
    rw [Finset.sum_image hinjm, hurwitz_eq_sum N hN.ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    exact pzWeight_matOf_neg t g h1 h4 h2
  by_cases ht : t = 0
  · subst ht
    simp only [Nat.cast_zero] at hfacts hdetp hdetm htrp htrm hinjp hinjm hsump hsumm h hNdef
    refine ⟨(redForms N).image (matOf 0), ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      refine ⟨hdetp g hg, ?_⟩
      rw [htrp g hg]; simp
    · intro M hdet htr
      have htr0 : M.trace = ((0 : ℕ) : ℤ) := by simpa using htr
      have key : ∀ M : Mat2, M.det = n → M.trace = ((0 : ℕ) : ℤ) →
          ∃ g ∈ redForms N, PMConj (matOf 0 g) M := by
        intro M hdet htr0
        rcases exists_rep n 0 (by simpa using h) M hdet htr0 with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
        · exact ⟨g, hg, by simpa using hc⟩
        · refine ⟨g, hg, ?_⟩
          have h4 := (hfacts g hg).2.2.2
          have := matOf_zero_neg g h4
          have hc' : PMConj (matOf 0 g) (matOf 0 (negF g)) := by
            rw [this]; exact pm_neg _
          exact hc'.trans (by simpa using hc)
      obtain ⟨g, hg, hc⟩ := key M hdet htr0
      exact ⟨matOf 0 g, Finset.mem_image.2 ⟨g, hg, rfl⟩, hc⟩
    · intro r hr r' hr' hconj
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
      have := inj_pp 0 g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
        (hfacts g' hg').2.2.2 hconj
      rw [this]
    · simp only [ite_true]
      rw [hsump, hNdef]; norm_num
  · have hdisj : Disjoint ((redForms N).image (matOf t))
        ((redForms N).image (fun g => matOf t (negF g))) := by
      rw [Finset.disjoint_left]
      intro r hr hr'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨g', hg', hgg⟩ := Finset.mem_image.1 hr'
      have h1 := congrArg (fun X : Mat2 => X 1 0) hgg
      simp only [matOf, negF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h1
      have a1 := ((isReducedForm_iff _ _ _).1 (hfacts g hg).1).1
      have a2 := ((isReducedForm_iff _ _ _).1 (hfacts g' hg').1).1
      omega
    refine ⟨(redForms N).image (matOf t) ∪ (redForms N).image (fun g => matOf t (negF g)),
      ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_union.1 hr with hr | hr
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetp g hg, by rw [htrp g hg]; simp⟩
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetm g hg, by rw [htrm g hg]; simp⟩
    · intro M hdet htr
      have key : ∀ M : Mat2, M.det = n → M.trace = t → ∃ r ∈ (redForms N).image (matOf t) ∪
          (redForms N).image (fun g => matOf t (negF g)), PMConj r M := by
        intro M hdet htr
        rcases exists_rep n t h M hdet htr with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
        · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.2 ⟨g, hg, rfl⟩), hc⟩
        · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩), hc⟩
      rcases Int.natAbs_eq_iff.1 htr with h1 | h1
      · exact key M hdet h1
      · obtain ⟨r, hr, hc⟩ := key (-M) (by rw [Matrix.det_neg]; simpa using hdet)
          (by rw [Matrix.trace_neg, h1]; simp)
        exact ⟨r, hr, by simpa using hc.neg_right⟩
    · intro r hr r' hr' hconj
      rcases Finset.mem_union.1 hr with hr | hr <;> rcases Finset.mem_union.1 hr' with hr' | hr'
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        rw [inj_pp t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
          (hfacts g' hg').2.2.2 hconj]
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        exact (no_pn t (by exact_mod_cast ht) g g' (hfacts g hg).1 (hfacts g' hg').1
          (hfacts g hg).2.2.2 (hfacts g' hg').2.2.2 hconj).elim
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        exact (no_pn t (by exact_mod_cast ht) g' g (hfacts g' hg').1 (hfacts g hg).1
          (hfacts g' hg').2.2.2 (hfacts g hg).2.2.2 hconj.symm).elim
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        rw [inj_nn t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
          (hfacts g' hg').2.2.2 hconj]
    · simp only [ht, ite_false]
      rw [Finset.sum_union hdisj, hsump, hsumm]
      ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.ClassNumberHD
section
section
namespace RamanujanPetersson
open Finset
lemma hurwitzExt_of_nonneg {D : ℤ} (h : 0 ≤ D) : hurwitzExt D = hurwitz D := by
  simp [hurwitzExt, h]
lemma pzWeight_ne_zero_cases (M : Mat2) (h : pzWeight M ≠ 0) :
    (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) ∨ M.trace ^ 2 - 4 * M.det < 0 ∨
      (0 < M.trace ^ 2 - 4 * M.det ∧ IsSquare (M.trace ^ 2 - 4 * M.det)) := by
  simp only [pzWeight] at h
  by_cases h1 : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1
  · exact Or.inl h1
  rw [ite_eq_right h1] at h
  by_cases h2 : M.trace ^ 2 - 4 * M.det < 0
  · exact Or.inr (Or.inl h2)
  rw [ite_eq_right h2] at h
  by_cases h3 : 0 < M.trace ^ 2 - 4 * M.det ∧ IsSquare (M.trace ^ 2 - 4 * M.det)
  · exact Or.inr (Or.inr h3)
  rw [ite_eq_right h3] at h
  exact absurd rfl h
open Classical in
theorem classSum_hurwitzExt (n : ℕ) (hn : 1 ≤ n) (S : Finset Mat2) (c : Mat2 → ℚ)
    (hS : ∀ M ∈ S, M.det = n)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀) (t : ℕ) :
    ∑ M ∈ S with M.trace.natAbs = t, c M =
      if t = 0 then -hurwitzExt (4 * n) else -2 * hurwitzExt (4 * n - (t : ℤ) ^ 2) := by
  obtain ⟨T, hT⟩ : ∃ T : Mat2 → Prop, T = fun M => M.det = (n : ℤ) ∧ M.trace.natAbs = t := ⟨_, rfl⟩
  have hTc : ∀ M N, T M → PMConj M N → T N := fun M N hM hMN => by
    subst hT
    exact ⟨by rw [hMN.det_eq, hM.1], by rw [hMN.trace_natAbs_eq, hM.2]⟩
  have hfilt : S.filter (fun M => M.trace.natAbs = t) = S.filter T := by
    ext M
    simp only [Finset.mem_filter, hT]
    exact ⟨fun h => ⟨h.1, hS M h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hD : ∀ M, T M → M.trace ^ 2 - 4 * M.det = (t : ℤ) ^ 2 - 4 * n := by
    intro M hM
    subst hT
    rw [hM.1, ← hM.2, Int.natAbs_sq]
  rw [hfilt]
  rcases lt_trichotomy ((t : ℤ) ^ 2 - 4 * n) 0 with hneg | hzero | hpos
  · obtain ⟨R, hR1, hR2, hR3, hR4⟩ := ell_total n t hn (by linarith)
    refine (glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc R
      (fun r hr => by subst hT; exact hR1 r hr)
      (fun M hM _ => by subst hT; exact hR2 M hM.1 hM.2) hR3).trans ?_
    rw [hR4]
    by_cases ht : t = 0
    · subst ht; simp [hurwitzExt_of_nonneg (show (0 : ℤ) ≤ 4 * n by omega)]
    · simp only [ht, ite_false]
      rw [hurwitzExt_of_nonneg (by linarith)]
  · have ht0 : t ≠ 0 := by
      rintro rfl
      have : (n : ℤ) = 0 := by simpa using hzero
      omega
    have h2 : (2 : ℕ) ∣ t := by
      apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n := 2)
      have : t ^ 2 = 4 * n := by exact_mod_cast (by linarith : (t : ℤ) ^ 2 = 4 * n)
      rw [this]; exact ⟨2 * n, by ring⟩
    obtain ⟨s, rfl⟩ := h2
    have hns : (n : ℤ) = (s : ℤ) * s := by push_cast at hzero; nlinarith
    set r : Mat2 := !![(s : ℤ), 0; 0, s] with hr
    have hrw : pzWeight r = 1 / 6 := by simp [pzWeight, hr]
    have hrT : T r := by
      subst hT
      refine ⟨?_, ?_⟩
      · simp [hr, Matrix.det_fin_two, hns]
      · simp [hr, Matrix.trace_fin_two]; omega
    have key := glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc {r}
      (by simpa using hrT) (by
        intro M hM hw
        refine ⟨r, by simp, ?_⟩
        rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt
        · obtain ⟨h01, h10, h00⟩ := hsc
          have hdet : M.det = (n : ℤ) := by subst hT; exact hM.1
          have hM' : M = !![M 0 0, 0; 0, M 0 0] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
          rw [Matrix.det_fin_two, h01, h10] at hdet
          have hm : M 0 0 * M 0 0 = (s : ℤ) * s := by
            rw [← hns, ← hdet, ← h00]; ring
          generalize M 0 0 = m at hM' hm
          subst hM'
          rcases mul_self_eq_mul_self_iff.1 hm with hm | hm
          · exact ⟨1, Or.inl (by simp [hr, hm])⟩
          · refine ⟨1, Or.inr ?_⟩
            simp [hr, hm]
        · rw [hD M hM] at hlt; linarith
        · rw [hD M hM] at hgt; linarith [hgt.1])
      (by simp)
    rw [key]
    simp only [Finset.sum_singleton, hrw, ht0, ite_false]
    have : (4 * (n : ℤ) - ((2 * s : ℕ) : ℤ) ^ 2) = 0 := by linarith
    rw [this, hurwitzExt_of_nonneg le_rfl]
    simp [hurwitz]
    norm_num
  · have ht0 : t ≠ 0 := by
      rintro rfl
      simp at hpos; omega
    by_cases hsq : IsSquare ((t : ℤ) ^ 2 - 4 * n)
    · obtain ⟨r, hr⟩ := hsq
      have hu : 0 < r.natAbs := by
        rcases Nat.eq_zero_or_pos r.natAbs with h | h
        · exfalso
          have : r = 0 := Int.natAbs_eq_zero.1 h
          subst this; simp at hr; linarith
        · exact h
      have hu2 : (t : ℤ) ^ 2 - 4 * n = (r.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, hr]; ring
      obtain ⟨R, hR1, hR2, hR3, hR4⟩ := hyp_total n t r.natAbs hn hu hu2
      have key := glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc R
        (fun r hr => by subst hT; exact hR1 r hr)
        (fun M hM _ => by subst hT; exact hR2 M hM.1 hM.2) hR3
      rw [key, hR4]
      simp only [ht0, ite_false]
      have h1 : ¬ (0 : ℤ) ≤ 4 * n - (t : ℤ) ^ 2 := by linarith
      have h2 : IsSquare (-(4 * (n : ℤ) - (t : ℤ) ^ 2)) := ⟨r, by rw [← hr]; ring⟩
      have h3 : -(4 * (n : ℤ) - (t : ℤ) ^ 2) = r * r := by rw [← hr]; ring
      rw [hurwitzExt, ite_eq_right h1, ite_eq_left h2, h3, Int.sqrt_eq]
      have h4 : ((r.natAbs : ℕ) : ℚ) = |(r : ℚ)| := by
        simp [Nat.cast_natAbs]
      push_cast
      rw [← h4]
      ring
    · have key := glue_sum n S c hS hC T (fun M hM => by subst hT; exact hM.1) hTc ∅
        (by simp) (by
          intro M hM hw
          exfalso
          rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt
          · obtain ⟨h01, h10, h00⟩ := hsc
            have : M.trace ^ 2 - 4 * M.det = 0 := by
              rw [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, h00]; ring
            rw [hD M hM] at this; linarith
          · rw [hD M hM] at hlt; linarith
          · rw [hD M hM] at hgt; exact hsq hgt.2) (by simp)
      rw [key]
      simp only [ht0, ite_false, Finset.sum_empty]
      have h1 : ¬ (0 : ℤ) ≤ 4 * n - (t : ℤ) ^ 2 := by linarith
      have h2 : ¬ IsSquare (-(4 * (n : ℤ) - (t : ℤ) ^ 2)) := by
        rwa [show -(4 * (n : ℤ) - (t : ℤ) ^ 2) = (t : ℤ) ^ 2 - 4 * n by ring]
      rw [hurwitzExt, ite_eq_right h1, ite_eq_right h2]; ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.EllipticCurve.SymTrace
section
section
namespace RamanujanPetersson
theorem symTrace_eq_sum (k : ℕ) (a q : ℤ) (α β : ℂ) (hs : α + β = a) (hp : α * β = q) :
    (symTrace k a q : ℂ) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) := by
  have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 2), α ^ i * β ^ (k + 1 - i)
      = β * ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) + α ^ (k + 1) := by
    intro k
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : k + 1 - i = (k - i) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this]; ring
    · simp
  have key : ∀ k : ℕ, (symTrace k a q : ℂ) = ∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i) ∧
      (symTrace (k + 1) a q : ℂ) = ∑ i ∈ Finset.range (k + 2), α ^ i * β ^ (k + 1 - i) := by
    intro k
    induction k with
    | zero => simp [symTrace, Finset.sum_range_succ, ← hs, add_comm]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : (symTrace (k + 2) a q : ℂ) = a * symTrace (k + 1) a q - q * symTrace k a q := by
        simp [symTrace]
      rw [e, ih.1, ih.2, ← hs, ← hp, h1 (k + 1), h1 k]
      ring
  exact (key k).1
theorem symTrace_neg_of_even (k : ℕ) (hk : Even k) (a q : ℤ) :
    symTrace k (-a) q = symTrace k a q := by
  obtain ⟨m, rfl⟩ := hk
  have key : ∀ n : ℕ, symTrace n (-a) q = (-1) ^ n * symTrace n a q := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [symTrace]
    | one => simp [symTrace]
    | more n ih1 ih2 =>
      simp only [symTrace]
      rw [ih1, ih2]; ring
  rw [key]; simp [← two_mul, pow_mul]
theorem abs_symTrace_le (k : ℕ) (a q : ℤ) (hq : 0 ≤ q) (ha : a ^ 2 ≤ 4 * q) :
    |(symTrace k a q : ℝ)| ≤ (k + 1) * (q : ℝ) ^ ((k : ℝ) / 2) := by
  set s : ℝ := Real.sqrt (4 * q - a ^ 2) with hsdef
  have hs2 : s ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    rw [hsdef, Real.sq_sqrt]
    have : ((a : ℝ)) ^ 2 ≤ 4 * q := by exact_mod_cast ha
    linarith
  set α : ℂ := ((a : ℂ) + s * Complex.I) / 2
  set β : ℂ := ((a : ℂ) - s * Complex.I) / 2
  have hsum : α + β = (a : ℂ) := by simp only [α, β]; ring
  have hprod : α * β = (q : ℂ) := by
    have h : (s : ℂ) ^ 2 = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by exact_mod_cast hs2
    simp only [α, β]
    linear_combination (1 / 4 : ℂ) * h + (-(s : ℂ) ^ 2 / 4) * Complex.I_sq
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hαn : ‖α‖ = Real.sqrt q := by
    rw [← Real.sqrt_sq (norm_nonneg α), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [α, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    norm_num
    nlinarith [hs2]
  have hβn : ‖β‖ = Real.sqrt q := by
    rw [← Real.sqrt_sq (norm_nonneg β), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [β, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    norm_num
    nlinarith [hs2]
  have h := symTrace_eq_sum k a q α β hsum hprod
  have hb : |(symTrace k a q : ℝ)| = ‖(symTrace k a q : ℂ)‖ := by
    rw [← Complex.ofReal_intCast]; simp []
  rw [hb, h]
  calc ‖∑ i ∈ Finset.range (k + 1), α ^ i * β ^ (k - i)‖
      ≤ ∑ i ∈ Finset.range (k + 1), ‖α ^ i * β ^ (k - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (k + 1), Real.sqrt q ^ k := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [norm_mul, norm_pow, norm_pow, hαn, hβn, ← pow_add]
        congr 1; have := Finset.mem_range.1 hi; omega
    _ = (k + 1) * (q : ℝ) ^ ((k : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul hq']
        push_cast; ring_nf
end RamanujanPetersson
end
end
