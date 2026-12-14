import Mathlib

/-!
# A one-variable quadratic character estimate

The auxiliary polynomial argument below is used over every extension field.
Only the quadratic case is needed for the power sums of a one-dimensional section.
-/

section

/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/
/- Adapted from CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum,
   cslib-community/cslib-frontier at 475f7e0432519773d2c0640a8f48506afcaa7f35.
   Quadratic case only. Replaced the custom degree tactic by explicit proofs. -/

namespace TgfqtLongProof.Stepanov
open Finset Polynomial
namespace Polynomial

private theorem natCast_choose_char_pow_mul {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (i c b : ℕ) :
    (((p ^ i * c).choose b : ℕ) : R) =
      if p ^ i ∣ b then ((c.choose (b / p ^ i) : ℕ) : R) else 0 := by
  have hp_pos : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  have hbase : (X : R[X]) ^ (p ^ i) + 1 = (X + 1 : R[X]) ^ (p ^ i) := by
    simpa only [one_pow] using (add_pow_char_pow (X : R[X]) 1 p i).symm
  have hpoly : expand R (p ^ i) ((X + 1 : R[X]) ^ c) = (X + 1 : R[X]) ^ (p ^ i * c) := by
    rw [map_pow, map_add, expand_X, map_one, hbase, ← pow_mul]
  have hcoeff := congrArg (fun P : R[X] => P.coeff b) hpoly
  rw [coeff_expand hp_pos, coeff_X_add_one_pow] at hcoeff
  symm
  simpa only [coeff_X_add_one_pow] using hcoeff

/-- In characteristic `p`, the `b`-th Hasse derivative of `expand R (p ^ i) f` vanishes unless
`p ^ i ∣ b`, in which case it equals `expand R (p ^ i) (hasseDeriv (b / p ^ i) f)`. -/
theorem hasseDeriv_expand_char_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (i b : ℕ) (f : R[X]) :
    hasseDeriv b (expand R (p ^ i) f) =
      if p ^ i ∣ b then expand R (p ^ i) (hasseDeriv (b / p ^ i) f) else 0 := by
  have hp_pos : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  by_cases hpb : p ^ i ∣ b
  · rw [ite_eq_left hpb]
    ext m
    rw [hasseDeriv_coeff, coeff_expand hp_pos, coeff_expand hp_pos]
    by_cases hpm : p ^ i ∣ m
    · obtain ⟨k, rfl⟩ := hpb
      obtain ⟨j, rfl⟩ := hpm
      have hpmb : p ^ i ∣ p ^ i * j + p ^ i * k := dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
      have hsum : p ^ i * j + p ^ i * k = p ^ i * (j + k) := (Nat.mul_add (p ^ i) j k).symm
      rw [ite_eq_left hpmb, ite_eq_left (dvd_mul_right _ _), hsum,
        Nat.mul_div_cancel_left _ hp_pos, Nat.mul_div_cancel_left _ hp_pos,
        Nat.mul_div_cancel_left _ hp_pos, natCast_choose_char_pow_mul,
        ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp_pos, hasseDeriv_coeff]
    · have hnotmb : ¬(p ^ i ∣ m + b) := fun hmb => hpm ((Nat.dvd_add_iff_left hpb).mpr hmb)
      rw [ite_eq_right hnotmb, ite_eq_right hpm, mul_zero]
  · rw [ite_eq_right hpb]
    ext m
    rw [hasseDeriv_coeff, coeff_expand hp_pos, coeff_zero]
    by_cases hpmb : p ^ i ∣ m + b
    · obtain ⟨c, hc⟩ := hpmb
      rw [ite_eq_left ⟨c, hc⟩, hc, natCast_choose_char_pow_mul, ite_eq_right hpb, zero_mul]
    · rw [ite_eq_right hpmb, mul_zero]

end Polynomial
open Polynomial
namespace FiniteField

/-! ### Shared polynomial-method primitives -/

private theorem card_le_mul_sqrt_of_le_sq {q C : ℕ} (hq : q ≤ C ^ 2) :
    (q : ℝ) ≤ (C : ℝ) * Real.sqrt q := by
  have hsqrt_le : Real.sqrt q ≤ (C : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg C)]
    exact_mod_cast hq
  calc (q : ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
    _ ≤ (C : ℝ) * Real.sqrt q := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg q)

private theorem hasseDeriv_expand_card_eq_zero {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k < Fintype.card F) (a : F[X]) :
    hasseDeriv k (expand F (Fintype.card F) a) = 0 := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  rw [hn, hasseDeriv_expand_char_pow, ite_eq_right]
  rw [← hn]
  exact Nat.not_dvd_of_pos_of_lt hk1 hkq

private theorem hasseDeriv_expand_card_mul {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hkq : k < Fintype.card F) (a g : F[X]) :
    hasseDeriv k (expand F (Fintype.card F) a * g) =
      expand F (Fintype.card F) a * hasseDeriv k g := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, k)]
  · simp only [hasseDeriv_zero, LinearMap.id_apply]
  · intro ij hij hne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have hij1_ne : ij.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
    have hij1_pos : 1 ≤ ij.1 := by omega
    have hij1_lt : ij.1 < Fintype.card F := by omega
    rw [hasseDeriv_expand_card_eq_zero hij1_pos hij1_lt, zero_mul]
  · intro hnot
    exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add k)) hnot

private theorem eval_expand_card {F : Type*} [Field F] [Fintype F] (a : F[X]) (x : F) :
    (expand F (Fintype.card F) a).eval x = a.eval x := by
  rw [expand_eval, FiniteField.pow_card]

private theorem taylor_expand_card {F : Type*} [Field F] [Fintype F] (α : F) (a : F[X]) :
    taylor α (expand F (Fintype.card F) a) = expand F (Fintype.card F) (taylor α a) := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F p
  have hpow : (X + C α : F[X]) ^ Fintype.card F = X ^ Fintype.card F + C α := by
    rw [hn, add_pow_char_pow _ _ p n, ← C_pow, ← hn, FiniteField.pow_card]
  rw [taylor_apply, expand_eq_comp_X_pow, comp_assoc, X_pow_comp, hpow,
    expand_eq_comp_X_pow, taylor_apply, comp_assoc, add_comp, X_comp, C_comp]

private theorem exists_hasseDeriv_pow_term {R : Type*} [CommRing R] {f : R[X]} {t N k : ℕ}
    (hf : f.natDegree ≤ t) (hkN : k + 1 ≤ N)
    (ih : ∀ {j : ℕ}, j ≤ N →
      ∃ U : R[X], hasseDeriv j (f ^ N) = f ^ (N - j) * U ∧ U.natDegree ≤ j * t)
    (ij : ℕ × ℕ) (hij : ij.1 + ij.2 = k + 1) :
    ∃ W : R[X], hasseDeriv ij.1 (f ^ N) * hasseDeriv ij.2 f = f ^ (N + 1 - (k + 1)) * W ∧
      W.natDegree ≤ (k + 1) * t := by
  obtain ⟨U₁, hU₁, hdeg₁⟩ := ih (by omega : ij.1 ≤ N)
  by_cases hij2 : ij.2 = 0
  · refine ⟨U₁, ?_, hdeg₁.trans (Nat.mul_le_mul_right t (by omega))⟩
    have hexp : N - ij.1 + 1 = N + 1 - (k + 1) := by omega
    rw [hU₁, hij2, hasseDeriv_zero, LinearMap.id_apply, ← hexp, pow_succ]
    ring
  · refine ⟨f ^ (ij.2 - 1) * U₁ * hasseDeriv ij.2 f, ?_, ?_⟩
    · have hexp : N - ij.1 = (N + 1 - (k + 1)) + (ij.2 - 1) := by omega
      rw [hU₁, hexp, pow_add]
      ring
    · have hdeg_hd : (hasseDeriv ij.2 f).natDegree ≤ t :=
        (natDegree_hasseDeriv_le f ij.2).trans ((Nat.sub_le _ _).trans hf)
      have h : (ij.2 - 1) + ij.1 + 1 = k + 1 := by omega
      refine natDegree_mul_le.trans ((Nat.add_le_add
        (natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hf)) hdeg₁)) hdeg_hd).trans ?_)
      rw [← h]
      exact le_of_eq (by ring)

private theorem exists_hasseDeriv_pow {R : Type*} [CommRing R] (f : R[X]) {t : ℕ}
    (hf : f.natDegree ≤ t) :
    ∀ {N k : ℕ}, k ≤ N →
      ∃ U : R[X], hasseDeriv k (f ^ N) = f ^ (N - k) * U ∧ U.natDegree ≤ k * t
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨1, by simp, by simp⟩
  | N + 1, 0, _ => ⟨1, by simp, by simp⟩
  | N + 1, k + 1, hk => by
    by_cases hkN : k + 1 ≤ N
    · rw [pow_succ, hasseDeriv_mul]
      have hterm : ∀ ij : ℕ × ℕ, ∃ W : R[X],
          (ij ∈ HasAntidiagonal.antidiagonal (k + 1) →
            hasseDeriv ij.1 (f ^ N) * hasseDeriv ij.2 f = f ^ (N + 1 - (k + 1)) * W ∧
              W.natDegree ≤ (k + 1) * t) := fun ij => by
        by_cases hij : ij ∈ HasAntidiagonal.antidiagonal (k + 1)
        · obtain ⟨W, hW⟩ := exists_hasseDeriv_pow_term hf hkN
            (fun hj => exists_hasseDeriv_pow f hf hj) ij (HasAntidiagonal.mem_antidiagonal.mp hij)
          exact ⟨W, fun _ => hW⟩
        · exact ⟨0, fun h => absurd h hij⟩
      choose W hW using hterm
      refine ⟨∑ ij ∈ HasAntidiagonal.antidiagonal (k + 1), W ij, ?_,
        natDegree_sum_le_of_forall_le _ _ fun ij hij => (hW ij hij).2⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ij hij => (hW ij hij).1
    · obtain rfl : k = N := by omega
      refine ⟨hasseDeriv (k + 1) (f ^ (k + 1)), by simp, ?_⟩
      exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hf)))

private theorem exists_hasseDeriv_mul_pow {R : Type*} [CommRing R] {g f : R[X]}
    {J t N k : ℕ} (hg : g.natDegree < J) (hf : f.natDegree ≤ t) (hk : k ≤ N) :
    ∃ W : R[X], hasseDeriv k (g * f ^ N) = f ^ (N - k) * W ∧ W.natDegree < J + k * t := by
  have hJ_pos : 0 < J := (Nat.zero_le _).trans_lt hg
  rw [hasseDeriv_mul]
  have hterm : ∀ ij : ℕ × ℕ, ∃ W : R[X],
      (ij ∈ HasAntidiagonal.antidiagonal k →
        hasseDeriv ij.1 g * hasseDeriv ij.2 (f ^ N) = f ^ (N - k) * W ∧
          W.natDegree < J + k * t) := fun ij => by
    by_cases hij : ij ∈ HasAntidiagonal.antidiagonal k
    · rw [HasAntidiagonal.mem_antidiagonal] at hij
      obtain ⟨U, hU, hU_deg⟩ := exists_hasseDeriv_pow f hf (by omega : ij.2 ≤ N)
      have hexp : N - ij.2 = (N - k) + ij.1 := by omega
      refine ⟨f ^ ij.1 * U * hasseDeriv ij.1 g, fun _ => ⟨?_, ?_⟩⟩
      · rw [hU, hexp, pow_add]; ring
      · have hdeg_g : (hasseDeriv ij.1 g).natDegree < J :=
          (natDegree_hasseDeriv_le g ij.1).trans_lt ((Nat.sub_le _ _).trans_lt hg)
        refine natDegree_mul_le.trans_lt ((Nat.add_le_add
          (natDegree_mul_le.trans (Nat.add_le_add
            (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hf)) hU_deg))
              (Nat.le_pred_of_lt hdeg_g)).trans_lt ?_)
        rw [← Nat.add_mul, hij, Nat.pred_eq_sub_one]
        omega
    · exact ⟨0, fun h => absurd h hij⟩
  choose W hW using hterm
  have hWdeg (ij) (hij : ij ∈ HasAntidiagonal.antidiagonal k) := (hW ij hij).2
  refine ⟨∑ ij ∈ HasAntidiagonal.antidiagonal k, W ij, ?_, Nat.lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ (n:=J+k*t-1)
      (fun ij hij => Nat.le_pred_of_lt (hWdeg ij hij))) (by omega)⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij hij => (hW ij hij).1

private theorem pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero {R : Type*} [CommRing R]
    {P : R[X]} {x : R} {M : ℕ} (h : ∀ k < M, (hasseDeriv k P).eval x = 0) :
    (X - C x) ^ M ∣ P := by
  have hX : X ^ M ∣ taylor x P := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]
    exact h d hd
  obtain ⟨Q, hQ⟩ := hX
  have hinv : taylor (-x) (taylor x P) = P := by
    rw [taylor_taylor, neg_add_cancel, taylor_zero]
  refine ⟨taylor (-x) Q, ?_⟩
  rw [← hinv, hQ, taylor_mul, taylor_pow, taylor_X, C_neg, sub_eq_add_neg]

private theorem mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero {F : Type*} [Field F]
    {P : F[X]} {S : Finset F} {M : ℕ} (hP : P ≠ 0)
    (h : ∀ x ∈ S, ∀ k < M, (hasseDeriv k P).eval x = 0) :
    M * S.card ≤ P.natDegree := by
  classical
  have hdvd : (∏ x ∈ S, (X - C x) ^ M) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_)
      (fun x hx => pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero (h x hx))
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  have hdeg_prod : (∏ x ∈ S, (X - C x) ^ M).natDegree = M * S.card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C x).pow M]
    simp [Nat.mul_comm]
  exact hdeg_prod ▸ natDegree_le_of_dvd hdvd hP

private theorem exists_ne_zero_ker_poly {F Idx : Type*} [Field F] [Fintype Idx]
    {M D : ℕ} (hD : 0 < D) (hdim : M * D < Fintype.card Idx)
    (Φ : Fin M → Idx → F[X]) (hdeg : ∀ k i, (Φ k i).natDegree < D) :
    ∃ v : Idx → F, (∃ i, v i ≠ 0) ∧ ∀ k : Fin M, ∑ i : Idx, C (v i) * Φ k i = 0 := by
  classical
  let L : (Idx → F) →ₗ[F] (Fin M → Fin D → F) :=
    { toFun := fun v k d => ∑ i : Idx, v i * (Φ k i).coeff (d : ℕ)
      map_add' := fun v w => by ext k d; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext k d; simp [mul_assoc, Finset.mul_sum] }
  have hdom : Module.finrank F (Idx → F) = Fintype.card Idx :=
    Module.finrank_fintype_fun_eq_card F
  have hcod : Module.finrank F (Fin M → Fin D → F) = M * D := by
    simp [Module.finrank_pi_fintype]
  have hrange : Module.finrank F (LinearMap.range L) ≤ M * D :=
    hcod ▸ Submodule.finrank_le (LinearMap.range L)
  have hker_eq := L.finrank_range_add_finrank_ker
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, Nat.add_zero, hdom] at hker_eq
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  rw [LinearMap.mem_ker] at hv_mem
  have hv_ex : ∃ i, v i ≠ 0 := by
    by_contra! hall
    exact hv_ne (funext hall)
  refine ⟨v, hv_ex, fun k => ?_⟩
  have hsum_deg : (∑ i : Idx, C (v i) * Φ k i).natDegree < D := by
    exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=D-1) (fun i _ =>
      (natDegree_C_mul_le _ _).trans (Nat.le_pred_of_lt (hdeg k i)))) (by omega)
  ext m
  rw [coeff_zero]
  by_cases hm : m < D
  · have hval := congrFun (congrFun hv_mem k) ⟨m, hm⟩
    simpa [L, finsetSum_coeff] using hval
  · exact coeff_eq_zero_of_natDegree_lt (hsum_deg.trans_le (Nat.le_of_not_lt hm))

private noncomputable def blockExpand {R : Type*} [CommSemiring R] (q : ℕ) {J : ℕ}
    (c : Fin J → R[X]) : R[X] :=
  ∑ j : Fin J, expand R q (c j) * X ^ (j : ℕ)

private theorem coeff_expand_mul_X_pow {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (a : R[X]) (j : Fin J) (m : ℕ) :
    (expand R q a * X ^ (j : ℕ)).coeff m =
      if m % q = (j : ℕ) then a.coeff (m / q) else 0 := by
  have hj_lt_q : (j : ℕ) < q := j.isLt.trans_le hJq
  rw [coeff_mul_X_pow']
  by_cases hjm : (j : ℕ) ≤ m
  · rw [ite_eq_left hjm, coeff_expand hq]
    by_cases hdiv : q ∣ m - (j : ℕ)
    · obtain ⟨d, hd⟩ := hdiv
      have hm_eq : m = q * d + (j : ℕ) := by omega
      have hmod : m % q = (j : ℕ) := by
        rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt_q]
      have hquot : m / q = d := by
        rw [hm_eq, Nat.mul_add_div hq, Nat.div_eq_of_lt hj_lt_q, Nat.add_zero]
      have hsub_quot : (m - (j : ℕ)) / q = d := by rw [hd, Nat.mul_div_cancel_left d hq]
      rw [ite_eq_left ⟨d, hd⟩, ite_eq_left hmod, hsub_quot, hquot]
    · have hne : m % q ≠ (j : ℕ) := fun heq => hdiv ⟨m / q, by have := Nat.div_add_mod m q; omega⟩
      rw [ite_eq_right hdiv, ite_eq_right hne]
  · have hne : m % q ≠ (j : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega : m < q)]
      omega
    rw [ite_eq_right hjm, ite_eq_right hne]

private theorem coeff_blockExpand {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (c : Fin J → R[X]) (m : ℕ) :
    (blockExpand q c).coeff m =
      if h : m % q < J then (c ⟨m % q, h⟩).coeff (m / q) else 0 := by
  rw [blockExpand, finsetSum_coeff]
  simp_rw [coeff_expand_mul_X_pow hq hJq]
  split_ifs with hlt
  · rw [Finset.sum_eq_single ⟨m % q, hlt⟩]
    · simp
    · intro j _ hj_ne
      rw [ite_eq_right]
      exact fun heq => hj_ne (Fin.ext heq.symm)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]
    exact fun heq => hlt (heq ▸ j.isLt)

private theorem blockExpand_eq_zero_iff {R : Type*} [CommSemiring R] {q J : ℕ} (hq : 0 < q)
    (hJq : J ≤ q) (c : Fin J → R[X]) :
    blockExpand q c = 0 ↔ ∀ j : Fin J, c j = 0 := by
  refine ⟨fun h0 j => ?_, fun h => ?_⟩
  · ext d
    have hj_lt_q : (j : ℕ) < q := j.isLt.trans_le hJq
    have hm_mod : (q * d + (j : ℕ)) % q = (j : ℕ) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt_q]
    have hm_div : (q * d + (j : ℕ)) / q = d := by
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hj_lt_q, Nat.add_zero]
    have hm_lt : (q * d + (j : ℕ)) % q < J := hm_mod.symm ▸ j.isLt
    have hc := congrArg (fun P : R[X] => P.coeff (q * d + (j : ℕ))) h0
    rw [coeff_blockExpand hq hJq, dite_eq_left hm_lt, coeff_zero] at hc
    have hfin : (⟨(q * d + (j : ℕ)) % q, hm_lt⟩ : Fin J) = j := Fin.ext hm_mod
    rwa [hfin, hm_div] at hc
  · simp [blockExpand, h]

private theorem coeff_mul_X_pow_eq_zero_of_lt_min {F : Type*} [Field F] {U V : F[X]}
    {s m₀ k : ℕ} (hmin : ∀ a < m₀, U.coeff a = 0) (hk : k < m₀ + s) :
    (U * X ^ s * V).coeff k = 0 := by
  rw [mul_right_comm, coeff_mul_X_pow']
  by_cases hks : s ≤ k
  · rw [ite_eq_left hks, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    rw [hmin ab.1 (by omega), zero_mul]
  · rw [ite_eq_right hks]

private theorem coeff_mul_X_pow_ne_zero_at_min {F : Type*} [Field F] {U V : F[X]}
    {s m₀ : ℕ} (hm₀ : U.coeff m₀ ≠ 0) (hmin : ∀ a < m₀, U.coeff a = 0) (hV0 : V.coeff 0 ≠ 0) :
    (U * X ^ s * V).coeff (m₀ + s) ≠ 0 := by
  rw [mul_right_comm, coeff_mul_X_pow', ite_eq_left (Nat.le_add_left s m₀),
    Nat.add_sub_cancel, coeff_mul, Finset.sum_eq_single (m₀, 0)]
  · exact mul_ne_zero hm₀ hV0
  · intro ab hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    have hab1 : ab.1 < m₀ := by
      have : ab.2 ≠ 0 := fun h2 => hne (Prod.ext (by omega) h2)
      omega
    rw [hmin ab.1 hab1, zero_mul]
  · intro hnot
    exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero m₀)) hnot

private theorem min_shift_mod_div_eq {q J E B m₀ : ℕ} {e : Fin B}
    (hE_pos : 0 < E) (hJE : J ≤ E) (hBE : B * E ≤ q) (hm₀_mod : m₀ % q < J) :
    ((m₀ + (e : ℕ) * E) % q) / E = (e : ℕ) := by
  have hm₀_split : m₀ = q * (m₀ / q) + m₀ % q := (Nat.div_add_mod m₀ q).symm
  have hrem_lt_E : m₀ % q < E := hm₀_mod.trans_le hJE
  have hrem_lt_q : m₀ % q + (e : ℕ) * E < q :=
    calc m₀ % q + (e : ℕ) * E < E + (e : ℕ) * E := Nat.add_lt_add_right hrem_lt_E _
      _ = ((e : ℕ) + 1) * E := by ring
      _ ≤ B * E := Nat.mul_le_mul_right E e.isLt
      _ ≤ q := hBE
  have hmod : (m₀ + (e : ℕ) * E) % q = m₀ % q + (e : ℕ) * E := by
    have harg : m₀ + (e : ℕ) * E = q * (m₀ / q) + (m₀ % q + (e : ℕ) * E) := by omega
    rw [harg, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_q]
  rw [hmod, add_comm, mul_comm (e : ℕ) E, Nat.mul_add_div hE_pos,
    Nat.div_eq_of_lt hrem_lt_E, Nat.add_zero]

private theorem sum_mul_X_pow_ne_zero_of_mod_lt {F : Type*} [Field F] {q J E B : ℕ}
    (hJE : J ≤ E) (hBE : B * E ≤ q)
    (U V : Fin B → F[X])
    (hU_mod : ∀ (e : Fin B) (m : ℕ), (U e).coeff m ≠ 0 → m % q < J)
    (hV0 : ∀ e : Fin B, (V e).coeff 0 ≠ 0)
    (hU_ne : ∃ e : Fin B, U e ≠ 0) :
    ∑ e : Fin B, U e * X ^ ((e : ℕ) * E) * V e ≠ 0 := by
  classical
  have hex_min : ∀ e : Fin B, U e ≠ 0 → ∃ m : ℕ, (U e).coeff m ≠ 0 := fun e he => by
    by_contra! hall
    exact he (by ext m; simpa using hall m)
  have hE_pos : 0 < E := by
    obtain ⟨e₀, he₀⟩ := hU_ne
    obtain ⟨m, hm⟩ := hex_min e₀ he₀
    exact (Nat.zero_le _).trans_lt ((hU_mod e₀ m hm).trans_le hJE)
  let L : Fin B → ℕ := fun e =>
    if h : U e ≠ 0 then Nat.find (hex_min e h) + (e : ℕ) * E else 0
  have hL_quot : ∀ (e : Fin B) (he : U e ≠ 0), (L e % q) / E = (e : ℕ) := fun e he => by
    rw [show L e = Nat.find (hex_min e he) + (e : ℕ) * E from dite_eq_left he]
    exact min_shift_mod_div_eq hE_pos hJE hBE (hU_mod e _ (Nat.find_spec (hex_min e he)))
  let S_ne := Finset.univ.filter fun e : Fin B => U e ≠ 0
  have hS_nonempty : S_ne.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hU_ne
    exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩⟩
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := S_ne.exists_min_image L hS_nonempty
  have he₀_ne : U e₀ ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
  intro hsum_zero
  have hcoeff := congrArg (fun P : F[X] => P.coeff (L e₀)) hsum_zero
  rw [finsetSum_coeff, coeff_zero, Finset.sum_eq_single e₀] at hcoeff
  · rw [show L e₀ = Nat.find (hex_min e₀ he₀_ne) + (e₀ : ℕ) * E from dite_eq_left he₀_ne] at hcoeff
    exact coeff_mul_X_pow_ne_zero_at_min (Nat.find_spec (hex_min e₀ he₀_ne))
      (fun a ha => not_ne_iff.mp (Nat.find_min (hex_min e₀ he₀_ne) ha)) (hV0 e₀) hcoeff
  · intro e _ he_ne
    by_cases heU : U e = 0
    · simp [heU]
    · have hle : L e₀ ≤ L e := he₀_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heU⟩)
      have hneq : L e₀ ≠ L e := fun heq => by
        have hq_eq := congrArg (fun x => (x % q) / E) heq
        rw [hL_quot e₀ he₀_ne, hL_quot e heU] at hq_eq
        exact he_ne (Fin.ext hq_eq.symm)
      have hlt : L e₀ < Nat.find (hex_min e heU) + (e : ℕ) * E := by
        simpa only [L, dite_eq_left heU] using lt_of_le_of_ne hle hneq
      exact coeff_mul_X_pow_eq_zero_of_lt_min
        (fun a ha => not_ne_iff.mp (Nat.find_min (hex_min e heU) ha)) hlt
  · intro hnot
    exact absurd (Finset.mem_univ e₀) hnot

private theorem exists_taylor_prod_sub_eq_X_mul {F : Type*} [Field F]
    {U : Finset F} {α : F} (hα : α ∈ U) :
    ∃ g : F[X], taylor α (∏ y ∈ U, (X - C y)) = X * g ∧ g.coeff 0 ≠ 0 := by
  classical
  let f_rest : F[X] := ∏ y ∈ U.erase α, (X - C y)
  have hf_split : (∏ y ∈ U, (X - C y)) = (X - C α) * f_rest :=
    (Finset.mul_prod_erase U (fun y => X - C y) hα).symm
  refine ⟨taylor α f_rest, ?_, ?_⟩
  · rw [hf_split, taylor_mul, taylor_X_sub_C]
  · rw [taylor_coeff_zero]
    simp only [f_rest, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro y hy
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm

/-- Named index type for the `B * E * d` auxiliary-polynomial coefficients in Stepanov's method. -/
private structure BlockIdx (B E d : ℕ) where
  blk : Fin B
  shift : Fin E
  deg : Fin d
  deriving DecidableEq

private def blockIdxEquiv (B E d : ℕ) : BlockIdx B E d ≃ Fin B × Fin E × Fin d where
  toFun i := (i.blk, i.shift, i.deg)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeBlockIdx (B E d : ℕ) : Fintype (BlockIdx B E d) :=
  Fintype.ofEquiv _ (blockIdxEquiv B E d).symm

private theorem card_blockIdx (B E d : ℕ) :
    Fintype.card (BlockIdx B E d) = B * E * d := by
  rw [Fintype.card_congr (blockIdxEquiv B E d)]
  simp [Nat.mul_assoc]

private noncomputable def fiberBlockPoly {F : Type*} [CommRing F] {B E d : ℕ}
    (v : BlockIdx B E d → F) (e : Fin B) (j : Fin E) : F[X] :=
  ∑ r : Fin d, C (v ⟨e, j, r⟩) * X ^ (r : ℕ)

private theorem exists_fiberBlockPoly_ne_zero {F : Type*} [CommRing F] {B E d : ℕ}
    {v : BlockIdx B E d → F} (hv : ∃ i, v i ≠ 0) :
    ∃ e j, fiberBlockPoly v e j ≠ 0 := by
  obtain ⟨⟨e₀, j₀, r₀⟩, hv₀⟩ := hv
  refine ⟨e₀, j₀, fun h0 => hv₀ ?_⟩
  have hc := congrArg (fun P : F[X] => P.coeff (r₀ : ℕ)) h0
  rw [coeff_zero, fiberBlockPoly, finsetSum_coeff, Finset.sum_eq_single r₀] at hc
  · simpa [coeff_C_mul, coeff_X_pow] using hc
  · intro r _ hr_ne
    have hne_val : (r₀ : ℕ) ≠ (r : ℕ) := fun heq => hr_ne (Fin.ext heq.symm)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne_val, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ r₀) hnot

private theorem blockExpand_taylor_sum_mul_ne_zero {F : Type*} [Field F] [Fintype F]
    {B E d : ℕ} {α : F} (hE_pos : 0 < E) (hEq : E ≤ Fintype.card F)
    (hBE : B * E ≤ Fintype.card F) {v : BlockIdx B E d → F}
    (hv : ∃ i, v i ≠ 0) (V : Fin B → F[X]) (hV0 : ∀ e : Fin B, (V e).coeff 0 ≠ 0) :
    ∑ e : Fin B,
      blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j)) *
        X ^ ((e : ℕ) * E) * V e ≠ 0 := by
  let U_blk : Fin B → F[X] := fun e =>
    blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j))
  have hU_mod : ∀ (e : Fin B) (m : ℕ),
      (U_blk e).coeff m ≠ 0 → m % Fintype.card F < E := by
    intro e m hm
    rw [coeff_blockExpand (by omega) hEq] at hm
    by_contra hnot
    exact hm (dite_eq_right hnot)
  have hU_ne : ∃ e : Fin B, U_blk e ≠ 0 := by
    obtain ⟨e₀, j₀, hA₀⟩ := exists_fiberBlockPoly_ne_zero hv
    refine ⟨e₀, fun h0 => hA₀ ?_⟩
    have hj0 := (blockExpand_eq_zero_iff (by omega) hEq _).mp h0 j₀
    exact (taylor_eq_zero α _).mp hj0
  exact sum_mul_X_pow_ne_zero_of_mod_lt le_rfl hBE U_blk V hU_mod hV0 hU_ne

private theorem eval_sum_fiberBlockPoly_mul_eq_kernel {F : Type*} [CommRing F] {B E d : ℕ}
    (v : BlockIdx B E d → F) (W : Fin B → Fin E → F[X]) (w : Fin B → F) (x : F) :
    (∑ e : Fin B, ∑ j : Fin E, (fiberBlockPoly v e j).eval x * (w e * (W e j).eval x)) =
      (∑ i : BlockIdx B E d,
        C (v i) * (C (w i.blk) * X ^ (i.deg : ℕ) * W i.blk i.shift)).eval x := by
  rw [eval_finsetSum, ← (blockIdxEquiv B E d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockIdxEquiv, Equiv.coe_fn_symm_mk, fiberBlockPoly, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

private theorem mul_card_le_fiberBlock_natDegree {F : Type*} [Field F] [Fintype F]
    {B E d M D_R : ℕ} {α : F} (_hE_pos : 0 < E) (v : BlockIdx B E d → F)
    (R : Fin B → F[X]) (hR : ∀ e : Fin B, (R e).natDegree ≤ D_R)
    {S : Finset F} {P : F[X]}
    (hP_eq : P = ∑ e : Fin B, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) * ((X - C α) ^ (j : ℕ) * R e))
    (hP_ne : P ≠ 0) (hP_vanish : ∀ x ∈ S, ∀ m < M, (hasseDeriv m P).eval x = 0) :
    M * S.card ≤ (d - 1) * Fintype.card F + (E - 1) + D_R := by
  refine (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne hP_vanish).trans ?_
  have h1 (e : Fin B) (j : Fin E) :
      (expand F (Fintype.card F) (fiberBlockPoly v e j)).natDegree ≤ (d - 1) * Fintype.card F := by
    rw [natDegree_expand]
    refine Nat.mul_le_mul_right _ ?_
    unfold fiberBlockPoly
    exact natDegree_sum_le_of_forall_le _ _ fun r _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt r.isLt)
  rw [hP_eq]
  apply natDegree_sum_le_of_forall_le
  intro e _
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine natDegree_mul_le.trans ?_
  rw [Nat.add_assoc]
  refine Nat.add_le_add (h1 e j) (natDegree_mul_le.trans (Nat.add_le_add ?_ (hR e)))
  rw [natDegree_pow, natDegree_X_sub_C, Nat.mul_one]
  exact Nat.le_pred_of_lt j.isLt

/-! ### Quadratic character Stepanov bound -/

private theorem exists_quadratic_stepanov_nat_params {q t E : ℕ}
    (ht1 : 1 ≤ t) (htq : t ≤ q) (h2E : 2 * E + 1 = q) (hlarge : 16 * t ≤ Nat.sqrt q) :
    ∃ d M : ℕ, 1 ≤ d ∧ 1 ≤ M ∧ M < q ∧ 256 ≤ q ∧ Nat.sqrt q + 1 ≤ 5 * M ∧
      M * (d + E + M * t) < 2 * E * d ∧
      2 * ((d - 1) * q + (E - 1) + (M + E) * t) ≤ M * (q - t) + 2 * t * q + 3 * M * t := by
  have hq_ge : 256 ≤ q := by have hsq := Nat.sqrt_le q; nlinarith
  have hE_pos : 0 < E := by omega
  set d : ℕ := Nat.sqrt q / 4
  have h4d_le : 4 * d ≤ Nat.sqrt q := Nat.mul_div_le (Nat.sqrt q) 4
  have h8d2_E : 8 * d ^ 2 ≤ E := by have hsq := Nat.sqrt_le q; nlinarith
  set k : ℕ := (2 * d ^ 2 + 4 * d ^ 2 * t) / E + 1
  have hk_le : k ≤ t + 1 := by
    have hdiv : (2 * d ^ 2 + 4 * d ^ 2 * t) / E < t + 1 :=
      (Nat.div_lt_iff_lt_mul hE_pos).mpr (by nlinarith)
    omega
  set M : ℕ := 2 * d - k
  have hM_add_k : M + k = 2 * d := by omega
  have hdim : M * (d + E + M * t) < 2 * E * d := by
    have hMD : M * d + M ^ 2 * t ≤ 2 * d ^ 2 + 4 * d ^ 2 * t := by
      have hM2t : M ^ 2 * t ≤ 4 * d ^ 2 * t := Nat.mul_le_mul_right t (by nlinarith)
      nlinarith
    have hkE : 2 * d ^ 2 + 4 * d ^ 2 * t < k * E := by
      rw [mul_comm k E]; exact Nat.lt_mul_div_succ _ hE_pos
    calc M * (d + E + M * t) = M * E + (M * d + M ^ 2 * t) := by ring
      _ < M * E + k * E := Nat.add_lt_add_left (hMD.trans_lt hkE) _
      _ = (M + k) * E := (Nat.add_mul M k E).symm
      _ = 2 * E * d := by rw [hM_add_k]; ring
  refine ⟨d, M, by omega, by omega, by nlinarith, hq_ge, by omega, hdim, ?_⟩
  have h2dq : (2 * (d - 1) + 1) * q ≤ (M + t) * q := Nat.mul_le_mul_right q (by omega)
  have hMq : M * (q - t) + M * t = M * q := by rw [← Nat.mul_add, Nat.sub_add_cancel htq]
  have h2Et : 2 * E * t ≤ q * t := Nat.mul_le_mul_right t (by omega)
  calc 2 * ((d - 1) * q + (E - 1) + (M + E) * t)
      = (2 * (d - 1) * q + 2 * (E - 1)) + 2 * M * t + 2 * E * t := by ring
    _ ≤ (2 * (d - 1) * q + q) + 2 * M * t + q * t := by omega
    _ = (2 * (d - 1) + 1) * q + 2 * M * t + q * t := by ring
    _ ≤ (M + t) * q + 2 * M * t + q * t := by omega
    _ = M * q + 2 * t * q + 2 * M * t := by ring
    _ = M * (q - t) + 2 * t * q + 3 * M * t := by rw [← hMq]; ring

private theorem quadratic_stepanov_real_bound {q t E d M : ℕ}
    (htq : t ≤ q) (hq_ge : 256 ≤ q) (h5M : Nat.sqrt q + 1 ≤ 5 * M)
    (h2deg_nat : 2 * ((d - 1) * q + (E - 1) + (M + E) * t) ≤
      M * (q - t) + 2 * t * q + 3 * M * t) :
    (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      (M : ℝ) * (((q : ℝ) - (t : ℝ)) / 2 + 8 * (t : ℝ) * Real.sqrt q) := by
  have h2deg_real : 2 * (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      (M : ℝ) * ((q : ℝ) - (t : ℝ)) + 2 * (t : ℝ) * (q : ℝ) + 3 * (M : ℝ) * (t : ℝ) := by
    calc 2 * (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ)
        = ((2 * ((d - 1) * q + (E - 1) + (M + E) * t) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ ((M * (q - t) + 2 * t * q + 3 * M * t : ℕ) : ℝ) := Nat.cast_le.mpr h2deg_nat
      _ = (M : ℝ) * ((q : ℝ) - (t : ℝ)) + 2 * (t : ℝ) * (q : ℝ) + 3 * (M : ℝ) * (t : ℝ) := by
          push_cast [htq]; ring
  have hq_le_5M : (q : ℝ) ≤ 5 * (M : ℝ) * Real.sqrt q := by
    have h5M_nat : q ≤ (5 * M) ^ 2 := by nlinarith [Nat.lt_succ_sqrt q]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using card_le_mul_sqrt_of_le_sq h5M_nat
  have hsqrt_ge_16 : (16 : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg q)]
    calc (16 : ℝ) ^ 2 = ((256 : ℕ) : ℝ) := by norm_num
      _ ≤ (q : ℝ) := Nat.cast_le.mpr hq_ge
  have hprod1 : 2 * (t : ℝ) * (q : ℝ) ≤ 10 * (M : ℝ) * (t : ℝ) * Real.sqrt q :=
    calc 2 * (t : ℝ) * (q : ℝ) ≤ 2 * (t : ℝ) * (5 * (M : ℝ) * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left hq_le_5M (by positivity)
      _ = 10 * (M : ℝ) * (t : ℝ) * Real.sqrt q := by ring
  have hprod2 : 3 * (M : ℝ) * (t : ℝ) ≤ 6 * (M : ℝ) * (t : ℝ) * Real.sqrt q := by
    have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt q := by linarith
    calc 3 * (M : ℝ) * (t : ℝ) = (3 * (M : ℝ) * (t : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (3 * (M : ℝ) * (t : ℝ)) * (2 * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 6 * (M : ℝ) * (t : ℝ) * Real.sqrt q := by ring
  have h2_final : 2 * (((d - 1) * q + (E - 1) + (M + E) * t : ℕ) : ℝ) ≤
      2 * ((M : ℝ) * (((q : ℝ) - (t : ℝ)) / 2 + 8 * (t : ℝ) * Real.sqrt q)) := by
    linarith
  exact le_of_mul_le_mul_left h2_final (by norm_num)

private theorem quadraticChar_auxPoly_ne_zero {F : Type*} [Field F] [Fintype F]
    {U : Finset F} {α : F} (hα : α ∈ U) {E d M : ℕ}
    (hE_pos : 0 < E) (h2E : 2 * E ≤ Fintype.card F)
    {v : BlockIdx 2 E d → F} (hv : ∃ i, v i ≠ 0) :
    (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * E))) ≠ 0 := by
  set f : F[X] := ∏ y ∈ U, (X - C y)
  intro hP0
  have htaylor0 : taylor α (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E))) = 0 := by rw [hP0, map_zero]
  obtain ⟨g, htf, hg0⟩ := exists_taylor_prod_sub_eq_X_mul hα
  change taylor α f = X * g at htf
  have htf_ne : (taylor α f) ^ M ≠ 0 := by
    rw [htf]
    refine pow_ne_zero M (mul_ne_zero X_ne_zero fun hg => hg0 ?_)
    have hc := congrArg (fun Q : F[X] => Q.coeff 0) hg
    simpa using hc
  let V_blk : Fin 2 → F[X] := fun e => g ^ ((e : ℕ) * E)
  have htaylor_eq : taylor α (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E))) =
      (taylor α f) ^ M * ∑ e : Fin 2,
        blockExpand (Fintype.card F) (fun j => taylor α (fiberBlockPoly v e j)) *
          X ^ ((e : ℕ) * E) * V_blk e := by
    simp only [map_sum, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_expand_card,
      V_blk, blockExpand, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add (taylor α f) M ((e : ℕ) * E), htf, mul_pow X g ((e : ℕ) * E)]
    ring
  rw [htaylor_eq, mul_eq_zero] at htaylor0
  have hV0 : ∀ e : Fin 2, (V_blk e).coeff 0 ≠ 0 := fun e => by
    simp only [V_blk, coeff_zero_eq_eval_zero, eval_pow]
    exact pow_ne_zero _ (by simpa only [coeff_zero_eq_eval_zero] using hg0)
  exact blockExpand_taylor_sum_mul_ne_zero hE_pos (by omega) h2E hv V_blk hV0
    (htaylor0.resolve_left htf_ne)

private theorem quadraticChar_auxPoly_vanish {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} {d M : ℕ} (hMq : M < Fintype.card F)
    (c : ℤ) (v : BlockIdx 2 (Fintype.card F / 2) d → F)
    (W : Fin M → Fin 2 → Fin (Fintype.card F / 2) → F[X])
    (hW_eq : ∀ (m : Fin M) (e : Fin 2) (j : Fin (Fintype.card F / 2)),
      hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) *
        (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * (Fintype.card F / 2))) =
        (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * (Fintype.card F / 2) - (m : ℕ)) * W m e j)
    (hv_ker : ∀ m : Fin M,
      ∑ i : BlockIdx 2 (Fintype.card F / 2) d,
        C (v i) * (C ((c : F) ^ (i.blk : ℕ)) * X ^ (i.deg : ℕ) * W m i.blk i.shift) = 0)
    {x : F} (hxc : quadraticChar F (∏ y ∈ U, (x - y)) = c) {m : ℕ} (hm : m < M) :
    (hasseDeriv m (∑ e : Fin 2, ∑ j : Fin (Fintype.card F / 2),
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) *
          (∏ y ∈ U, (X - C y)) ^ (M + (e : ℕ) * (Fintype.card F / 2))))).eval x = 0 := by
  let E := Fintype.card F / 2
  set f : F[X] := ∏ y ∈ U, (X - C y)
  have hfx_E : (f.eval x) ^ E = (c : F) := by
    rw [← quadraticChar_eq_pow_of_char_ne_two' hF (f.eval x)]
    simpa [f, eval_prod] using congrArg (Int.cast (R := F)) hxc
  let m_fin : Fin M := ⟨m, hm⟩
  have hhd : hasseDeriv m (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E))) =
      ∑ e : Fin 2, ∑ j : Fin E,
        expand F (Fintype.card F) (fiberBlockPoly v e j) *
          (f ^ (M + (e : ℕ) * E - m) * W m_fin e j) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hasseDeriv_expand_card_mul (hm.trans hMq), hW_eq m_fin e j]
  have hsplit : ∀ e : Fin 2, ∀ j : Fin E,
      (expand F (Fintype.card F) (fiberBlockPoly v e j) *
        (f ^ (M + (e : ℕ) * E - m) * W m_fin e j)).eval x =
        (f.eval x) ^ (M - m) *
          ((fiberBlockPoly v e j).eval x * ((c : F) ^ (e : ℕ) * (W m_fin e j).eval x)) := by
    intro e j
    have hexp : M + (e : ℕ) * E - m = (M - m) + (e : ℕ) * E := by omega
    rw [eval_mul, eval_expand_card, eval_mul, eval_pow, hexp, pow_add,
      pow_mul' (f.eval x) (e : ℕ) E, hfx_E]
    ring
  change (hasseDeriv m (∑ e : Fin 2, ∑ j : Fin E,
      expand F (Fintype.card F) (fiberBlockPoly v e j) *
        ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E)))).eval x = 0
  rw [hhd, eval_finsetSum]
  simp_rw [eval_finsetSum, hsplit, ← Finset.mul_sum]
  rw [eval_sum_fiberBlockPoly_mul_eq_kernel v (W m_fin) (fun e => (c : F) ^ (e : ℕ)) x,
    hv_ker m_fin, eval_zero, mul_zero]

private theorem mul_card_quadraticChar_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} (hα : α ∈ U)
    {d M : ℕ} (hd1 : 1 ≤ d) (hMq : M < Fintype.card F)
    (hE_pos : 0 < Fintype.card F / 2) (h2E : 2 * (Fintype.card F / 2) ≤ Fintype.card F)
    (hdim : M * (d + Fintype.card F / 2 + M * U.card) < 2 * (Fintype.card F / 2) * d)
    (c : ℤ) :
    M * (Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card ≤
      (d - 1) * Fintype.card F + (Fintype.card F / 2 - 1) +
        (M + Fintype.card F / 2) * U.card := by
  set E := Fintype.card F / 2
  set t := U.card
  set D := d + E + M * t
  set f : F[X] := ∏ y ∈ U, (X - C y)
  have hf_deg : f.natDegree = t := by
    rw [natDegree_prod_of_monic _ _ fun y _ => monic_X_sub_C y]; simp [t]
  have hw_ex : ∀ (m : Fin M) (e : Fin 2) (j : Fin E),
      ∃ W : F[X],
        hasseDeriv (m : ℕ) ((X - C α) ^ (j : ℕ) * f ^ (M + (e : ℕ) * E)) =
          f ^ (M + (e : ℕ) * E - (m : ℕ)) * W ∧ W.natDegree < E + M * t := fun m e j => by
    have hj_deg : ((X - C α) ^ (j : ℕ)).natDegree < E := by
      rw [natDegree_pow, natDegree_X_sub_C, Nat.mul_one]
      exact j.isLt
    obtain ⟨W, hW, hW_deg⟩ :=
      exists_hasseDeriv_mul_pow (N := M + (e : ℕ) * E) (k := (m : ℕ)) hj_deg hf_deg.le (by omega)
    exact ⟨W, hW, hW_deg.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right t m.isLt.le) E)⟩
  choose W hW_eq hW_deg using hw_ex
  let Φ : Fin M → BlockIdx 2 E d → F[X] := fun m i =>
    C ((c : F) ^ (i.blk : ℕ)) * X ^ (i.deg : ℕ) * W m i.blk i.shift
  have hΦ_deg : ∀ m i, (Φ m i).natDegree < D := fun m i => by
    have := hW_deg m i.blk i.shift
    unfold Φ
    apply natDegree_mul_le.trans_lt
    apply lt_of_le_of_lt (Nat.add_le_add_right (natDegree_C_mul_X_pow_le _ _) _)
    have hd' := i.deg.isLt
    omega
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_ne_zero_ker_poly (by omega : 0 < D) ((card_blockIdx 2 E d).symm ▸ hdim) Φ hΦ_deg
  have hR_deg : ∀ e : Fin 2, (f ^ (M + (e : ℕ) * E)).natDegree ≤ (M + E) * t := fun e => by
    have he1 : (e : ℕ) ≤ 1 := Nat.le_of_lt_succ e.isLt
    rw [natDegree_pow, hf_deg]
    exact Nat.mul_le_mul_right t (by nlinarith)
  exact mul_card_le_fiberBlock_natDegree hE_pos v (fun e => f ^ (M + (e : ℕ) * E)) hR_deg rfl
    (quadraticChar_auxPoly_ne_zero hα hE_pos h2E hv_ne)
    (fun x hx m hm =>
      quadraticChar_auxPoly_vanish hF hMq c v W hW_eq hv_ker (Finset.mem_filter.mp hx).2.2 hm)

private theorem card_quadraticChar_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} {α : F} (hα : α ∈ U)
    (hlarge : 16 * U.card ≤ Nat.sqrt (Fintype.card F)) (c : ℤ) :
    ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card : ℝ) ≤
      (Fintype.card F - U.card : ℝ) / 2 + 8 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  have hp_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨n_card, _, hn_card⟩ := FiniteField.card F (ringChar F)
  have hq_odd : Odd (Fintype.card F) := hn_card ▸ (hp_prime.odd_of_ne_two hF).pow
  have h2E : 2 * (Fintype.card F / 2) + 1 = Fintype.card F := by obtain ⟨m, hm⟩ := hq_odd; omega
  have ht1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨α, hα⟩
  have htq : U.card ≤ Fintype.card F := Finset.card_le_univ U
  obtain ⟨d, M, hd1, hM1, hMq, hq_ge, h5M, hdim, h2deg_nat⟩ :=
    exists_quadratic_stepanov_nat_params ht1 htq h2E hlarge
  have hdeg_real := quadratic_stepanov_real_bound htq hq_ge h5M h2deg_nat
  have hnat := mul_card_quadraticChar_fiber_le hF hα hd1 hMq (by omega) (by omega) hdim c
  have hreal : (M : ℝ) * ((Finset.univ.filter fun x : F =>
        x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = c).card : ℝ) ≤
      (((d - 1) * Fintype.card F + (Fintype.card F / 2 - 1) +
        (M + Fintype.card F / 2) * U.card : ℕ) : ℝ) := by exact_mod_cast hnat
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  exact le_of_mul_le_mul_left (hreal.trans hdeg_real) hM_pos

private theorem sum_quadraticChar_prod_sub_eq_card_sub {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (U : Finset F) :
    let S_pos := Finset.univ.filter fun x : F => x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = 1
    let S_neg := Finset.univ.filter fun x : F => x ∉ U ∧ quadraticChar F (∏ y ∈ U, (x - y)) = -1
    (S_pos.card : ℝ) + (S_neg.card : ℝ) = (Fintype.card F : ℝ) - (U.card : ℝ) ∧
      (∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)) =
        (S_pos.card : ℝ) - (S_neg.card : ℝ) := by
  intro S_pos S_neg
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hunion : S_pos ∪ S_neg = Finset.univ \ U := by
    ext x
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    refine ⟨fun h => h.elim And.left And.left, fun hxU => ?_⟩
    have hprod_ne : ∏ y ∈ U, (x - y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy =>
      sub_ne_zero.mpr fun heq => hxU (heq ▸ hy)
    rcases quadraticChar_dichotomy hprod_ne with h1 | h2
    · exact Or.inl ⟨hxU, h1⟩
    · exact Or.inr ⟨hxU, h2⟩
  have hcard_sum : S_pos.card + S_neg.card = Fintype.card F - U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_sdiff]; simp
  refine ⟨?_, ?_⟩
  · have hc : ((S_pos.card + S_neg.card : ℕ) : ℝ) =
        ((Fintype.card F - U.card : ℕ) : ℝ) := by exact_mod_cast hcard_sum
    push_cast [Finset.card_le_univ U] at hc
    exact hc
  · have hsplit : (Finset.univ : Finset F) = U ∪ (Finset.univ \ U) := by ext x; simp
    have hU_zero : ∑ x ∈ U, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Finset.prod_eq_zero hx (sub_self x), quadraticChar_zero, Int.cast_zero]
    rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, hU_zero, zero_add,
      ← hunion, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ S_pos, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = S_pos.card := by
      have hcongr : ∀ x ∈ S_pos, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = 1 := fun x hx => by
        obtain ⟨_, _, hxc⟩ := Finset.mem_filter.mp hx
        exact_mod_cast hxc
      rw [Finset.sum_congr rfl hcongr]; simp
    have h2 : ∑ x ∈ S_neg, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = -(S_neg.card : ℝ) := by
      have hcongr : ∀ x ∈ S_neg, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) = -1 := fun x hx => by
        obtain ⟨_, _, hxc⟩ := Finset.mem_filter.mp hx
        exact_mod_cast hxc
      rw [Finset.sum_congr rfl hcongr]; simp
    rw [h1, h2, sub_eq_add_neg]

/-- **Stepanov quadratic character sum bound** [LidlNiederreiter1997]: over any finite field `F` of
odd characteristic and any nonempty subset `U : Finset F`, the character sum of
`∏ y ∈ U, (x - y)` satisfies `|∑ x : F, χ(∏ y ∈ U, (x - y))| ≤ 16 * |U| * √|F|`. -/
theorem abs_sum_quadraticChar_prod_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {U : Finset F} (hU : U.Nonempty) :
    |(∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ))| ≤
      16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
  by_cases h_small : Nat.sqrt (Fintype.card F) < 16 * U.card
  · have hq_le : Fintype.card F ≤ (16 * U.card) ^ 2 := by
      have hlt := Nat.lt_succ_sqrt (Fintype.card F)
      have hle : Nat.sqrt (Fintype.card F) + 1 ≤ 16 * U.card := by omega
      nlinarith
    have hsum_le_q : |(∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ))| ≤
        (Fintype.card F : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ x : F, |(quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)| ≤ 1 := fun x => by
        by_cases hz : ∏ y ∈ U, (x - y) = 0
        · simp [hz]
        · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]
      exact (Finset.sum_le_sum fun x _ => h1 x).trans (by simp)
    exact hsum_le_q.trans (by simpa [Nat.cast_mul, Nat.cast_ofNat] using
      card_le_mul_sqrt_of_le_sq hq_le)
  · obtain ⟨α, hα⟩ := hU
    have hlarge : 16 * U.card ≤ Nat.sqrt (Fintype.card F) := Nat.le_of_not_lt h_small
    have hpos_le := card_quadraticChar_fiber_le hF hα hlarge 1
    have hneg_le := card_quadraticChar_fiber_le hF hα hlarge (-1)
    obtain ⟨hcard_real, hsum_eq⟩ := sum_quadraticChar_prod_sub_eq_card_sub U
    rw [hsum_eq, abs_le]
    constructor <;> linarith
end FiniteField
end TgfqtLongProof.Stepanov

end
