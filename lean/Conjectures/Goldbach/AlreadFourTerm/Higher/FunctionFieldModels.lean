import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.AlgebraicDependence
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.CoordinateProximities
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.EliminationBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelRelations
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic
import Conjectures.Goldbach.AlreadFourTerm.Higher.TangentSizes
import Conjectures.Goldbach.AlreadFourTerm.Higher.UltrafilterFrames


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M85713 -/
/- AevalDistinct · 比较不同代入点的值，将系数与总次数界传给模型上的关系。 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open MvPolynomial

namespace w448835

open Arithmetic.submoduleMatrix.w930355 (w526300 w748342 w856059 w192587 w423254 w289370 w775602)

section PairComm

variable {σ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : BddDegA g P) : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w231464 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) := by simp [BddDegA]

theorem w002415 (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [w775602]
  exact Nat.one_le_two_pow

theorem w721313 (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change w526300 (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [w289370]
  norm_num

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) : BddDegA g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change w526300 (-P) ≤ 2 ^ g
  rw [w423254]
  exact h.2

theorem w509983 {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : BddDegA g P) : BddDegA g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using w480969 h

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w524220 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (w192587 s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, w526300 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem w954167 {g : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (i : σ) :
    BddDegA (2 * g) (pderiv i P) := by
  refine ⟨(Arithmetic.submoduleMatrix.w930355.w251779.w585398 i P).trans (h.1.trans (by omega)), ?_⟩
  calc w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := Arithmetic.submoduleMatrix.w930355.w251779.w312832 i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem w975226 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have htermA : ∀ π : Equiv.Perm ι, BddDegA (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => w509983 _ (by simpa using w524220 Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (htermA π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc w526300 (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, w526300 (Equiv.Perm.sign π • ∏ i, M (π i) i) := w856059 _ _
    _ ≤ ∑ w423293 : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (htermA π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf

end PairComm

section w199437

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def v882934 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

def w463397 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det

def w374670 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (v882934 ρ).det else 0
  | .inr j => -w463397 ρ s j

omit [Fintype σ] [DecidableEq σ] in
theorem w865932 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (v882934 ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1

theorem w240339 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : v732650 ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (v882934 ρ).det * v s l = aeval x (w374670 ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [w374670, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have hcrAux : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun hcrAux j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [w865932, h]
    simp only [w374670, w463397, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]

end w199437

section Quotients

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

omit [Fintype σ] [DecidableEq σ] in
theorem w926416 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, BddDegA g (ρ i)) :
    BddDegA (Fintype.card ν * (2 * g + Fintype.card ν)) (v882934 ρ).det :=
  w975226 _ fun i _ => w954167 (hρ i) _

omit [Fintype σ] in
theorem w716749 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, BddDegA g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : BddDegA (Fintype.card ν * (2 * g + Fintype.card ν)) (w374670 ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [w374670, hst] using w926416 hρ
    · simpa [w374670, hst] using w231464 (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine w480969 (w975226 _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact w954167 (hρ i) _

theorem w592032 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : v732650 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (v882934 ρ).det * X (I t)) * w015344 x v I =
      aeval x (Matrix.of fun s t => w374670 ρ s (I t)).det := by
  have hD : aeval x (v882934 ρ).det ≠ 0 := by rw [w865932]; exact hT.2.1
  have w841431 : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (v882934 ρ).det * x (I t))⁻¹ * aeval x (w374670 ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← w240339 hT, div_eq_mul_inv, mul_inv]
    field_simp
  have mulLeAdd := Matrix.det_mul_row (fun t => (aeval x (v882934 ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (w374670 ρ s (I t)))
  simp only [Matrix.of_apply] at mulLeAdd
  rw [w015344, w841431, mulLeAdd, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1

theorem w933571 (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end Quotients

end w448835

open w448835 in
theorem w899681 : w448835 := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (v882934 ρ).det ≠ 0 := by rw [w865932]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.w324033 (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((w933571 g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have w659220 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, w586498 w659220 (w716749 hρ s l),
    w586498 w659220 (w926416 hρ), hD, w240339 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((w240339 hT' s l).trans (w240339 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, w231464 _, w002415 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, w015344]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, w586498 ?_ (w975226 _ fun s t => w716749 hρ s (I t)),
    w586498 ?_ (w524220 Finset.univ _ fun t _ => w248387 (w926416 hρ) (w721313 (I t))),
    ?_, w592032 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end Arithmetic.V.w618655
end
end

/- P.M83809 -/
/- LiftCondition3 · 通过单调放大参数控制代数依赖式在提升后的大小。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

namespace w016549

open Arithmetic.submoduleMatrix.w930355 (w526300)

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

theorem w861601 {R σ : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m, hm, hdegAux⟩ := Finset.exists_mem_eq_sup (pderiv i p).support (support_nonempty.mpr h)
    (fun m => m.sum fun _ e => e)
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply mem_support_iff.mp hm
    rw [coeff_pderiv, h0, zero_mul]
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  have : (pderiv i p).totalDegree = m.sum fun _ e => e := hdegAux
  omega

theorem w559362 {K ι : Type} [Field K] [CharZero K] (F : MvPolynomial ι K)
    (h : ∀ i, pderiv i F = 0) : F = C (F.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun j => (hcon j).symm)
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have h1 : (pderiv i F).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      exact absurd h2 (Nat.cast_add_one_ne_zero _)

variable {K ι β : Type} [Field K] [CharZero K] (b : β → K) (z : ι → K)

omit [CharZero K] in
theorem w723645 (H : MvPolynomial (ι ⊕ β) ℤ) :
    aeval z (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = aeval (Sum.elim z b) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v h =>
    rw [map_mul, map_mul, map_mul, h, aeval_X, aeval_X]
    cases v <;> simp

theorem w607973 (hb : AlgebraicIndependent ℚ b) :
    Function.Injective (aeval (Sum.elim X (C ∘ b)) : MvPolynomial (ι ⊕ β) ℤ →ₐ[ℤ] MvPolynomial ι K) := by
  have w746082 : Function.Injective (aeval b : MvPolynomial β ℤ →ₐ[ℤ] K) :=
    hb.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have heq : ∀ H : MvPolynomial (ι ⊕ β) ℤ,
      aeval (Sum.elim X (C ∘ b)) H = map (aeval b).toRingHom (sumRingEquiv ℤ ι β H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v h => cases v <;> simp [h, sumRingEquiv_X_inl, sumRingEquiv_X_inr]
  intro H H' hH
  rw [heq, heq] at hH
  exact (sumRingEquiv ℤ ι β).injective (map_injective _ w746082 hH)

theorem w632880 (H : MvPolynomial (ι ⊕ β) ℤ) (hψ : (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0)
    (hw : aeval (Sum.elim z b) H = 0) : (∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0) ∨
      ∃ i, (aeval (Sum.elim X (C ∘ b)) (pderiv (Sum.inl i) H) : MvPolynomial ι K) ≠ 0 ∧
        aeval (Sum.elim z b) (pderiv (Sum.inl i) H) = 0 := by
  by_cases hex : ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0
  · exact Or.inl hex
  push Not at hex
  right
  by_contra hallAux
  push Not at hallAux
  have hz : ∀ i, pderiv i (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = 0 := fun i => by
    rw [← aeval_sumElim_pderiv_inl]
    by_contra hNeA
    exact hallAux i hNeA (hex i)
  have hC := w559362 _ hz
  have hcomp := w723645 b z H
  rw [hw, hC, aeval_C] at hcomp
  apply hψ
  rw [hC]
  simpa using hcomp

theorem w416635 (n : ℕ) : ∀ H : MvPolynomial (ι ⊕ β) ℤ, H.totalDegree ≤ n →
    (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0 → aeval (Sum.elim z b) H = 0 →
      ∃ Q : MvPolynomial (ι ⊕ β) ℤ, Q.totalDegree ≤ n ∧ w526300 Q ≤ n ^ n * w526300 H ∧
        aeval (Sum.elim z b) Q = 0 ∧ ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) Q) ≠ 0 := by
  induction n with
  | zero =>
    intro H hdegAux hψ hw
    rcases w632880 b z H hψ hw with hex | ⟨i, hψ', -⟩
    · exact ⟨H, hdegAux, by simp, hw, hex⟩
    · exfalso
      have hNeA : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have := w861601 H _ hNeA
      omega
  | succ n ih =>
    intro H hdegAux hψ hw
    rcases w632880 b z H hψ hw with hex | ⟨i, hψ', hw'⟩
    · exact ⟨H, hdegAux, le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.succ_pos n)), hw, hex⟩
    · have hNeA : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have hlt := w861601 H _ hNeA
      obtain ⟨Q, w308868, w398051, hAevalEqZero_2, hQi⟩ := ih _ (by omega) hψ' hw'
      refine ⟨Q, w308868.trans (Nat.le_succ n), ?_, hAevalEqZero_2, hQi⟩
      calc w526300 Q ≤ n ^ n * w526300 (pderiv (Sum.inl i) H) := w398051
        _ ≤ n ^ n * ((n + 1) * w526300 H) := Nat.mul_le_mul_left _
            ((Arithmetic.submoduleMatrix.w930355.w161731.w312832 H _).trans (Nat.mul_le_mul_right _ hdegAux))
        _ ≤ (n + 1) ^ (n + 1) * w526300 H := by
            rw [← mul_assoc, pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) n))

theorem w864954 {σ τ : Type} {φ : σ → τ} (hφ : Function.Injective φ) (Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename φ Q).support, ((rename φ Q).coeff a).natAbs = w526300 Q := by
  classical
  rw [support_rename_of_injective hφ, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hφ h]
  simp only [coeff_rename_mapDomain φ hφ]
  rfl

theorem w855917 {K ι γ : Type} [Field K] [CharZero K] (c : γ → K) (z : ι → K) (B : Set K)
    (hc : ∀ j, IsAlgebraic (Algebra.adjoin ℚ B) (c j)) (hz : AlgebraicIndependent (Algebra.adjoin ℚ B) z) :
    AlgebraicIndependent (gen c) z := by
  rw [gen, IntermediateField.algebraicIndependent_adjoin_iff]
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K) z :=
    hz.subalgebraAlgebraicClosure
  have hle : Algebra.adjoin ℚ (Set.range c) ≤
      (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K).restrictScalars ℚ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hc j
  rw [algebraicIndependent_iff] at hS ⊢
  intro p hp
  let φ : Algebra.adjoin ℚ (Set.range c) →+* Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K :=
    (Subalgebra.inclusion hle).toRingHom
  have hφ : Function.Injective φ := Subalgebra.inclusion_injective hle
  have h0 := hS (map φ p) (by rw [aeval_def, eval₂_map]; exact hp)
  exact map_injective φ hφ (by rw [h0, map_zero])

theorem w014367 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ 2 ^ G' g := by
  obtain ⟨⟨hmono, hValueNonneg_35⟩, hlift⟩ := hL
  have hsq : ∀ x, (x + 2) ^ 2 ≤ G x := fun x =>
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ x + 2)).trans (hValueNonneg_35 x)
  have hidAux : ∀ x, x ≤ G x := fun x => le_trans (by nlinarith) (hsq x)
  have h3 : G^[3] g ≤ G' g := by
    refine le_trans ?_ (hlift g)
    rw [show 99 = 3 + 96 from rfl, Function.iterate_add_apply]
    exact (hmono.iterate 3) (Function.id_le_iterate_of_id_le hidAux 96 g)
  have he : G (G (2 * g)) ≤ G^[3] g := hmono (hmono (le_trans (by nlinarith) (hsq g)))
  have hee : G (2 * g) * G (2 * g) + G (2 * g) ≤ G (G (2 * g)) := le_trans (by nlinarith) (hsq _)
  refine ⟨(hidAux _).trans (he.trans h3), ?_⟩
  calc G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ (2 ^ G (2 * g)) ^ G (2 * g) * 2 ^ G (2 * g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (G (2 * g) * G (2 * g) + G (2 * g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos (hee.trans (he.trans h3))

end w016549

open w016549 in
theorem w096824 : w132104 := by
  intro G G' hL hD E g γ ι _ _ c z hc hz hDepPos_3
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range c)
  obtain ⟨w222065, w541748, w527172⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have : Finite B := ((Set.finite_range c).subset w541748).to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  choose f hf using fun a : B => w541748 a.2
  have hfinj : Function.Injective f := fun a a' h => Subtype.ext (by rw [← hf a, ← hf a', h])
  have hb : AlgebraicIndependent ℚ (Subtype.val : B → E.K) := w222065
  have w891144 : ¬ AlgebraicIndependent ℚ (Sum.elim z (Subtype.val : B → E.K)) := by
    intro hw
    rw [AlgebraicIndependent.sumElim_iff, Subtype.range_coe] at hw
    exact hDepPos_3 (w855917 c z B (fun j => w527172 _ ⟨j, rfl⟩) hw.2)
  have hfam : E.FamA (2 * g) (Sum.elim z (Subtype.val : B → E.K)) := by
    refine ⟨by have := hz.1; omega, ?_, fun l => ?_⟩
    · rw [Fintype.card_sum]
      have := Fintype.card_le_of_injective (α := {x // x ∈ B}) f hfinj
      have := hz.2.1
      have := hc.2.1
      omega
    · rcases l with i | a
      · exact w968506 (by omega) (hz.2.2 i)
      · show w854558 _ _ (a : E.K)
        rw [← hf a]
        exact w968506 (by omega) (hc.2.2 (f a))
  obtain ⟨H, hH0, w954584, hAevalEqAlgebraMap_4⟩ := hD E (2 * g) (ι ⊕ B) _ hfam w891144
  have hψ : (aeval (Sum.elim X (C ∘ (Subtype.val : B → E.K))) H : MvPolynomial ι E.K) ≠ 0 := fun h0 =>
    hH0 (w607973 _ hb (h0.trans (map_zero _).symm))
  obtain ⟨Q, w308868, w398051, hAevalEqZero_2, i, hQi⟩ := w416635 _ z _ H w954584.1 hψ hAevalEqAlgebraMap_4
  set φ : ι ⊕ B → γ ⊕ ι := Sum.elim Sum.inr (Sum.inl ∘ f) with w121837
  have hφ : Function.Injective φ :=
    Sum.inr_injective.sumElim (Sum.inl_injective.comp hfinj) fun _ _ => Sum.inr_ne_inl
  have hcomp : Sum.elim c z ∘ φ = Sum.elim z (Subtype.val : B → E.K) := by
    funext v
    cases v <;> simp [φ, hf]
  obtain ⟨hdegAux, hnorm⟩ := w014367 hL g
  refine ⟨rename φ Q, ⟨(totalDegree_rename_le φ Q).trans (w308868.trans hdegAux), ?_⟩, ?_, i, ?_⟩
  · rw [w864954 hφ]
    exact w398051.trans ((Nat.mul_le_mul_left _ w954584.2).trans hnorm)
  · rw [aeval_rename, hcomp]
    exact hAevalEqZero_2
  · rw [show (Sum.inr i : γ ⊕ ι) = φ (Sum.inl i) from rfl, pderiv_rename hφ, aeval_rename, hcomp]
    exact hQi

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M67488 -/
/- NatDegreeMvPolynomial · 在截断 Witt 向量中比较低阶坐标，核对多项式次数界。 -/
section
namespace Arithmetic.V.v748001
open APF APF.PPM.WCP Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem wittVectorEqZero_2 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem w540952 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem w721464 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem w998058 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def w130215 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def w089507 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem w652039 (a : WittVector p S) (j : ℕ) : w130215 a j + w089507 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp

theorem w049379 (a : WittVector p S) (j : ℕ) :
    w089507 a j = (⇑WittVector.verschiebung)^[j] ((w089507 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [w089507, WittVector.coeff_mk, hi]

theorem w149545 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      w130215 y j + (⇑WittVector.verschiebung)^[j] ((w089507 y j).shift j + e) := by
    rw [iterate_map_add, ← w049379, ← add_assoc, w652039]
  rw [hsum, WittVector.coeff_add_of_disjoint, w540952, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [w130215, w089507, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (wittVectorEqZero_2 _ hi)
    · exact Or.inl (by simp [w130215, WittVector.coeff_mk, hi])

theorem w814017 (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]

theorem w233931 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (w130215 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have hValueNonneg : (w089507 θ j).coeff 0 = 0 := by simp [w089507, WittVector.coeff_mk, hj]
  have hd : ((w089507 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, w089507, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (w130215 θ j) (w089507 θ j)
  have key : g.eval θ = g.eval (w130215 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (w130215 θ j) + k * w089507 θ j) *
        (w089507 θ j).shift j) := by
    rw [← w721464, ← w049379]
    conv_lhs => rw [← w652039 θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (w130215 θ j) + k * w089507 θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hValueNonneg, mul_zero, add_zero]
    exact w814017 _ (by simp [w130215, WittVector.coeff_mk, hj])
  rw [key, w149545, WittVector.mul_coeff_zero, w998058, hd, hw]

end Witt

def w474531 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * w474531 G c j

theorem w726324 (G c : ℕ) : Monotone (w474531 G c) :=
  monotone_nat_of_le_succ fun j => by
    show w474531 G c j ≤ 2 * c + (G + 1) * w474531 G c j
    nlinarith [Nat.zero_le (w474531 G c j), Nat.zero_le G]

theorem w271873 (hs : w800262) : w321566 := by
  intro G c n
  refine ⟨w474531 G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, w527294, -, int, w333668, mulI, -⟩ := hs p K n η S x
  have w704790 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → w130144 p K n x a z → w130144 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have w249691 : ∀ a : ℕ, w130144 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have w884406 : ∀ {a : ℕ} {z : WittVector p S}, w130144 p K n x a z → ∀ m : ℕ,
      w130144 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powerInvariant_J : ∀ {a : ℝ} {y : S}, y ∈ w714333 p K n x a → ∀ m : ℕ, y ^ m ∈ w714333 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact w527294 _ _ _ _ ih hy
  have w903930 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, w130144 p K n x C (f k)) →
      w130144 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (w130144 p K n x C) (fun a b ha hb => (w333668 C a b ha hb).1) (w249691 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powerInvariant_J h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ w714333 p K n x (w474531 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show w474531 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hIcoMem : w130144 p K n x (w474531 G c i) (w130215 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [w130215, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast w726324 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [w130215, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have htRank : w130144 p K n x (c + G * w474531 G c i : ℕ) (g.eval (w130215 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine w903930 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact w704790 (by gcongr) (mulI _ _ _ _ (hg k) (w884406 hIcoMem k))
      have hidAux := w233931 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidAux
      simp only [WittVector.zero_coeff] at hidAux
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have w671225 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (w130215 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidAux.symm - θ.coeff (i + 1) * hD
      rw [w671225]
      refine Submodule.neg_mem _ ?_
      have hm := w527294 _ _ _ _ (hu0 (i + 1) hj) (htRank (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * w474531 G c i) ≤ w474531 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * w474531 G c i
        nlinarith [Nat.zero_le (w474531 G c i)]
      calc _ = ((c + (c + G * w474531 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast w726324 G c hj.le) (main j hj)

theorem w363366 : w321566 := w271873 w953084

end Arithmetic.V.v748001
end

/- P.M36101 -/
/- LiftCondition4 · 由截断阶和特征参数控制 Taylor 关系的提升。 -/
section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP Arithmetic.V.v748001 Polynomial

private theorem w947480 (N c n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
    (θ : WittVector p S) (u : S) (hN : g.natDegree ≤ N) (hg : ∀ k, w130144 p K n x c (g.coeff k))
    (oneLeExpExp : g.eval θ = 0) (hu : u * ((derivative g).eval θ).coeff 0 = 1)
    (hθ : w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : w130144 p K n x c (WittVector.teichmuller p u)) :
    w130144 p K n x (w474531 N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, w527294, -, int, w333668, mulI, -⟩ := w953084 p K n η S x
  have w704790 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → w130144 p K n x a z →
      w130144 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have w249691 : ∀ a : ℕ, w130144 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have w884406 : ∀ {a : ℕ} {z : WittVector p S}, w130144 p K n x a z → ∀ m : ℕ,
      w130144 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih =>
      rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powerInvariant_J : ∀ {a : ℝ} {y : S}, y ∈ w714333 p K n x a → ∀ m : ℕ,
      y ^ m ∈ w714333 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact w527294 _ _ _ _ ih hy
  have w903930 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, w130144 p K n x C (f k)) → w130144 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (w130144 p K n x C) (fun a b ha hb => (w333668 C a b ha hb).1)
      (w249691 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    convert powerInvariant_J h1 (p ^ j) using 2
    push_cast; ring
  have main : ∀ j < n,
      θ.coeff j ∈ w714333 p K n x (w474531 N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rwa [WittVector.teichmuller_coeff_zero] at h1
    | succ i =>
      have hIcoMem : w130144 p K n x (w474531 N c i) (w130215 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [w130215, WittVector.coeff_mk, hli, ↓reduceIte]
          exact mono (by gcongr; exact_mod_cast w726324 N c (show l ≤ i by omega))
            (ih l hli hl)
        · simp only [w130215, WittVector.coeff_mk, hli, ↓reduceIte]
          exact Submodule.zero_mem _
      have htRank : w130144 p K n x (c + N * w474531 N c i : ℕ) (g.eval (w130215 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine w903930 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact w704790 (by gcongr) (mulI _ _ _ _ (hg k) (w884406 hIcoMem k))
      have hidAux := w233931 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidAux
      simp only [WittVector.zero_coeff] at hidAux
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have w671225 : θ.coeff (i + 1) =
          -(u ^ p ^ (i + 1) * (g.eval (w130215 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidAux.symm - θ.coeff (i + 1) * hD
      rw [w671225]
      refine Submodule.neg_mem _ (mono ?_ (w527294 _ _ _ _ (hu0 (i + 1) hj) (htRank (i + 1) hj)))
      have hb : c + (c + N * w474531 N c i) ≤ w474531 N c (i + 1) := by
        change _ ≤ 2 * c + (N + 1) * w474531 N c i
        nlinarith [Nat.zero_le (w474531 N c i)]
      calc _ = ((c + (c + N * w474531 N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast w726324 N c hj.le) (main j hj)

private theorem w620442 (N c : ℕ) : ∀ j, w474531 N c j ≤ (N + 3) ^ j * c
  | 0 => by simp [w474531]
  | j + 1 => by
    have ih := w620442 N c j
    have h1 : 1 ≤ (N + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    change 2 * c + (N + 1) * w474531 N c j ≤ _
    rw [pow_succ]
    nlinarith [Nat.zero_le c, Nat.zero_le ((N + 1) * w474531 N c j)]

private theorem w095880 (N c n : ℕ) :
    w474531 N c n ≤ (N + c + n + 2) ^ (N + c + n + 2) := by
  refine (w620442 N c n).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc (N + 3) ^ n * c ≤ (N + c + n + 2) ^ n * (N + c + n + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by omega)
    _ = (N + c + n + 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem w474198 : w395872 := by
  rintro G G' ⟨⟨-, hG⟩, hJA⟩ N c n
  have hidAux : id ≤ G := fun b =>
    (by omega : b ≤ b + 2).trans ((Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG b))
  refine ⟨w474531 N c n, ?_, fun p _ K _ _ η S _ _ x g θ u =>
    w947480 N c n p K η S x g θ u⟩
  set b := N + c + n
  have h1 : 1 ≤ G^[99] b :=
    (Nat.one_le_pow _ _ (by omega)).trans ((hG b).trans
      (Function.monotone_iterate_of_id_le hidAux (by omega : 1 ≤ 99) b))
  calc w474531 N c n ≤ G b := (w095880 N c n).trans (hG b)
    _ = G^[1] b := rfl
    _ ≤ jump G b := Function.monotone_iterate_of_id_le hidAux h1 b
    _ = jump^[1] G b := rfl
    _ ≤ G' b := hJA b

end Arithmetic.V.w618655.MatFld
end

/- P.M89633 -/
/- Prime · 利用素数特征下的幂运算验证代换所需恒等式。 -/
section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition

theorem w757193 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ) (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔ WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y := by
  constructor
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem w831108 (e : ℤ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    e.toNat  %  p ^ m = ((e  %  (p : ℤ) ^ m).toNat + (-e).toNat)  %  p ^ m := by
  have hn : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h1 : ((e  %  (p : ℤ) ^ m).toNat : ℤ) = e  %  (p : ℤ) ^ m := Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  have h2 := Int.toNat_sub_toNat_neg e
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h1, Nat.cast_pow, Int.emod_add_emod]
  congr 1
  linarith

theorem w583475 {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (hvAux : v ^ P = v ^ (r + N)) (hc : c * a = 1) (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N * (y * h + y * c ^ P * u' * hvAux - y * c ^ P * u' * v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2

theorem w370617 : ∀ (p : ℕ) [Fact p.Prime], v704209 p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have hv0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key hv0Aux ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [w757193] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine w583475 (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, WVD.ToIZero.wittVec9 hv0Aux e.toNat, WVD.ToIZero.wittVec9 hv0Aux (_ + _),
      w831108 e hp m]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp m), ← map_pow, WVD.wittEqOne hv0Aux]

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end

/- P.M98947 -/
/- ScaleDenominator · 统一选择分母及其余因子。先逐次放大次数上界，再把对数高度误差吸收到最终估计中。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.v542217 Arithmetic.V.v801307 w856934
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)

set_option maxHeartbeats 400000 in
open w817985 in
theorem w402613 : w467986 := by
  intro denominator G G' hGG' w729032 merge w215121 input w543296 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d
    g δ C0 r hW hn w694876 w694793 hsize hcov hδ hC0Aux hr
  classical
  have bGt := w692435
  have hG := hGG'.1
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w496146 hG g h
  have hle : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hsucc : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hValueNonneg : 0 < δ := by by_contra! h; nlinarith
  have hr0 : 0 < r := by by_contra! h; nlinarith
  have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun _ h => h
  have hnk : n * k ≤ G^[1] g :=
    (w635185 hG (h0 n (by omega)) (h0 k (by omega)) (m := 1) (by norm_num)
      (by norm_num)).2
  have hEval6 : n * k + e + card ζ + card φ ≤ G^[2] g := by
    have := (w635185 hG hnk (h0 (e + card ζ + card φ) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    omega
  obtain ⟨den, cof, num, hden, w473490, hnum, hpres⟩ :=
    w215121 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (G^[2] g) hW hEval6 (w628373 (hle 2) hcov)
  rw [hsucc] at hden w473490 hnum
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G^[3] g) den cof num hn hW hpres
    (by have := hle 3; omega) (w628373 (hle 3) hcov) hden w473490 hnum
  rw [hsucc] at hk'
  obtain ⟨ElimZero, hCz⟩ : ∃ ElimZero : ℕ, ElimZero = G (2 * g) * (1 + card (Option (γ ⊕ (σ ⊕ ν))) * g) := ⟨_, rfl⟩
  have w374708 : ElimZero ≤ G^[4] g := by
    have h2g := (w635185 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have hG2Aux : G (2 * g) ≤ G^[2] g := by rw [← hsucc]; exact hG.1 (by omega)
    have hm : card (Option (γ ⊕ (σ ⊕ ν))) ≤ G^[1] g := by
      have := (w635185 hG (h0 g le_rfl) (h0 1 hg1) (m := 1) (by norm_num)
        (by norm_num)).1
      simp only [Fintype.card_option, Fintype.card_sum]
      omega
    have hmgAux := (w635185 hG hm (h0 g le_rfl) (m := 2) (by norm_num) (by norm_num)).2
    have w200713 := (w635185 hG (h0 1 hg1) hmgAux (m := 3) (by norm_num) (by norm_num)).1
    rw [hCz]
    exact (w635185 hG hG2Aux w200713 (m := 4) (by norm_num) (by norm_num)).2
  have w309768 : card ζ + card φ + d + n * k ≤ G^[4] g := by
    have := (w635185 hG hnk (h0 (card ζ + card φ + d) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    have := it (show 2 ≤ 4 by norm_num)
    omega
  obtain ⟨mat2, w407005, hMatrixBound_9⟩ := merge ζ φ d (n * k) (G^[4] g) (ElimZero : ℝ) w309768 (by exact_mod_cast w374708)
  rw [hsucc] at w407005
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = G^[6] g := ⟨_, rfl⟩
  have hkk' : G^[4] g ≤ km := injRingHom ▸ it (by norm_num)
  have hkkImpl : k + 1 ≤ km := by
    have := (w635185 hG (h0 k (by omega)) (h0 1 hg1) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have w328261 : 0 < km := by omega
  have w991469 : mat2 ≤ km := injRingHom ▸ w407005.trans (it (by norm_num))
  have w974594 : 2 * d * card (σ ⊕ ν) * g ≤ km := by
    have h2Aux_3 := (w635185 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1) (by norm_num)
      (by norm_num)).1
    have hc := (w635185 hG (show 2 * d ≤ G^[1] g by omega)
      (h0 (card (σ ⊕ ν)) (by rw [Fintype.card_sum]; omega)) (m := 2) (by norm_num) (by norm_num)).2
    have := (w635185 hG hc (h0 g le_rfl) (m := 3) (by norm_num) (by norm_num)).2
    have := it (show 3 ≤ 6 by norm_num)
    omega
  have w552678 : d * card γ ≤ km := by
    have := (w635185 hG (h0 d (by omega)) (h0 (card γ) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).2
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have w259516 : 2 * g ≤ km := by
    have := (w635185 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have w172424 : n + km + d + e + card (Option γ) + card (LeadInlCarrier (σ ⊕ ν) φ) +
      card (v834387 ζ φ) + card (Option σ) ≤ G^[7] g := by
    have toIntegerAux : (g + 2) ^ 3 ≤ G^[1] g :=
      (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ g + 2)).trans (hG.2 g)
    have w335495 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have hrestA : n + d + e + card (Option γ) + card (LeadInlCarrier (σ ⊕ ν) φ) + card (v834387 ζ φ) +
        card (Option σ) ≤ G^[1] g := by
      simp only [v801307.LeadInlCarrier, v801307.v834387, Fintype.card_option, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    have := (w635185 hG (le_of_eq injRingHom) hrestA (m := 7) (by norm_num) (by norm_num)).1
    omega
  have hrM : 1 ≤ ((G^[7] g : ℕ) : ℝ) * r := by
    have : (g : ℝ) ≤ G^[7] g := by exact_mod_cast hle 7
    nlinarith
  obtain ⟨w551051, w586188, w049457⟩ := w729032 (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (v834387 ζ φ) (Option σ) den num
    LeadInlCarrier.v412643 (.inr (.inr 0)) n km d e (G^[7] g) r hn w328261 w172424
    (w814784 (it (by norm_num)) hden) (fun l => w814784 (it (by norm_num)) (hnum l)) hrM
  rw [hsucc] at w586188
  have w353351 : 0 < w551051 := by
    by_contra! h
    have : ((G^[8] g : ℕ) : ℝ) * w551051 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w587352 : G^[99] g ≤ G' g := hGG'.2 g
  have w402699 : (2 * d * card γ + 1) * G^[8] g ≤ G' g := by
    have h1 : 2 * d * card γ + 1 ≤ G^[8] g := by
      have h2Aux_3 := (w635185 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1)
        (by norm_num) (by norm_num)).1
      have hc := (w635185 hG (show 2 * d ≤ G^[1] g by omega) (h0 (card γ) (by omega))
        (m := 2) (by norm_num) (by norm_num)).2
      have := (w635185 hG hc (h0 1 hg1) (m := 3) (by norm_num) (by norm_num)).1
      have := it (show 3 ≤ 8 by norm_num)
      omega
    exact ((w635185 hG h1 le_rfl (m := 9) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans w587352
  have w037486 : g * (2 * (d + 1) * mat2 + 1) ≤ G' g := by
    have h2Aux_3 := (w635185 hG (h0 (d + 1) (by omega)) (h0 (d + 1) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).1
    have hN := (w635185 hG (show 2 * (d + 1) ≤ G^[1] g by omega) w407005 (m := 6)
      (by norm_num) (by norm_num)).2
    have hN1 := (w635185 hG hN (h0 1 hg1) (m := 7) (by norm_num) (by norm_num)).1
    exact ((w635185 hG (h0 g le_rfl) hN1 (m := 8) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans w587352
  have hkN : (mat2 : ℝ) ≤ km := by exact_mod_cast w991469
  have w633647 : 2 * d * Fintype.card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast w974594
  have w972647 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast w552678
  have w837573 : (0 : ℝ) < km := by exact_mod_cast w328261
  have w866273 : 1 / (km : ℝ) ≤ δ / 2 := by
    have : (2 * g : ℝ) ≤ km := by exact_mod_cast w259516
    rw [div_le_div_iff₀ w837573 two_pos]
    nlinarith
  obtain ⟨ackBd4, kAux⟩ : ∃ ackBd4 : ℝ,
      ackBd4 = min 1 (min (w551051 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * mat2 + 1))) := ⟨_, rfl⟩
  have w425593 : 0 < ackBd4 := by rw [kAux]; positivity
  have w897975 : ackBd4 ≤ 1 := by rw [kAux]; exact min_le_left _ _
  have w020675 : ackBd4 ≤ w551051 / (2 * d * Fintype.card γ + 1) := by
    rw [kAux]; exact (min_le_right _ _).trans (min_le_left _ _)
  have w382497 : ackBd4 ≤ δ / (2 * (d + 1) * mat2 + 1) := by
    rw [kAux]; exact (min_le_right _ _).trans (min_le_right _ _)
  have w048134 : 2 * d * Fintype.card γ * ackBd4 ≤ w551051 := by
    have := (le_div_iff₀ (by positivity)).mp w020675
    linear_combination this + w425593.le
  have hMulEqLeMulOfOneLeLeft : ((d : ℝ) + 1) * mat2 * ackBd4 ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp w382497
    linear_combination this / 2 + w425593.le / 2
  refine ⟨ackBd4, ?_, ?_⟩
  · have w949047 : ((G^[8] g : ℕ) : ℝ) * (2 * d * card γ + 1) ≤ G' g := by
      rw [mul_comm]; exact_mod_cast w402699
    have w037945 : (g : ℝ) * (2 * (d + 1) * mat2 + 1) ≤ G' g := by exact_mod_cast w037486
    have w732275 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg1.trans ((hle 99).trans w587352)
    have w369139 : (0 : ℝ) ≤ G' g := by linarith
    rw [kAux, mul_min_of_nonneg _ _ w369139, mul_min_of_nonneg _ _ w369139, mul_one]
    refine le_min w732275 (le_min ?_ ?_)
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * d * card γ + 1 : ℝ) ≤ (2 * d * card γ + 1) * ((G^[8] g : ℕ) * w551051) :=
            le_mul_of_one_le_right (by positivity) w586188
        _ = ((G^[8] g : ℕ) * (2 * d * card γ + 1)) * w551051 := by ring
        _ ≤ G' g * w551051 := mul_le_mul_of_nonneg_right w949047 w353351.le
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * (d + 1) * mat2 + 1 : ℝ) ≤ (2 * (d + 1) * mat2 + 1) * (g * δ) :=
            le_mul_of_one_le_right (by positivity) hδ
        _ = (g * (2 * (d + 1) * mat2 + 1)) * δ := by ring
        _ ≤ G' g * δ := mul_le_mul_of_nonneg_right w037945 hValueNonneg.le
  intro F _ _ hd J c t ϑ a b hdisc hI hc httAux hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have w331450 : logDiscr F ≤ ackBd4 * J := hdisc
  have w148091 : 1 ≤ logDiscr F := (bGt F).1
  have hJ0Aux : 0 < J := by
    by_contra h
    have : ackBd4 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w425593.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJ0Aux.le w897975
    linarith
  have w036293 : logDiscr F ≤ J := w331450.trans (mul_le_of_le_one_left hJ0Aux.le w897975)
  have w721259 : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((bGt F).2 x 0).2.2.2.1
  have w509994 : ∀ m : ℤ, varLocalHeight (m : 𝓞 F) = intHt m := fun m => ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have w564648 : J ≤ g * J := le_mul_of_one_le_left hJ0Aux.le w939040
  have hcg : ∀ j, ht (c j) ≤ g * J := fun j =>
    ((hc j).trans (mul_le_of_le_one_left hJ0Aux.le w897975)).trans w564648
  have eqnCutSubIff : ∀ l, ht (t l) ≤ g * J := fun l =>
    (httAux l).trans (mul_le_mul_of_nonneg_right hC0Aux hJ0Aux.le)
  have w897770 : ht ϑ ≤ g * J := hValuePos_4.trans (mul_le_mul_of_nonneg_right hC0Aux hJ0Aux.le)
  have hz : ∀ f i, ht (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) ≤ ElimZero * J := fun f i => by
    rw [hCz]; exact w688679 quot hJ1 hcov.1 (hcov.2.2.1 f i) hcg eqnCutSubIff w897770 hD
  have w312551 : ∀ f, w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D ≠ 0 ∧
      ht (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) ≤ ElimZero * J := fun f => ⟨div_ne_zero (hβ f) hD,
    by rw [hCz]; exact w688679 quot hJ1 hcov.1 (hcov.2.2.2 f) hcg eqnCutSubIff w897770 hD⟩
  obtain ⟨SFIneq, pointSubmod_2, w882282, w385388, hyc⟩ := denominator F γ c
  obtain ⟨PrimrecPredEncCondition, isSymmOneUnivEq, w745876, w249528, w500833⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ackBd4 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ackBd4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (g * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, g * J := Finset.sum_le_sum fun l _ => eqnCutSubIff l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w365406 : Real.log SFIneq ≤ d * (Fintype.card γ * (ackBd4 * J)) := by
    rw [← hdR]; exact w385388.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have w430943 : ∀ g, varLocalHeight (pointSubmod_2 g) ≤ 2 * d * (Fintype.card γ * (ackBd4 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have w768488 : Real.log PrimrecPredEncCondition ≤ d * (Fintype.card (σ ⊕ ν) * (g * J)) := by
    rw [← hdR]; exact w249528.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have w639003 : ∀ l, varLocalHeight (isSymmOneUnivEq l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) := fun l => by
    rw [← hdR]; exact (w500833 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have w261530 : varLocalHeight (SFIneq : 𝓞 F) = Real.log SFIneq := by
    rw [← w154764 SFIneq w882282, ← w509994]; norm_cast
  have w860208 : varLocalHeight (PrimrecPredEncCondition : 𝓞 F) = Real.log PrimrecPredEncCondition := by
    rw [← w154764 PrimrecPredEncCondition w745876, ← w509994]; norm_cast
  have w715338 : 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right w633647 hJ0Aux.le
    linarith
  obtain ⟨nn, ww, w580876, gg, U, M, μ, w773892, w698586, w653346, hyg, w359384, w984884, hU0Aux, w340323, hM0Aux, w527116, w491374, hS0, hidAux,
      hnorm⟩ :=
    hMatrixBound_9 F hd J (fun f i => w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D)
      (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b w036293 hz w312551 hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have real32 : 0 ≤ w773892 := (w721259 _).trans (w653346 pairIdentity true).2.1
  have w854187 : 0 ≤ w698586 := (w721259 _).trans (hyg pairIdentity).1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PrimrecPredEncCondition : 𝓞 F) isSymmOneUnivEq)
    (Sum.elim
      (fun q => if q.2 = 2 then w580876 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : v834387 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzA : LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (SFIneq : 𝓞 F) pointSubmod_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then w698586 / J else if q.2 = 3 then (km : ℝ) else w773892 / J)
        (fun j => if j = 0 then (km : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (km : ℝ) fun _ => w773892 / J)
  have hxd : ∀ f s, x (LeadInlCarrier.v796865 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = w580876 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP :=
    (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (pointSubmod_2 g) = algebraMap (𝓞 F) F (SFIneq : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (isSymmOneUnivEq l) = algebraMap (𝓞 F) F (PrimrecPredEncCondition : 𝓞 F) * t l
      rw [map_natCast]; exact (w500833 l).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨w248341, -, w286332⟩ := hP
  have hBallMembership_2 := fun j s =>
    w980571 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (w021680 c t 𝒜.D)
    (fun f => w930919 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.v796865 f true)) ^ (n * k)
      / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (w580876 f : F) * nn f true ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have w578794 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.v796865 f false)) ^ (n * k)
      / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodA : ∏ f, w930919 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeA : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h =>
    hu (inj (by rw [h, map_zero]))
  have hunit :
      IsUnit (w021680 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))
        den) := by
    refine w248341.mpr
      ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeA (Nat.cast_ne_zero.mpr w882282.ne'))
    · exact isUnit_iff_ne_zero.mpr (hNeA (Nat.cast_ne_zero.mpr w745876.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNeA (w653346 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNeA hU0Aux)
      · exact isUnit_iff_ne_zero.mpr (hNeA hM0Aux)
    · rw [hBallMembership_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodA hS0)
  have hden : algebraMap (𝓞 F) F (w021680 c' x den) =
      w021680 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    w890621 _ _ _
  have hrel := (w286332 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change w021680 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) := ((w653346 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, w578794]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, w930919 c t ϑ (𝒜.β f)) * hidAux⟩
  have w023701 : (mat2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0Aux.le
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ackBd4 * J))) ≤ w551051 * J := by
    have := mul_le_mul_of_nonneg_right w048134 hJ0Aux.le
    linear_combination this
  have w574633 : 0 ≤ (d : ℝ) * (Fintype.card γ * (ackBd4 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (g * J)) := by positivity
  have hptAux : w980936 den num km w551051 J c' zzA τ (SFIneq : ℤ) := by
    refine ⟨w331450.trans (mul_le_mul_of_nonneg_right ?_ hJ0Aux.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : ackBd4 ≤ w551051 := w020675.trans (div_le_self w353351.le
        (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        change varLocalHeight (SFIneq : 𝓞 F) ≤ w551051 * J
        rw [w261530]
        linear_combination w365406 + w574633 + hcJ
      | some g =>
        change varLocalHeight (pointSubmod_2 g) ≤ w551051 * J
        linear_combination w430943 g + hcJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight (PrimrecPredEncCondition : 𝓞 F) ≤ km * J
          rw [w860208]
          linear_combination w768488 + hpost + w715338
        | some l =>
          exact ⟨(w639003 l).trans w715338, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f false) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (w653346 f false).2.1
          · change w773892 / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f true) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (w653346 f true).2.1
          · change w773892 / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (w580876 f) ≤ w698586 / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hyg f).1
          · change w698586 / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact w984884.trans w023701
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg f) ≤ km * J
          exact (hyg f).2.trans w023701
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight U ≤ km * J
          exact w340323.trans w023701
        · refine ⟨?_, ?_⟩
          · change varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']
          · change varLocalHeight M / J ≤ km
            rw [div_le_iff₀ hJ0Aux]
            exact (w527116.trans (mul_le_mul_of_nonneg_left w036293 (Nat.cast_nonneg mat2))).trans w023701
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight μ ≤ km * J
          exact w491374.trans w023701
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww f s i) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact ((w653346 f s).2.2 i).2
          · change w773892 / J ≤ km
            rw [div_le_iff₀ hJ0Aux]; exact w359384.trans w023701
    · intro h0
      have h0Aux : w021680 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Aux, map_zero])
    · intro l
      change w021680 c' x den * w' l = w021680 c' x (num l)
      apply inj
      rw [map_mul, hden, w890621]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr w882282.ne', ?_⟩
      rw [w154764 SFIneq w882282]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ0Aux.le w897975)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right w972647 hJ0Aux.le
      linear_combination w365406 + h1 + h2
  have w950555 : 0 ≤ varLocalHeight M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) := by
    have := w721259 M
    positivity
  have w572919 : ((d : ℝ) * (varLocalHeight M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) + 1 / km) * J ≤
      intHt (Algebra.norm ℤ (zzA (.inl (.inr (.inr 0))))) := by
    change _ ≤ intHt (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (varLocalHeight M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) + 1 / km) * J =
        d * varLocalHeight M + d * (w698586 + ((n * k : ℕ) : ℝ) * w773892) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * varLocalHeight M ≤ d * (mat2 * logDiscr F) := mul_le_mul_of_nonneg_left w527116 (Nat.cast_nonneg d)
    have w978127 : ((d : ℝ) + 1) * mat2 * logDiscr F ≤ ((d : ℝ) + 1) * mat2 * (ackBd4 * J) :=
      mul_le_mul_of_nonneg_left w331450 (by positivity)
    have h_c : ((d : ℝ) + 1) * mat2 * ackBd4 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft hJ0Aux.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right w866273 hJ0Aux.le
    linear_combination hnorm + horder + h_a + w978127 + h_c + h_e
  have hfam : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (SFIneq : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (APF.ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.v412643
        (.inr (.inr 0)) τ
        (varLocalHeight M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) e km := by
    intro p _ hp coprimeCard s
    have w426988 : ¬ p ∣ SFIneq := fun h => coprimeCard (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (SFIneq : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (SFIneq : WittVector p (APF.ResGeo.PFC p)).coeff 0 =
          WittVector.constantCoeff (SFIneq : WittVector p (APF.ResGeo.PFC p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => w426988 ((CharP.cast_eq_zero_iff (APF.ResGeo.PFC p) p SFIneq).mp h0)
    have hu : s (SFIneq : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatAux := w062239 hI SFIneq pointSubmod_2 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, listHeightLog, w768426, w834938, hQ⟩ := w694793 p (by omega) _ hsatAux
    have w673740 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmod_2 g)) := fun g => by
      change s (pointSubmod_2 g) = s (SFIneq : 𝓞 F) * (↑hsN.unit⁻¹ * s (pointSubmod_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.v796865 f true)) ≤ w773892 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ w698586 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ w773892 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ w673740 m Q A R h listHeightLog w768426 w834938 hQ τ (w773892 / J) (w698586 / J)
      (div_nonneg real32 hJ0Aux.le) hτ km hkk'
  have hform := w049457 F hd J _ c' zzA τ (SFIneq : ℤ) hptAux w950555 w572919 hfam
  exact w302894 bGt _ (PrimrecPredEncCondition : 𝓞 F) (Nat.cast_ne_zero.mpr w745876.ne')
    (fun l => isSymmOneUnivEq (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (w500833 (.inl l)).1) hform


end Arithmetic.V.w618655.MatFld
end
end

/- P.M19627 -/
/- LiftCondition10 · 在增长函数的迭代下提升模型参数，保持接近度假设。 -/
section
namespace Arithmetic.V.w618655.w798481
open MvPolynomial w682428

private theorem w331226 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w761753 {G : ℕ → ℕ} (hG : ValH G) {c x y : ℕ} (hx : x ≤ c + 2)
    (hy : y ≤ c + 2) : x ^ y ≤ G c :=
  (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right (by omega) hy).trans (hG.2 c))

private theorem w469123 {G : ℕ → ℕ} (hG : ValH G) (b i k : ℕ) :
    G^[i] b ≤ G^[i + k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (w331226 hG _).le

private theorem normLeEval {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (g + 1) ≤ G' g ∧ (2 ^ G (G (g + 1))).factorial ≤ G' g ∧ 2 ^ g ≤ G' g ∧
      G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial * 2 ^ G (G (g + 1)))) *
        (2 ^ g) ^ G (g + 1) ≤ 2 ^ G' g := by
  obtain ⟨hG, hG'⟩ := h
  have hs : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' _ _ _
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    exact (hk ▸ w469123 hG g i k).trans (hG' g)
  have h1 : G g = G^[1] g := rfl
  have hB : G (g + 1) ≤ G^[2] g := by
    rw [hs 1, ← h1]
    exact hG.1 (w331226 hG g)
  have hg2 : g ≤ G^[2] g := w469123 hG g 0 2
  have w297803 : G (G (g + 1)) ≤ G^[3] g := by rw [hs 2]; exact hG.1 hB
  have hN : 2 ^ G (G (g + 1)) ≤ G^[4] g := by
    rw [hs 3]
    exact (w761753 hG (by omega) (by omega)).trans (hG.1 w297803)
  have hR : (2 ^ G (G (g + 1))).factorial ≤ G^[5] g := by
    rw [hs 4]
    exact (Nat.factorial_le_pow _).trans ((w761753 hG (by omega) (by omega)).trans (hG.1 hN))
  have ltTransPolyEqLt : G^[3] g ≤ G^[4] g := w469123 hG g 3 1
  have w238474 : G^[4] g ≤ G^[5] g := w469123 hG g 4 1
  have memComplSingletonIff_5 : G^[2] g ≤ G^[3] g := w469123 hG g 2 1
  have w524026 : (G (g + 1) + 1) ^ g ≤ G^[3] g := by
    rw [hs 2]
    exact w761753 hG (by omega) (by omega)
  have hexpAux : (2 ^ g) ^ G (g + 1) ≤ G^[4] g := by
    rw [← pow_mul, hs 3]
    refine w761753 hG (by omega) ?_
    have : g * G (g + 1) ≤ G^[3] g := by
      rw [hs 2]
      have hsq : G^[2] g * G^[2] g ≤ (G^[2] g + 2) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul hg2 hB).trans (hsq.trans (w761753 hG (le_refl _) (by omega)))
    omega
  have h4 : 4 ≤ G^[5] g := by
    have dep131 : G^[1] g ≤ G^[5] g := w469123 hG g 1 4
    rw [Function.iterate_one] at dep131
    refine le_trans ?_ ((hG.2 g).trans dep131)
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hprodA : G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial *
      2 ^ G (G (g + 1)))) * (2 ^ g) ^ G (g + 1) ≤ (G^[5] g) ^ 5 := by
    calc _ ≤ G^[5] g * (G^[5] g * (G^[5] g * G^[5] g)) * G^[5] g :=
          Nat.mul_le_mul (Nat.mul_le_mul (hB.trans (memComplSingletonIff_5.trans (ltTransPolyEqLt.trans w238474)))
            (Nat.mul_le_mul (w524026.trans (ltTransPolyEqLt.trans w238474)) (Nat.mul_le_mul hR (hN.trans w238474))))
            (hexpAux.trans w238474)
      _ = (G^[5] g) ^ 5 := by ring
  refine ⟨hB.trans (hle 2 (by norm_num)), hR.trans (hle 5 (by norm_num)),
    (w761753 (c := g) hG (by omega) (by omega)).trans ((hG.1 hg2).trans ?_), ?_⟩
  · rw [← hs 2]
    exact hle 3 (by norm_num)
  · refine hprodA.trans ((w761753 (c := G^[5] g) hG (by omega) (by omega)).trans ?_)
    rw [← hs 5]
    exact (hle 6 (by norm_num)).trans Nat.lt_two_pow_self.le

private theorem w722959 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ}
    {p : MvPolynomial τ ℤ} (hp : BddDegA g p) : w854558 (g + 1) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (eval fun o : Option τ => o.elim (eval 0 p + 1) 0) h0
    simp [eval_rename, Function.comp_def] at this
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (by omega))
      ((totalDegree_rename_le _ _).trans (hp.1.trans (by omega))))
  · change w879643 (X none - rename some p) ≤ 2 ^ (g + 1)
    have hEval4 : w879643 (rename some p) ≤ w879643 p := by
      rw [rename_eq_aeval]
      refine (w861881 _ le_rfl (fun i => ?_) p).trans (by simp)
      simpa using (w075989 (some i) 1).le
    have hX : w879643 (X none : MvPolynomial (Option τ) ℤ) = 1 := by simpa using w075989 none 1
    have := (w940600 (X none) (-rename some p)).trans
      (Nat.add_le_add hX.le ((w995382 _).le.trans (hEval4.trans hp.2)))
    rw [sub_eq_add_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    omega
  · simp [aeval_rename, Function.comp_def]

private theorem w814191 {K : Type} [Field K] [CharZero K] {n : ℕ}
    {w : Empty → K} {x : K} (h : w913216 n w x) : ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2 ^ n ∧
      q.natAbs ≤ 2 ^ n ∧ (q : K) * x = p := by
  obtain ⟨a, b, ha, hb, hb0Aux, hab⟩ := h
  have singleIdentity : aeval w a = (a.coeff 0 : K) := by
    conv_lhs => rw [a.eq_C_of_isEmpty]
    simp
  have evalIdentity : aeval w b = (b.coeff 0 : K) := by
    conv_lhs => rw [b.eq_C_of_isEmpty]
    simp
  rw [singleIdentity, evalIdentity] at hab
  rw [evalIdentity] at hb0Aux
  exact ⟨a.coeff 0, b.coeff 0, fun h => hb0Aux (by simp [h]),
    (w815113 a 0).trans ha.2, (w815113 b 0).trans hb.2, hab⟩

private theorem w751979 {ι K : Type} [CommRing K] [Algebra (MvPolynomial ι ℚ) K]
    (p : MvPolynomial ι ℤ) : aeval (fun i => algebraMap (MvPolynomial ι ℚ) K (X i)) p =
      algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w236424 {G G' : ℕ → ℕ} (hlift : Lift G G') (w362630 : CardAbs.Quot G)
    (hInt : CardAbs.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hcard : Fintype.card ι + Fintype.card κ + m ≤ g)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ BddDegA g (f k)) (hι : 1 ≤ Fintype.card ι)
    (w459184 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range fun k =>
      map (Int.castRingHom ℚ) (f k))) (X i : MvPolynomial ι ℚ))
    (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial ι ℚ) K]
    (hK : Function.Injective (algebraMap (MvPolynomial ι ℚ) K)) (i : ι) :
    ∃ a : κ → MvPolynomial ι ℤ,
      (∀ k, (a k).IsHomogeneous (G (g + 1) - m) ∧ BddDegA (G' g) (a k)) ∧
        ∑ k, a k * f k = C ((2 ^ G (G (g + 1))).factorial : ℤ) * X i ^ G (g + 1) := by
  classical
  obtain ⟨w489823, -, -, hprodA⟩ := normLeEval hlift g
  set B := G (g + 1) with hBdefA
  set submodAux_35 := 2 ^ G B with hNBd4
  set R := submodAux_35.factorial with hSmEqMaxSm
  have hgB : g + 1 ≤ B := (w331226 hlift.1 (g + 1)).le
  let ψ := (algebraMap (MvPolynomial ι ℚ) K).toRatAlgHom
  let y : ι → K := fun j => algebraMap (MvPolynomial ι ℚ) K (X j)
  have hy : AlgebraicIndependent ℚ y := (algebraicIndependent_X ι ℚ).map' (f := ψ) hK
  let E : w198150 := { K := K, τ := ι, y := y, indep := hy }
  have hyp : ∀ p : MvPolynomial ι ℤ,
      aeval y p = algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) :=
    w751979
  have hinj : Function.Injective (aeval y : MvPolynomial ι ℤ → K) := fun p q h => by
    rw [hyp, hyp] at h
    exact map_injective _ Int.cast_injective (hK h)
  let z : κ → K := fun k => aeval y (f k)
  let c0 : Empty → K := fun e => e.elim
  have w010605 : E.FamA (g + 1) c0 := ⟨by change Fintype.card ι ≤ g + 1; omega, by simp,
    fun e => e.elim⟩
  have w625199 : E.FamA (g + 1) z := ⟨by change Fintype.card ι ≤ g + 1; omega, by omega,
    fun k => w722959 y (hf k).2⟩
  have w584348 : E.FamA B c0 := ⟨by change Fintype.card ι ≤ B; omega, by simp, fun e => e.elim⟩
  have hx : w854558 (g + 1) E.y (y i) := by
    have w598021 : BddDegA g (X i : MvPolynomial ι ℤ) := ⟨(totalDegree_X i).le.trans (by omega),
      by change w879643 _ ≤ _; simpa using (w075989 i 1).le.trans Nat.one_le_two_pow⟩
    simpa using w722959 y w598021
  have hint : IsIntegral (Algebra.adjoin (gen c0) (Set.range z)) (y i) := by
    let A0A := Algebra.adjoin ℚ (Set.range fun k => map (Int.castRingHom ℚ) (f k))
    let S0 := Algebra.adjoin (gen c0) (Set.range z)
    have hle : A0A ≤ (S0.restrictScalars ℚ).comap ψ := Algebra.adjoin_le (by
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
      have : ψ (map (Int.castRingHom ℚ) (f k)) = z k := (hyp (f k)).symm
      rw [this]
      exact Algebra.subset_adjoin ⟨k, rfl⟩)
    let φ : A0A →+* S0 :=
      { toFun := fun r => ⟨ψ r, hle r.2⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun a b => Subtype.ext (map_mul ψ (a : MvPolynomial ι ℚ) b)
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun a b => Subtype.ext (map_add ψ (a : MvPolynomial ι ℚ) b) }
    exact IsIntegral.map_of_comp_eq φ ψ.toRingHom (RingHom.ext fun r => rfl) (w459184 i)
  obtain ⟨W, w939007, hWEqPoly, hWcImpl, w179694⟩ := hInt E (g + 1) Empty κ c0 z (y i) w010605 w625199 hx hint
  set d := W.natDegree with hd
  have hq : ∀ j α, ∃ e : ℤ, (e : K) = R * ((W.coeff j).coeff α : K) ∧ e.natAbs ≤ R * submodAux_35 := by
    intro j α
    obtain ⟨p, q, hq0Aux, hp, hqb, hpq⟩ := w814191
      (w362630 E B Empty c0 _ w584348 ((hWcImpl j).2 α) ((W.coeff j).coeff α).2)
    have hdvd : q ∣ (R : ℤ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial (Int.natAbs_pos.2 hq0Aux) hqb))
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨p * t, ?_, ?_⟩
    · have htKImpl : (R : K) = (q : K) * t := by exact_mod_cast ht
      rw [htKImpl, Int.cast_mul, ← hpq]
      ring
    · have normAddLe : t.natAbs ≤ R := by
        have := congrArg Int.natAbs ht
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        rw [this]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hq0Aux)
      rw [Int.natAbs_mul, mul_comm]
      exact Nat.mul_le_mul normAddLe hp
  choose cf hcf using hq
  let qp : ℕ → MvPolynomial κ ℤ := fun j => ∑ α ∈ (W.coeff j).support, monomial α (cf j α)
  have hIrrE : ∀ j, aeval z (qp j) = R * aeval z (W.coeff j) := by
    intro j
    conv_rhs => rw [(W.coeff j).as_sum]
    simp only [qp, map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc]
    congr 1
    simp only [eq_intCast]
    exact (hcf j α).1
  have hrel : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, aeval f (qp j) * X i ^ j = 0 := by
    apply hinj
    have haf : ∀ q, aeval y (aeval f q) = aeval z q := fun q => by
      rw [← AlgHom.comp_apply, comp_aeval]
    have hW := w179694
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, w939007.coeff_natDegree] at hW
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, one_mul] at hW
    simp only [map_add, map_mul, map_pow, aeval_X, map_sum, haf, hIrrE, map_zero]
    have w784561 : aeval y (C (R : ℤ)) = (R : K) := by simp
    rw [w784561]
    calc _ = (R : K) * (∑ j ∈ Finset.range d, aeval z (W.coeff j) * y i ^ j + y i ^ d) := by
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hW, mul_zero]
  choose s hs using fun j => w007020 (qp j)
  let b : κ → MvPolynomial ι ℤ := fun k => ∑ j ∈ Finset.range d, aeval f (s j k) * X i ^ j
  have w813154 : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j +
      ∑ k, b k * f k = 0 := by
    rw [← hrel, add_assoc]
    congr 1
    have hexpAux : ∀ j, aeval f (qp j) = C ((qp j).coeff 0) + ∑ k, aeval f (s j k) * f k := by
      intro j
      conv_lhs => rw [(hs j).1]
      simp [mul_comm]
    simp only [hexpAux, add_mul, Finset.sum_add_distrib, Finset.sum_mul, b]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hmid : homogeneousComponent d
      (∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_C_mul_X_pow _ _ _)), ite_eq_right]
    simp only [Finset.mem_range] at hj
    omega
  have hlast : homogeneousComponent d (∑ k, b k * f k) =
      ∑ k, if m ≤ d then homogeneousComponent (d - m) (b k) * f k else 0 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => w216889 (hf k).1 d
  have h := congrArg (homogeneousComponent d) w813154
  rw [map_add, map_add, map_zero, homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow _ _ _),
    hmid, add_zero, hlast] at h
  have hR0Aux : (R : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  by_cases hmdImpl : m ≤ d
  swap
  · simp only [hmdImpl, ite_false, Finset.sum_const_zero, add_zero] at h
    rw [C_mul_X_pow_eq_monomial, monomial_eq_zero] at h
    exact absurd h hR0Aux
  simp only [hmdImpl, ite_true] at h
  have w600512 : d ≤ B := hWEqPoly
  have w862310 : ∀ j, (qp j).totalDegree ≤ B := fun j => by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans (hWcImpl j).1)
  have w826185 : ∀ j, w879643 (qp j) ≤ (B + 1) ^ g * (R * submodAux_35) := fun j => by
    refine (w948875 _ _).trans ?_
    simp_rw [w697656]
    refine (Finset.sum_le_card_nsmul _ _ _ fun α _ => (hcf j α).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((w797177 _).trans ?_)
    exact (Nat.pow_le_pow_left (by have := (hWcImpl j).1; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨fun k => -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)), fun k => ?_, ?_⟩
  · have hhom : (-(X i ^ (B - d) * homogeneousComponent (d - m) (b k))).IsHomogeneous (B - m) := by
      have := ((isHomogeneous_X_pow (R := ℤ) i (B - d)).mul
        (homogeneousComponent_isHomogeneous (d - m) (b k))).neg
      rwa [show B - d + (d - m) = B - m by omega] at this
    refine ⟨hhom, hhom.totalDegree_le.trans (by omega), ?_⟩
    have hAevalEq_108 : ∀ j, w879643 (aeval f (s j k)) ≤ (B + 1) ^ g * (R * submodAux_35) * (2 ^ g) ^ B := fun j =>
      (w861881 f Nat.one_le_two_pow (fun k => (hf k).2.2) _).trans
        (Nat.mul_le_mul (((hs j).2 k).1.trans (w826185 j))
          (Nat.pow_le_pow_right (by positivity) ((((hs j).2 k).2).trans (w862310 j))))
    have w496579 : w879643 (b k) ≤ B * ((B + 1) ^ g * (R * submodAux_35) * (2 ^ g) ^ B) := by
      refine (w948875 _ _).trans ((Finset.sum_le_card_nsmul _ _
        ((B + 1) ^ g * (R * submodAux_35) * (2 ^ g) ^ B) fun j _ => ?_).trans ?_)
      · exact (w807457 _ _).trans (by rw [w075989, mul_one]; exact hAevalEq_108 j)
      · rw [Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ w600512
    change w879643 _ ≤ _
    rw [w995382]
    refine (w807457 _ _).trans ?_
    rw [w075989, one_mul]
    exact (w812080 _ _).trans
      (w496579.trans (le_trans (le_of_eq (by ring)) hprodA))
  · calc ∑ k, -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)) * f k
        = -(X i ^ (B - d) * ∑ k, homogeneousComponent (d - m) (b k) * f k) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = X i ^ (B - d) * (C (R : ℤ) * X i ^ d) := by
          rw [eq_neg_of_add_eq_zero_right h]
          ring
      _ = C (R : ℤ) * X i ^ B := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel w600512]

theorem w174525 : w681193 := by
  intro G G' hlift w947525 g m ι κ _ _ f hcard hf hzeroA
  obtain ⟨-, -, -, -, w362630, -, -, -, -, -, hInt, -⟩ := w947525
  obtain ⟨w489823, isOfOrder5, w119071, hprodA⟩ := normLeEval hlift g
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, 1, 0, one_pos, Nat.one_le_two_pow.trans w119071, fun i => isEmptyElim i⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).1.totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun (hzeroA (fun _ => 1) fun k => by rw [hC k, h k]; simp) i₀
      simp at this
    set c := (f k₀).coeff 0 with hc
    have w715245 : f k₀ = C c := hC k₀
    refine ⟨0, c.natAbs, fun _ k => if k = k₀ then C c.sign else 0, Int.natAbs_pos.2 hk₀,
      (w815113 _ _).trans ((hf k₀).2.2.trans w119071), fun i => ⟨fun k => ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · refine ⟨isHomogeneous_C _ _, (totalDegree_C _).le.trans (Nat.zero_le _), ?_⟩
        change w879643 _ ≤ _
        rw [C_apply, w697656]
        refine le_trans ?_ Nat.one_le_two_pow
        rcases Int.sign_trichotomy c with h | h | h <;> simp [h]
      · exact ⟨isHomogeneous_zero _ _ _, by simp, by simp⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [w715245, ← C_mul, Int.sign_mul_self]
      simp
  · obtain ⟨N, hN⟩ := w945877 f hzeroA
    have hNeA : Nonempty ι := ⟨i₀⟩
    have hgB : g + 1 ≤ G (g + 1) := (w331226 hlift.1 (g + 1)).le
    choose a ha using w236424 hlift w362630 hInt f hcard hf Fintype.card_pos
      (w420376 _ hm (fun k => (hf k).1.map _) hN)
      (FractionRing (MvPolynomial ι ℚ)) (IsFractionRing.injective _ _)
    exact ⟨G (g + 1) - m, _, a, Nat.factorial_pos _, isOfOrder5, fun i => ⟨fun k => (ha i).1 k, by
      rw [Nat.sub_add_cancel (by omega)]
      exact (ha i).2⟩⟩

end Arithmetic.V.w618655.w798481
end

/- P.M57952 -/
/- LiftCondition3 · 用整系数绝对值之和控制展开时的系数增长。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open Polynomial

section norm
variable {σ : Type}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w954784 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  have hP : w661807 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : w661807 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc w661807 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = w661807 P + w661807 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem w396325 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w954784 _ _).trans (Nat.add_le_add_left ih _)

private theorem w502933 (d : σ →₀ ℕ) (r : ℤ) :
    w661807 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [w661807, MvPolynomial.support_monomial, h]

private theorem w198592 (r : ℤ) :
    w661807 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, w502933]

private theorem w991755 : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, w198592]
  rfl

private theorem w720811 (n : ℕ) : w661807 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), w198592, Int.natAbs_natCast]

private theorem w342055 (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, MvPolynomial.support_neg]

private theorem w360945 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (w396325 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => w396325 _ _).trans_eq ?_
  simp only [w502933, Int.natAbs_mul]
  rw [w661807, w661807, Finset.sum_mul_sum]

private theorem w705428 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w991755]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w360945 _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section w425678
variable (N : ℕ)

private def w812800 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def w505198 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then w812800 N (N - j) else 0

private def w746609 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w505198 N (m + 1) -
      ∑ i ∈ Finset.range m, w505198 N (i + 1) * w746609 (m - i)

private def w654066 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w812800 N (f t + 1)) *
      w746609 N (∑ t, ((f t : ℕ) + 1))

end w425678

section evaluation
open Arithmetic.V.v748001
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem w929025 {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem w770223 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem w345291 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (w812800 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold w812800
  split_ifs with h h'
  · simp
  · subst h'
    rw [w929025 ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((w770223 ε).trans_lt (by omega))]

private theorem w733660 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem w074545 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (w505198 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold w505198
  split_ifs with h
  · rw [w345291, w929025 ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, w733660 ε (by omega), mul_zero]

private theorem w007859 {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem w053241 (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [w007859] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem w743062 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (w746609 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [w746609]
    | succ m =>
      rw [w746609, w053241 ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, w074545]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem v551194 (j : Fin N) :
    expBd ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := w770223 ε; omega)
  rw [expBd, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem w159687 (E : ℕ) : w754724 E (w654066 N E) := by
  intro S _ ε
  simp only [w654066, map_sum, map_mul, map_prod, map_natCast, w345291,
    w743062, v551194, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section normLeEval
variable (N : ℕ)

private theorem w074246 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem w881937 (j : ℕ) : (w812800 N j).totalDegree ≤ 1 := by
  unfold w812800
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem w480458 (j : ℕ) : w661807 (w812800 N j) ≤ 1 := by
  unfold w812800
  split_ifs
  · rw [MvPolynomial.X, w502933]
    rfl
  · rw [w991755]
  · simp [w661807]

private theorem w215316 (j : ℕ) : (w505198 N j).totalDegree ≤ 1 := by
  unfold w505198
  split_ifs
  · exact w881937 N _
  · simp

private theorem w316066 (j : ℕ) : w661807 (w505198 N j) ≤ 1 := by
  unfold w505198
  split_ifs
  · exact w480458 N _
  · simp [w661807]

private theorem w129807 (k : ℕ) : (w746609 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [w746609, w074246]
    | succ m =>
      rw [w746609]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, w074246]
        have := w215316 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := w215316 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem w264587 (k : ℕ) :
    w661807 (w746609 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [w746609, w720811]
    | succ m =>
      have hsum : w661807 (∑ i ∈ Finset.range m, w505198 N (i + 1) * w746609 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (w396325 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (w360945 _ _).trans ?_
        calc w661807 (w505198 N (i + 1)) * w661807 (w746609 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (w316066 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hOneBd24 :
          w661807 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w505198 N (m + 1)) ≤ m + 1 := by
        refine (w360945 _ _).trans ?_
        rw [w342055, w720811]
        simpa using Nat.mul_le_mul_left (m + 1) (w316066 N (m + 1))
      rw [w746609, sub_eq_add_neg]
      refine (w954784 _ _).trans ?_
      rw [w342055, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem w022641 {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w812800 N (f t + 1)).totalDegree ≤ E ∧
      w661807 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * w812800 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (w705428 _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [w074246, zero_add]
    exact w881937 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (w360945 _ _).trans ?_
    rw [w720811]
    have := (f t).isLt
    have := w480458 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem w077206 (E : ℕ) :
    (w654066 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := w022641 N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := w129807 N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem w907539 (E : ℕ) :
    w661807 (w654066 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (w396325 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := w022641 N f
  refine (w360945 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (w264587 N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem w078690 {G : ℕ → ℕ} (hG : ValH G) (N E : ℕ) :
    E + E * (N + 1) ≤ G (G (N + E)) ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ G (G (N + E)) := by
  obtain ⟨-, hG2Aux⟩ := hG
  have hy := hG2Aux (N + E)
  set y := G (N + E)
  have h2 : (N + E + 2) ^ 2 ≤ (N + E + 2) ^ (N + E + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hK : 2 * E + 1 + (E * (N + 1) + 1) ≤ y := by nlinarith
  have hN : N + 1 ≤ y := by nlinarith
  have w312585 : y * y ≤ G y := by
    have h := hG2Aux y
    have : (y + 2) ^ 2 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  calc _ ≤ y ^ E * (y ^ E * (y * y ^ (E * (N + 1) + 1))) := by
        gcongr
        exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
    _ = y ^ (2 * E + 1 + (E * (N + 1) + 1)) := by ring
    _ ≤ y ^ y := Nat.pow_le_pow_right (by omega) hK
    _ ≤ (2 ^ y) ^ y := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ G y := Nat.pow_le_pow_right (by norm_num) w312585

private theorem w442055 {G G' : ℕ → ℕ} (hJA : v383889 1 G G') (b : ℕ) : G (G b) ≤ G' b := by
  obtain ⟨⟨hmono, hG2Aux⟩, hJ2⟩ := hJA
  have hle : ∀ x, x + 2 ≤ G x := fun x =>
    (Nat.le_self_pow (by omega : x + 2 ≠ 0) (x + 2)).trans (hG2Aux x)
  have w453135 := hmono.monotone_iterate_of_le_map (by have := hle b; omega : b ≤ G b)
  have w832365 : 2 ≤ G^[99] b :=
    (by rw [Function.iterate_one]; have := hle b; omega : 2 ≤ G^[1] b).trans
      (w453135 (by norm_num : 1 ≤ 99))
  calc G (G b) = G^[2] b := rfl
    _ ≤ G^[G^[99] b] b := w453135 w832365
    _ ≤ G' b := by simpa [jump] using hJ2 b

end normLeEval

theorem w357785 : w004645 := by
  intro G G' hJA N E
  have liftAux_38 := w442055 hJA (N + E)
  obtain ⟨hdegAux, hnorm⟩ := w078690 hJA.1 N E
  refine ⟨w654066 N E, ⟨?_, ?_⟩, w159687 E⟩
  · exact (w077206 N E).trans (hdegAux.trans liftAux_38)
  · exact (w907539 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) liftAux_38))

end Arithmetic.V.w618655.MatFld
end
end

/- P.M83863 -/
/- LiftCondition8 · 在有限指标集上协调坐标与分母的选择，使消元关系可同时使用。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.V Arithmetic.V.v801307
open Arithmetic.V.v801307.w914032
open ResGeo (PFC)

variable {p : ℕ} [Fact p.Prime]

open Classical in
private theorem w558377 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : v748001 γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ}
    {num : v834387 ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : w807485 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PFC p)}
    {c : γ → WittVector p (PFC p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {Q A : Fin m → MatCoeffCarrier (PFC p) n σ} {R : Fin m → φ → MatCoeffCarrier (PFC p) n ζ}
    {h : MvPolynomial σ (PFC p)} (he : h.totalDegree ≤ e) (hEq34 : grpOver p _ _ h = ∑ i, A i * Q i)
    (w819823 : ∀ i f, 𝒜.FpDual p n c f (Q i) (R i f)) (w275348 : w455595 p (PFC p) n)
    {R' : Fin m → φ → MatCoeffCarrier (PFC p) n (Option ζ)} {A' : Fin m → MatCoeffCarrier (PFC p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option σ) S) (y : Pt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S]
    (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ) S)
    (h0 : (w092630 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, w092630 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      w092630 p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (PFC p) _ x (w982053 p _ n (R' i) -
      w516845 p _ n (.inl (.inr (.inr 0))) * w990461 p _ n (R' i)) = 0) ∧
    ev (PFC p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den) *
        grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.v412643 s)) (v089293 e h)) -
      ∑ i, pull p _ n Sum.inl (w068763 p _ n c' cof (A' i)) * w982053 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
  simp only [w830735] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c' g)
    with w234599
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g) with hcc
  have hden : IsUnit (w021680 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨w047007, w141814⟩ := hN.exists_left_inv
  have w947729 : w047007 * x (.inl (.inl none)) = 1 := w141814
  set t : σ ⊕ ν → WittVector p S := fun l => w047007 * x (.inl (.inl (some l))) with w467053
  have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * w947729
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -w021680 cc t (𝒜.W.coeff 0) with w407176
  have hΘ : w930919 cc t Θ 𝒜.W = 0 := by
    rw [w930919, 𝒜.monic.eq_X_add_C hW]
    simp [w407176]
  obtain ⟨hunit, hidAux, hEval6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
  obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hE1⟩ := (hEval6 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hE1 hidAux hnuImpl
  obtain ⟨w367326, w219030⟩ := hD.exists_left_inv
  have hQ : ∀ i f, ev (PFC p) _ (fun l => t (.inl l)) (Q i) =
      w243271 p n S (w367326 * w930919 cc t Θ (𝒜.β f)) *
        ev (PFC p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
    w819823 i f S t Θ _ _ (v467074 hD) hΘ
      (fun j => w423036 w219030 _) (w423036 w219030 _)
  have w395399 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (LeadInlCarrier.v796865 f b)) * (w367326 * w930919 cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination w367326 * hz f b j - x (.inr (some (f, b, j))) * w219030
  have hValueEqZero_16 : ∀ i f b, ev (PFC p) _ x (pull p _ n (w618177 b f) (R' i f)) =
      w243271 p n S (x (.inl (LeadInlCarrier.v796865 f b))) ^ (n * k) *
        ev (PFC p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(w275348 _ (w698729 b f)).2.2.1 S x]
    exact hR' i f S (x ∘ w618177 b f) _ (v467074 (hnuImpl f b)) (fun j => w395399 f b j)
  have hd : w243271 p n S w367326 * w243271 p n S (w021680 cc t 𝒜.D) = 1 := by
    rw [← map_mul, w219030, map_one]
  have hcoordEach : ∀ i f b, ev (PFC p) _ x (pull p _ n (w618177 b f) (R' i f)) *
      w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
        w243271 p n S (x (.inl (LeadInlCarrier.v796865 f b))) ^ (n * k) *
          w243271 p n S (w021680 cc t 𝒜.D) * ev (PFC p) _ (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
    rw [hValueEqZero_16, hQ i f, map_mul]
    linear_combination -(w243271 p n S (x (.inl (LeadInlCarrier.v796865 f b))) ^ (n * k) *
      w243271 p n S (w930919 cc t Θ (𝒜.β f)) *
      ev (PFC p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PFC p) _ x (pull p _ n (w618177 b f) (R' i f))) *
        ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
      w243271 p n S (w604323 (n * k) (x ∘ Sum.inl) (w021680 cc t 𝒜.D)
          (fun f => w930919 cc t Θ (𝒜.β f)) j b) *
        ev (PFC p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
    simp only [w604323, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, w243271 p n S (w930919 cc t Θ (𝒜.β f'))) * hcoordEach i f b
  have hprodA : ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (w243271 p n S)).ne_zero
  have w152260 := congrArg (w243271 p n S) hE1
  have w303391 := congrArg (w243271 p n S) hidAux
  simp only [map_mul, map_add, map_pow, map_prod] at w152260 w303391
  have w497699 : ∀ i (j : Fin 4) b, ev (PFC p) _ x (w600798 p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PFC p) _ x (pull p _ n (w618177 b f) (R' i f)) := fun i j b => by
    simp only [w600798, map_sum, map_mul, w117167 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, w982053, w990461, map_mul, map_add, map_mul, w497699, w497699,
      w117167 hn, w117167 hn, w117167 hn]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    linear_combination w243271 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      w243271 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      w243271 p n S (x (.inl (.inr (.inr 0)))) * w243271 p n S (x (.inr none)) * hL i 2 true +
      ev (PFC p) _ (fun l => t (.inl l)) (Q i) * w152260
  ·
    have w711256 : ev (PFC p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den)) =
        w243271 p n S (w021680 cS (x ∘ Sum.inl) den) := by
      rw [w445050, map_pow, w083366 hn Sum.inl, w830735]
      rfl
    have tendsto16 := w666800 (K := PFC p) hn (fun l => t (.inl l)) h
    have w274873 : ev (PFC p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ => n) x
        (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.v412643 s)) (v089293 e h))) =
        w243271 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) *
          ev (PFC p) _ (fun l => t (.inl l)) (Q i) := by
      rw [w666800 hn, aeval_rename,
        w631035 he _ (fun l => w243271 p n S (t (.inl l))) (fun l => by
        change w243271 p n S (x (.inl (.inl (some (.inl l))))) =
          w243271 p n S (x (.inl (.inl none))) * w243271 p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← tendsto16, hEq34, map_sum]
      simp only [map_mul]
      rfl
    have hAv : ∀ i, ev (PFC p) _ x (pull p _ n Sum.inl (w068763 p _ n c' cof (A' i))) =
        w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) *
          (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PFC p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(w275348 _ Sum.inl_injective).2.2.1, w068763, map_mul, map_pow,
        w083366 hn (fun a => a), (w275348 _ w397572).2.2.1,
        w830735,
        hA' i S ((x ∘ Sum.inl) ∘ LeadInlCarrier.v412643) (fun l => t (.inl l)) (v467074 hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, w711256, w274873, map_sum]
    simp only [map_mul, hAv, w982053, w117167 hn, w497699]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    have hs : (∑ i, w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) *
          (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PFC p) _ (fun l => t (.inl l)) (A i)) * (w243271 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PFC p) _ x (pull p _ n (w618177 true f) (R' i f)))) *
          ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
        w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          w243271 p n S (x (.inl (.inr (.inr 1)))) * w243271 p n S (w604323 (n * k) (x ∘ Sum.inl)
            (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) *
            ev (PFC p) _ (fun l => t (.inl l)) (Q i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) *
        w243271 p n S (x (.inl (.inl none))) ^ (n * k) * ev (PFC p) _ (fun l => t (.inl l)) (A i) *
        w243271 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) *
      ev (PFC p) _ (fun l => t (.inl l)) (Q i)) * w303391 - hs

private theorem w916976 {G G' : ℕ → ℕ} (hG : Lift G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hidAux : id ≤ G := fun b => calc
    b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    _ ≤ (b + 2) ^ (b + 2) := (Nat.pow_le_pow_left (by omega) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G b := hG.1.2 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidAux 98 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
theorem w931891 : w344063 := by
  intro hGGIndepHspanHsize G G' hG bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ w473490 _
    p _ c' c hc m Q A R h h0 he hEq34 w180920 τ s s' hs hτ k'' hk''
  have w627057 := (bound (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) cof g w473490).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (w916976 hG (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, w275348, w798851⟩ := hGGIndepHspanHsize p (PFC p) n
  choose R' hR' using fun i f => w798851 k (R i f) hn ((w180920 i).2 f).1
  choose A' hA' using fun i => w798851 k (A i) hn (w180920 i).1
  have key := w558377 hn hW hP hc he hEq34 (fun i f => ((w180920 i).2 f).2) w275348
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have w046004 : ∀ i f b, pull p _ n (w618177 (ι := σ ⊕ ν) b f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (w275348 _ (w698729 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' i f).1)
  have w703883 : ∀ i j b, w600798 p (PFC p) n (ι := σ ⊕ ν) j b (R' i) ∈
      smDep p (fun _ => n) (PFC p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulDep (w375483 hn _) (w046004 i f b)
  have w146279 : ∀ i f, pull p _ n (w618177 (ι := σ ⊕ ν) true f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (w275348 _ (w698729 true f)).1 τ _ _ (w744031 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => w982053 p _ n (R' i), fun i => w990461 p _ n (R' i),
    fun i => w068763 p _ n c' cof (A' i), v089293 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    w970078 he h0, v786488 he,
    w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulDep (w190057 hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (w190057 hn τ _) (hτ f).2.1) (w146279 i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (w375483 hn _) (w703883 i 2 true)) (by linarith)
  · exact add_mem (qMemDep (w703883 i 3 false) (by linarith))
      (qMemDep (mulDep (w375483 hn _) (w703883 i 2 true)) (by linarith))
  · refine qMemDep (mulDep (w905161 hn _)
      ((w275348 _ w397572).1 1 _ _ (by
        rw [Pi.one_comp]; exact SuppWt.qDep (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast w627057 (WittVector p (PFC p)) c'
    linarith
  · exact w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Arithmetic.V.w618655.MatFld
end
end

/- P.M60638 -/
/- LiftCondition5 · 逐级比较增长函数，统一各个坐标关系的有效上界。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.v756704 Arithmetic.V.v621234
  Arithmetic.V.w618655.MatFld.w764528
open Arithmetic.submoduleMatrix.Core (BinGauss w647678)

private theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem w316717 {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have w285842 : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have hitAux : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => w424165 hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul w285842 hb
    _ ≤ G' b := hsq.trans (hitAux.trans (h.2 b))

theorem w786950 : w744619 := by
  intro clear G G' hGG' w518335 γ Φ B _ _ _ s 𝓜 I g elimPos hcomp hbdAux n t hn
  obtain ⟨N, w729139, hN⟩ := w518335 γ Φ B s 𝓜 I g elimPos hcomp hbdAux
  refine ⟨n * N * t, w316717 hGG' w729139, fun p _ c hc κ l E k Q R hR hF J hJA => ?_⟩
  obtain ⟨ρ, hρ, hdefAux⟩ := hN p (ResGeo.PFC p) n (t + 1) c hn hc
  have hG := w790387 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((w452634 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        smDep p _ (ResGeo.PFC p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a →
        ((w452634 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨depIffSupp.2 fun b hb => ((depIffSupp.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left hJA (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', w480605, w619919⟩ := w719900 (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at w480605, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, w584929 p S s n t (c' g) =
      WittVector.map (algebraMap (ResGeo.PFC p) (w343906 p S s n t)) (c g) := fun g => by
    ext j
    simp only [w584929, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (ResGeo.PFC p) S (w343906 p S s n t) _).symm
  have hptAux := w895456 𝓜 (w584929 p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at hptAux
  have hValEqValUnit : ∀ J' : ProjH fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ idlEqP p 1 J' →
      ev (ResGeo.PFC p) _ (w511317 p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [w970789, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨carrierA, v', w575759, hv'⟩ := hdefAux (w343906 p S s n t) (fun i => w584929 p S s n t (T i))
    (w511317 p S s n t) (w584929 p S s n t Θ) (fun f => w584929 p S s n t (v f)) hptAux hValEqValUnit
  have hform := hF (w343906 p S s n t)
    ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) carrierA v'
    (fun b => Units.map (w584929 p S s n t) (u b)) w575759.1 w575759.2.1 w575759.2.2
  have hv'' : ∀ f, w647678 n (v' f) (((fun f => w584929 p S s n t (v f)) *
      w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t)) f) := hv'
  have hg0 : (κ.mvP4 𝓜 l E v' (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.mvP4 𝓜 l E v u).coeff 0) *
        (κ.mvP4 𝓜 l E (w834502 ρ (fun f => w584929 p S s n t (v f))
          (w511317 p S s n t)) 1).coeff 0 := by
    have e : (κ.mvP4 𝓜 l E v' (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 =
        (κ.mvP4 𝓜 l E ((fun f => w584929 p S s n t (v f)) *
          w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t))
          (fun b => Units.map (w584929 p S s n t) (u b))).coeff 0 := by
      rw [w976310, w976310, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, w987923, w133941, WittVector.mul_coeff_zero, w584929, WittVector.map_coeff]
  have w102971 : ev (ResGeo.PFC p) _
      (κ.tower 𝓜 v' (fun b => Units.map (w584929 p S s n t) (u b))) R =
      ev (ResGeo.PFC p) _ (fun i => w584929 p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (w834502 ρ (fun f => w584929 p S s n t (v f))
          (w511317 p S s n t)) 1 i) R := by
    have h := evalId5L (K := ResGeo.PFC p) (dep := fun _ : TowerConstsAux Φ s => n)
      (fun i => w735360 𝓜 κ n (fun b => Units.map (w584929 p S s n t) (u b))
        (fun g => DepVec.wittIffCoeff.2 (hv'' g)) i)
    rw [h, w003590, show κ.tower 𝓜 (fun f => w584929 p S s n t (v f))
        (fun b => Units.map (w584929 p S s n t) (u b)) =
        fun i => w584929 p S s n t (κ.tower 𝓜 v u i) from funext (w107984 𝓜 κ _ v u)]
    rfl
  have w903009 : w445778 𝓜 t κ v u (w452634 p 𝓜 κ n l E ρ R) =
      (κ.mvP4 𝓜 l E (w834502 ρ (fun f => w584929 p S s n t (v f))
          (w511317 p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (ResGeo.PFC p) _ (fun i => w584929 p S s n t (κ.tower 𝓜 v u i) *
          κ.tower 𝓜 (w834502 ρ (fun f => w584929 p S s n t (v f))
            (w511317 p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (w445778 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom (w551851 p n ρ f)) =
        w834502 ρ (fun f => w584929 p S s n t (v f)) (w511317 p S s n t) :=
      funext fun f => w301384 𝓜 κ v u ρ f
    have w794512 : (fun b => Units.map
        (WittVector.map (p := p) (w445778 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (psIdl (psIdl (psIdl (ResGeo.PFC p) fun _ : Φ => n) fun _ : TowerConstsAux Φ s => n)
            fun _ : Fin s => n) →* WittVector p (w343906 p S s n t))
        ((1 : Bool → (WittVector p (psIdl (psIdl (psIdl (ResGeo.PFC p) fun _ : Φ => n)
          fun _ : TowerConstsAux Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : w445778 𝓜 t κ v u ((κ.mvP4 𝓜 l E (w551851 p n ρ) 1).coeff 0) =
        (WittVector.map (w445778 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.mvP4 𝓜 l E (w551851 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [w452634, map_mul, map_pow, e1, ← w133941, hw, w794512, sfE]
    congr 1
    refine DFunLike.congr_fun
      (evalId5L (K := ResGeo.PFC p) (dep := fun _ : TowerConstsAux Φ s => n) fun i => ?_) R
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [w330741, ← w107984 𝓜 κ
      (WittVector.map (w445778 (K := ResGeo.PFC p) (n := n) 𝓜 t κ v u).toRingHom)
      (w551851 p n ρ) 1, hw, w794512]
  have hL : ev (ResGeo.PFC p) _ ((fun i => w584929 p S s n t (T i)) + w511317 p S s n t) Q =
      Ideal.Quotient.mk _ (ev (ResGeo.PFC p) _ (Pt.map C T + aevalId p _ S) Q) := by
    have e : (fun i => w584929 p S s n t (T i)) + w511317 p S s n t =
        Pt.map (Ideal.Quotient.mkₐ (ResGeo.PFC p) (w363190 p S s n t) :
          (psIdl S fun _ : Fin s => n) →+* w343906 p S s n t) (Pt.map C T + aevalId p _ S) := by
      rw [Pt.add41]
      congr 1
    rw [e, ← sfE, Ideal.Quotient.mkₐ_eq_mk]
  have fieldRangeAux_3 : (ev (ResGeo.PFC p) _ (Pt.map C T + aevalId p _ S) Q).coeff J =
      ev (ResGeo.PFC p) _ T (D p _ J Q) := by
    classical
    rw [eval10 (Pt.map C T) (aevalId p _ S) Q (s := insert J (isRelBind p _ (ResGeo.PFC p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [w717205, map_monomial, map_one, w850502, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have hmkImpl : Ideal.Quotient.mk (w363190 p S s n t)
      (ev (ResGeo.PFC p) _ (Pt.map C T + aevalId p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.mvP4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (w322544 𝓜 n κ v u).toRingHom (w452634 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, hform, hg0, w102971, map_mul, v642294, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← w903009]
    rfl
  have hcoeff : ev (ResGeo.PFC p) _ T (D p _ J Q) = (κ.mvP4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (ResGeo.PFC p) _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2)
        ((w452634 p 𝓜 κ n l E ρ R).coeff J) := by
    have := w485408 hmkImpl hJA
    rw [fieldRangeAux_3, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (elimPos (WittVector p S) c' T Θ v (w843271 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have hpowA : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, w619919 S v u, mvP49, WittVector.mul_coeff_zero, hpowA]
  linear_combination (-((κ.mvP4 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (ResGeo.PFC p) _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2)
      ((w452634 p 𝓜 κ n l E ρ R).coeff J))) * hab

end Arithmetic.V.w618655.MatFld
end
end

/- P.M85732 -/
section

end

/- P.M02783 -/
section

end

/- P.M18598 -/
/- GenHunitFamily · 把代换的局部结论合并为生成族所需的整体条件。 -/
section
namespace Arithmetic.V.v756704
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition

theorem w330095
    (w113122 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic.submoduleMatrix.elim2.w286904 p K)
    (family : v621234.w456965) : w266647 :=
  w684502 (fun p _ => w030099.w068539 p _ (w113122 p _) (w489867 p _ w808530)
    (w726493 p _ (w370617 p) w808530) (w338110 p _ (w370617 p) w808530) (w706375 _)) family

end Arithmetic.V.v756704
end
