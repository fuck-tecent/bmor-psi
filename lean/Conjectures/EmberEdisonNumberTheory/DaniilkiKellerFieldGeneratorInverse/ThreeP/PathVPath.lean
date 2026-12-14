import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.PathVal
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Meet
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Comp
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/PathVPath.lean
-/

open Polynomial

namespace RationalFibre.ThreeP
open RationalFibre.Path

variable {k : Type*} [Field k]


 

lemma Bdd.mono' {f : PathRing k} {a b : ℚ} (hf : Bdd f a) (hab : a ≤ b) : Bdd f b :=
  fun e he => hf e (lt_of_le_of_lt hab he)

lemma coeff_add' (f g : PathRing k) (e : ℚ) : (f + g).coeff e = f.coeff e + g.coeff e := by
  rw [AddMonoidAlgebra.coeff_add]
  rfl

lemma Bdd.add {f g : PathRing k} {a : ℚ} (hf : Bdd f a) (hg : Bdd g a) : Bdd (f + g) a := by
  intro e he
  rw [coeff_add', hf e he, hg e he, add_zero]

lemma degX_le_of_bdd {f : PathRing k} {a : ℚ} (hf : Bdd f a) (h0 : f ≠ 0) : degX f ≤ a :=
  hf.le_of_mem (degX_mem_support h0)

lemma coeff_mul_top' {f g : PathRing k} {a b e : ℚ} (hf : Bdd f a) (hg : Bdd g b) (he : a + b = e) :
    (f * g).coeff e = f.coeff a * g.coeff b := by
  rw [← he]
  exact coeff_mul_top hf hg

lemma bdd_pow {f : PathRing k} {a : ℚ} (hf : Bdd f a) (n : ℕ) :
    Bdd (f ^ n) (n * a) ∧ (f ^ n).coeff (n * a) = (f.coeff a) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [AddMonoidAlgebra.one_def]
    exact ⟨bdd_single_zero _, by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]⟩
  | succ n ih =>
    have e : (n : ℚ) * a + a = ((n + 1 : ℕ) : ℚ) * a := by push_cast; ring
    rw [pow_succ, pow_succ, ← e]
    exact ⟨bdd_mul ih.1 hf, by rw [coeff_mul_top ih.1 hf, ih.2]⟩

lemma algebraMap_pathRing (a : k) :
    algebraMap k (PathRing k) a = AddMonoidAlgebra.single (0 : ℚ) (Polynomial.C a) := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Polynomial.algebraMap_eq]


 
lemma hom_top (A : k[X]) (n : ℕ) {f g : PathRing k} {q : ℚ} (hf : Bdd f q) (hg : Bdd g q) :
    Bdd (hom A n f g) (n * q) ∧ (hom A n f g).coeff (n * q) = hom A n (f.coeff q) (g.coeff q) := by
  have hterm : ∀ i ∈ Finset.range (n + 1),
      Bdd (algebraMap k (PathRing k) (A.coeff i) * f ^ i * g ^ (n - i)) (n * q) ∧
        (algebraMap k (PathRing k) (A.coeff i) * f ^ i * g ^ (n - i)).coeff (n * q) =
          algebraMap k k[X] (A.coeff i) * (f.coeff q) ^ i * (g.coeff q) ^ (n - i) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h0 : Bdd (algebraMap k (PathRing k) (A.coeff i)) 0 := by
      rw [algebraMap_pathRing]
      exact bdd_single_zero _
    have h0c : (algebraMap k (PathRing k) (A.coeff i)).coeff 0 = algebraMap k k[X] (A.coeff i) := by
      rw [algebraMap_pathRing, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Polynomial.algebraMap_eq]
    obtain ⟨b1, c1⟩ := bdd_pow hf i
    obtain ⟨b2, c2⟩ := bdd_pow hg (n - i)
    have e1 : (0 : ℚ) + i * q + ((n - i : ℕ) : ℚ) * q = n * q := by
      rw [Nat.cast_sub hi']
      ring
    refine ⟨?_, ?_⟩
    · rw [← e1]
      exact bdd_mul (bdd_mul h0 b1) b2
    · rw [← e1, coeff_mul_top (bdd_mul h0 b1) b2, coeff_mul_top h0 b1, h0c, c1, c2]
  refine ⟨?_, ?_⟩
  · intro e he
    rw [hom, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi => (hterm i hi).1 e he
  · rw [hom, hom, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i hi => (hterm i hi).2

lemma evPath_C' (ψ : PathRing k) (a : k) :
    evPath ψ (MvPolynomial.C a) = AddMonoidAlgebra.single (0 : ℚ) (Polynomial.C a) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, algebraMap_pathRing]

 
lemma evPath_comb (ψ : PathRing k) (r0 r1 : k) (P Q : Poly2 k) {q : ℚ}
    (hP : Bdd (evPath ψ P) q) (hQ : Bdd (evPath ψ Q) q) :
    Bdd (evPath ψ (MvPolynomial.C r1 * P - MvPolynomial.C r0 * Q)) q ∧
      (evPath ψ (MvPolynomial.C r1 * P - MvPolynomial.C r0 * Q)).coeff q =
        Polynomial.C r1 * (evPath ψ P).coeff q - Polynomial.C r0 * (evPath ψ Q).coeff q := by
  rw [map_sub, map_mul, map_mul, evPath_C', evPath_C']
  have e : (0 : ℚ) + q = q := zero_add q
  refine ⟨?_, ?_⟩
  · have h := (bdd_mul (bdd_single_zero (Polynomial.C r1)) hP).sub
      (bdd_mul (bdd_single_zero (Polynomial.C r0)) hQ)
    rwa [e] at h
  · rw [Path.coeff_sub, coeff_mul_top' (bdd_single_zero _) hP e, coeff_mul_top' (bdd_single_zero _) hQ e]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

 

lemma ff_inj : Function.Injective ((algebraMap (Poly2 k) (FunField k))) := IsFractionRing.injective (Poly2 k) (FunField k)

lemma iota_ne_zero {P : Poly2 k} (hP : P ≠ 0) : (algebraMap (Poly2 k) (FunField k)) P ≠ 0 := (map_ne_zero_iff _ ff_inj).mpr hP

lemma ff_gen : ∀ z : FunField k, ∃ P Q : Poly2 k, Q ≠ 0 ∧ z * (algebraMap (Poly2 k) (FunField k)) Q = (algebraMap (Poly2 k) (FunField k)) P := by
  intro z
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := Poly2 k) z
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  exact ⟨P, Q, hQ0, div_mul_cancel₀ _ (iota_ne_zero hQ0)⟩

lemma num_ne_zero {z : FunField k} (hz : z ≠ 0) {P Q : Poly2 k} (hQ : Q ≠ 0) (h : z * (algebraMap (Poly2 k) (FunField k)) Q = (algebraMap (Poly2 k) (FunField k)) P) :
    P ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact mul_ne_zero hz (iota_ne_zero hQ) h

lemma QVal.ext' {R : Type*} [CommRing R] {V W : QVal R} (h : V.g = W.g) : V = W := by
  cases V
  cases W
  cases h
  rfl

lemma ordPath_one (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) : ordPath m c K α 1 = 0 := by
  have := ordPath_C m c K α (one_ne_zero (α := k))
  rwa [MvPolynomial.C_1] at this

 

section Chart

variable {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ)
  (hnz0 : ∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi m c K) P ≠ 0)
include hm hnz0

lemma evPath_ne_zero_all {P : Poly2 k} (hP : P ≠ 0) (α : ℚ) :
    evPath (pathPsi m c K α) P ≠ 0 :=
  evPath_pathPsi_ne_zero (α₀ := (K : ℚ) / m) (by rw [pathPsi_end hm]; exact hnz0 P hP) α

 
noncomputable def pathQVal (α : ℚ) : QVal (Poly2 k) where
  g P := -ordPath m c K α P
  mul P Q hP hQ := by
    show -ordPath m c K α (P * Q) = -ordPath m c K α P + -ordPath m c K α Q
    rw [ordPath, ordPath, ordPath, map_mul,
      (degX_mul (evPath_ne_zero_all hm c K hnz0 hP α) (evPath_ne_zero_all hm c K hnz0 hQ α)).2.1]
    ring
  add P Q hP hQ hPQ := by
    show min (-ordPath m c K α P) (-ordPath m c K α Q) ≤ -ordPath m c K α (P + Q)
    have h0 := evPath_ne_zero_all hm c K hnz0 hPQ α
    rw [map_add] at h0
    have hb : Bdd (evPath (pathPsi m c K α) P + evPath (pathPsi m c K α) Q)
        (max (ordPath m c K α P) (ordPath m c K α Q)) :=
      Bdd.add (Bdd.mono' (bdd_degX _) (le_max_left _ _)) (Bdd.mono' (bdd_degX _) (le_max_right _ _))
    have h1 := degX_le_of_bdd hb h0
    have e : ordPath m c K α (P + Q) =
        degX (evPath (pathPsi m c K α) P + evPath (pathPsi m c K α) Q) := by
      rw [ordPath, map_add]
    rw [e]
    rcases le_total (ordPath m c K α P) (ordPath m c K α Q) with h | h
    · rw [max_eq_right h] at h1
      exact min_le_of_right_le (by linarith)
    · rw [max_eq_left h] at h1
      exact min_le_of_left_le (by linarith)
  one := by
    show -ordPath m c K α 1 = 0
    rw [ordPath_one, neg_zero]

 
noncomputable def pathV (α : ℚ) : AddValuation (FunField k) (WithTop ℚ) :=
  extVal (V := pathQVal hm c K hnz0 α) ff_inj ff_gen

 
noncomputable def pathVal (α : ℚ) (z : FunField k) : ℚ := qfun (algebraMap (Poly2 k) (FunField k)) (pathQVal hm c K hnz0 α) z

lemma pathV_eq (α : ℚ) {z : FunField k} (hz : z ≠ 0) :
    pathV hm c K hnz0 α z = ((pathVal hm c K hnz0 α z : ℚ) : WithTop ℚ) :=
  extVal_apply ff_inj ff_gen z hz

lemma pathVal_frac (α : ℚ) {z : FunField k} (hz : z ≠ 0) {P Q : Poly2 k} (hQ : Q ≠ 0)
    (h : z * (algebraMap (Poly2 k) (FunField k)) Q = (algebraMap (Poly2 k) (FunField k)) P) : pathVal hm c K hnz0 α z = -ordPath m c K α P + ordPath m c K α Q := by
  rw [pathVal, qfun_eq ff_inj hz hQ h]
  show -ordPath m c K α P - -ordPath m c K α Q = _
  ring

lemma pathVal_poly (α : ℚ) {R : Poly2 k} (hR : R ≠ 0) :
    pathVal hm c K hnz0 α ((algebraMap (Poly2 k) (FunField k)) R) = -ordPath m c K α R := by
  rw [pathVal_frac hm c K hnz0 α (iota_ne_zero hR) (P := R) (Q := 1) one_ne_zero
    (by rw [map_one, mul_one]),
    ordPath_one]
  ring

lemma pathVal_mul (α : ℚ) {y z : FunField k} (hy : y ≠ 0) (hz : z ≠ 0) :
    pathVal hm c K hnz0 α (y * z) = pathVal hm c K hnz0 α y + pathVal hm c K hnz0 α z := by
  have h := (pathV hm c K hnz0 α).map_mul y z
  rw [pathV_eq hm c K hnz0 α (mul_ne_zero hy hz), pathV_eq hm c K hnz0 α hy,
    pathV_eq hm c K hnz0 α hz, ← WithTop.coe_add, WithTop.coe_eq_coe] at h
  exact h

lemma pathVal_const (α : ℚ) {a : k} (ha : a ≠ 0) :
    pathVal hm c K hnz0 α (algebraMap k (FunField k) a) = 0 := by
  have hC : MvPolynomial.C a ≠ (0 : Poly2 k) := by rwa [Ne, MvPolynomial.C_eq_zero]
  rw [IsScalarTower.algebraMap_apply k (Poly2 k) (FunField k), MvPolynomial.algebraMap_eq,
    pathVal_poly hm c K hnz0 α hC, ordPath_C m c K α ha, neg_zero]

 
noncomputable def chartVPath (F : Poly2 k) (hF : F ≠ 0)
    (hup : ∀ α : ℚ, 0 ≤ α → α < (K : ℚ) / m → 0 < ordPath m c K α F) : VPath k ((algebraMap (Poly2 k) (FunField k)) F) where
  αE := (K : ℚ) / m
  val := pathVal hm c K hnz0
  v := pathV hm c K hnz0
  v_eq α z hz := pathV_eq hm c K hnz0 α hz
  triv α a ha := by
    rw [pathV_eq hm c K hnz0 α ((RationalFibre.hom_apply_ne_zero _).2 ha), pathVal_const hm c K hnz0 α ha]
    rfl
  upos α h0 h1 := by
    rw [pathVal_poly hm c K hnz0 α hF]
    linarith [hup α h0 h1]
  rightAff z hz α h0 h1 := by
    obtain ⟨P, Q, hQ, hPQ⟩ := ff_gen z
    have hP := num_ne_zero hz hQ hPQ
    obtain ⟨ε₁, hε₁, h₁⟩ := ordPath_right hm c K P (evPath_ne_zero_all hm c K hnz0 hP) h0 h1
    obtain ⟨ε₂, hε₂, h₂⟩ := ordPath_right hm c K Q (evPath_ne_zero_all hm c K hnz0 hQ) h0 h1
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      (rootMultiplicity (pcoef m c α) (lcPath m c K α P) : ℚ) -
        rootMultiplicity (pcoef m c α) (lcPath m c K α Q), fun δ hδ0 hδ1 => ?_⟩
    rw [pathVal_frac hm c K hnz0 _ hz hQ hPQ, pathVal_frac hm c K hnz0 _ hz hQ hPQ,
      h₁ δ hδ0 (hδ1.trans (min_le_left _ _)), h₂ δ hδ0 (hδ1.trans (min_le_right _ _))]
    ring
  grid z hz := by
    obtain ⟨P, Q, hQ, hPQ⟩ := ff_gen z
    have hP := num_ne_zero hz hQ hPQ
    obtain ⟨N, hN, hdP, hdQ, -⟩ := exists_grid_through hm c K P Q (le_refl (0 : ℚ)) (by positivity)
    have hmN : (0 : ℚ) < (m : ℚ) * N := by positivity
    refine ⟨(m : ℚ) * N, K * N, hmN, grid_end hm hN K, ?_⟩
    have gP := ordPath_gridAffine hm c K P hN hdP (evPath_ne_zero_all hm c K hnz0 hP)
    have gQ := ordPath_gridAffine hm c K Q hN hdQ (evPath_ne_zero_all hm c K hnz0 hQ)
    refine (gQ.sub gP).congr hmN fun α _ _ => ?_
    show ordPath m c K α Q - ordPath m c K α P = pathVal hm c K hnz0 α z
    rw [pathVal_frac hm c K hnz0 α hz hQ hPQ]
    ring

lemma chartVPath_v (F : Poly2 k) (hF : F ≠ 0) (hup) :
    (chartVPath hm c K hnz0 F hF hup).v = pathV hm c K hnz0 := rfl

lemma chartVPath_val (F : Poly2 k) (hF : F ≠ 0) (hup) :
    (chartVPath hm c K hnz0 F hF hup).val = pathVal hm c K hnz0 := rfl

lemma chartVPath_αE (F : Poly2 k) (hF : F ≠ 0) (hup) :
    (chartVPath hm c K hnz0 F hF hup).αE = (K : ℚ) / m := rfl

 
lemma pathV_zero_eq {m' : ℕ} (hm' : 0 < m') (c' : ℕ → k) (K' : ℕ)
    (hnz0' : ∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi m' c' K') P ≠ 0) :
    pathV hm c K hnz0 0 = pathV hm' c' K' hnz0' 0 := by
  have h : pathQVal hm c K hnz0 0 = pathQVal hm' c' K' hnz0' 0 :=
    QVal.ext' (funext fun P => by
      show -ordPath m c K 0 P = -ordPath m' c' K' 0 P
      rw [ordPath_zero, ordPath_zero])
  unfold pathV
  rw [h]

end Chart

end RationalFibre.ThreeP
