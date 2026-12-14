import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Chart.CorC
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.L3
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/PR/Residue.lean
-/

open Polynomial

namespace RationalFibre.PR

open RationalFibre.Path (PathRing evPath chartPsi pathPsi degX lcX Bdd)
open RationalFibre.Chart

universe u

 

section Cong

variable {L : Type*} [Field L] (W : ValuationSubring L)

lemma cong_trans {a b c : L} (h1 : W.valuation (a - b) < 1) (h2 : W.valuation (b - c) < 1) :
    W.valuation (a - c) < 1 := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]
  exact W.valuation.map_add_lt h1 h2

lemma cong_symm {a b : L} (h : W.valuation (a - b) < 1) : W.valuation (b - a) < 1 := by
  rw [← neg_sub a b, Valuation.map_neg]
  exact h

lemma val_eq_one_of_cong {a b : L} (h : W.valuation (a - b) < 1) (hb : W.valuation b = 1) :
    W.valuation a = 1 := by
  have := Valuation.map_eq_of_sub_lt W.valuation (x := b) (y := a) (by rw [hb]; exact h)
  rw [this, hb]

lemma ne_zero_of_val_eq_one {a : L} (h : W.valuation a = 1) : a ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact zero_ne_one h

 
lemma cong_div {A B r s : L} (hA : W.valuation (A - r) < 1) (hB : W.valuation (B - s) < 1)
    (hr : W.valuation r ≤ 1) (hs : W.valuation s = 1) :
    W.valuation (A / B - r / s) < 1 := by
  have hB1 : W.valuation B = 1 := val_eq_one_of_cong W hB hs
  have hB0 : B ≠ 0 := ne_zero_of_val_eq_one W hB1
  have hs0 : s ≠ 0 := ne_zero_of_val_eq_one W hs
  have e : A / B - r / s = ((A - r) * s - r * (B - s)) / (B * s) := by
    rw [div_sub_div _ _ hB0 hs0]
    congr 1
    ring
  rw [e, map_div₀, map_mul, hB1, hs, mul_one, div_one]
  refine lt_of_le_of_lt (W.valuation.map_sub _ _) (max_lt ?_ ?_)
  · rw [map_mul, hs, mul_one]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) hB

variable {K : Type*} [Field K] [Algebra K L]

lemma aeval_mem' (hk : ∀ c : K, algebraMap K L c ∈ W) {η : L} (hη : η ∈ W) (θ : K[X]) :
    aeval η θ ∈ W := by
  induction θ using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact mul_mem ih hη

 
lemma cong_aeval (hk : ∀ c : K, algebraMap K L c ∈ W) {ξ η : L} (hξ : ξ ∈ W) (hη : η ∈ W)
    (h : W.valuation (ξ - η) < 1) (θ : K[X]) :
    W.valuation (aeval ξ θ - aeval η θ) < 1 := by
  induction θ using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, sub_self, map_zero]; exact zero_lt_one
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact W.valuation.map_add_lt hp hq
  | monomial n a ih =>
    have e : ∀ z : L, aeval z (C a * X ^ (n + 1)) = aeval z (C a * X ^ n) * z := by
      intro z
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e, e]
    have e2 : aeval ξ (C a * X ^ n) * ξ - aeval η (C a * X ^ n) * η =
        (aeval ξ (C a * X ^ n) - aeval η (C a * X ^ n)) * ξ + aeval η (C a * X ^ n) * (ξ - η) := by
      ring
    rw [e2]
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hξ)) ih
    · rw [map_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (aeval_mem' W hk hη _))) h

end Cong

variable {k : Type u} [Field k]


 
lemma val_lt_one_of_map {V : ValuationSubring (FunField k)} (D : ChartData V) {b : FunField k}
    (h : D.V'.valuation (algebraMap (FunField k) D.L' b) < 1) : V.valuation b < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h ⊢
  rcases h with h | h
  · left
    exact (map_eq_zero_iff _ (algebraMap (FunField k) D.L').injective).1 h
  · right
    rwa [← map_inv₀, D.liesOver] at h

 



 
theorem pr_top [CharZero k] {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (hJ : jac P Q = MvPolynomial.C j₀) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hQ : 0 < degX (evPath (chartPsi m c K) Q))
    (hp : ∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a) :
    ∃ a b : k, a ≠ 0 ∧ (evPath (chartPsi m c K) P).coeff 0 = C a * X + C b := by
  set ψ := chartPsi m c K with hψdef
  set p := (evPath ψ P).coeff 0 with hpdef
  set g := degX (evPath ψ Q) with hgdef
  have hQ0 : evPath ψ Q ≠ 0 := by
    intro h
    rw [hgdef, h] at hQ
    simp [degX] at hQ
  have hlc : (evPath ψ Q).coeff g ≠ 0 := Path.lcX_ne_zero hQ0
  have hBP : Bdd (evPath ψ P) 0 := hP
  have hBQ : Bdd (evPath ψ Q) g := Path.bdd_degX _
  have hdψ : Path.dZ ψ = Path.xpow (1 - (K : ℚ) / m) := by
    rw [hψdef, ← Path.pathPsi_end hm c K, Path.dZ_pathPsi]
  have hid := Path.path_identity ψ P Q
  rw [hJ, Path.rhs_eq ψ hdψ j₀] at hid
  have hc : (Path.euler (evPath ψ P) * Path.dZ (evPath ψ Q) -
      Path.dZ (evPath ψ P) * Path.euler (evPath ψ Q)).coeff g =
      (AddMonoidAlgebra.single (2 - (K : ℚ) / m) (Polynomial.C j₀) : PathRing k).coeff g :=
    congrArg (fun f : PathRing k => f.coeff g) hid
  have h1 := Path.coeff_mul_top hBP.euler hBQ.dZ
  have h2 := Path.coeff_mul_top hBP.dZ hBQ.euler
  rw [zero_add] at h1 h2
  rw [Path.coeff_sub, h1, h2, Path.coeff_euler, Path.coeff_euler, Path.coeff_dZ,
    Path.coeff_dZ] at hc
  rw [Rat.cast_zero, C_0, zero_mul, zero_mul, zero_sub] at hc
  have hdp : derivative p ≠ 0 := by
    intro h
    exact hp (p.coeff 0) (eq_C_of_derivative_eq_zero h)
  have hgk : ((g : ℚ) : k) ≠ 0 := Rat.cast_ne_zero.mpr hQ.ne'
  have hL : -(derivative p * (C ((g : ℚ) : k) * (evPath ψ Q).coeff g)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hdp (mul_ne_zero (C_ne_zero.mpr hgk) hlc))
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
  split_ifs at hc with hcase
  · have hu : IsUnit (derivative p) := by
      have hj : IsUnit (C j₀ : k[X]) := isUnit_C.mpr (Ne.isUnit hj₀)
      rw [← hc, neg_mul_eq_mul_neg] at hj
      exact isUnit_of_mul_isUnit_left hj
    obtain ⟨a, ha, hda⟩ := Polynomial.isUnit_iff.mp hu
    have hq : derivative (p - C a * X) = 0 := by
      rw [derivative_sub, derivative_C_mul_X, hda, sub_self]
    refine ⟨a, (p - C a * X).coeff 0, ha.ne_zero, ?_⟩
    have h3 := eq_C_of_derivative_eq_zero hq
    rw [← h3]
    ring
  · exact absurd hc hL

 


 
theorem lemmaPR_norm [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    (V : ValuationSubring (FunField k)) (hV : ∀ w ∈ baseField F, w ∈ V) (hG : (algebraMap (Poly2 k) (FunField k)) G ∉ V)
    (hx : xF k ∉ V) (hyx : yF k / xF k ∈ V) :
    ∀ f ∈ V, ∃ φ ∈ baseField F, V.valuation (f - φ) < 1 := by
  obtain ⟨j₀, hj₀, hJ⟩ := (isKeller_iff F G).1 hK
  have hFc : ∀ a : k, F ≠ MvPolynomial.C a := by
    intro a h
    apply jac_ne_zero_of_isKeller hK
    rw [h, jac_C_left]
  obtain ⟨D⟩ := lemmaC_of_baseField V hFc hV hx hyx
  set ψ := chartPsi D.m D.c D.K with hψ
  have hFin : (algebraMap (Poly2 k) (FunField k)) F ∈ baseField F := IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hFmem : (algebraMap (Poly2 k) (FunField k)) F ∈ V := hV _ hFin
  have hP := (D.corC_mem F).1 hFmem
  have hQ : 0 < degX (evPath ψ G) := by
    have h := mt (D.corC_mem G).2 hG
    push Not at h
    obtain ⟨e, he, hne⟩ := h
    exact lt_of_lt_of_le he (Path.le_degX (Finsupp.mem_support_iff.mpr hne))
  have hp : ∀ a : k, (evPath ψ F).coeff 0 ≠ Polynomial.C a := by
    intro a ha
    have h := D.corC_residue_zero F hFmem
    rw [← hψ, ha, aeval_C, IsScalarTower.algebraMap_apply k (FunField k) D.L', ← map_sub] at h
    have h2 := val_lt_one_of_map D h
    have hz := hz_of_baseField V hFc hV (X - C a) (X_sub_C_ne_zero a)
    rw [map_sub, aeval_X, aeval_C] at hz
    rw [hz] at h2
    exact lt_irrefl _ h2
  obtain ⟨a, b, ha, hpab⟩ := pr_top hj₀ hJ D.one_le_m D.K D.c hP hQ hp
  
  set w : FunField k := ((algebraMap (Poly2 k) (FunField k)) F - algebraMap k (FunField k) b) / algebraMap k (FunField k) a with hw
  have hwK : w ∈ baseField F :=
    div_mem (sub_mem hFin ((baseField F).algebraMap_mem b)) ((baseField F).algebraMap_mem a)
  have hwV : w ∈ V := hV w hwK
  set η := algebraMap (FunField k) D.L' w with hη
  have hηV' : η ∈ D.V' := (D.liesOver w).2 hwV
  have ha' : algebraMap k D.L' a ≠ 0 := (RationalFibre.hom_apply_ne_zero _).2 ha
  have hξη : D.V'.valuation (D.ξ - η) < 1 := by
    have h := D.corC_residue_zero F hFmem
    rw [← hψ, hpab, map_add, map_mul, aeval_C, aeval_X, aeval_C] at h
    have e : D.ξ - η = -(algebraMap (FunField k) D.L' ((algebraMap (Poly2 k) (FunField k)) F) -
        (algebraMap k D.L' a * D.ξ + algebraMap k D.L' b)) / algebraMap k D.L' a := by
      rw [hη, hw, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply k (FunField k) D.L',
        ← IsScalarTower.algebraMap_apply k (FunField k) D.L']
      field_simp
      ring
    rw [e, map_div₀, Valuation.map_neg, D.const_val a ha, div_one]
    exact h
  have aeval_memK : ∀ θ : k[X], aeval w θ ∈ baseField F := by
    intro θ
    induction θ using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact (baseField F).algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact mul_mem ih hwK
  intro f hf
  obtain ⟨P, Q, hQnz, rfl⟩ := IsFractionRing.div_surjective (A := Poly2 k) f
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQnz
  have hιQ : (algebraMap (Poly2 k) (FunField k)) Q ≠ 0 := fun h =>
    hQ0 ((IsFractionRing.injective (Poly2 k) (FunField k)) (h.trans (map_zero _).symm))
  obtain ⟨hΦQ, hordQ⟩ := D.corC_ord Q hQ0
  have hm : (0 : ℚ) < D.m := by exact_mod_cast D.one_le_m
  set e : ℤ := -D.unifV.ord ((algebraMap (Poly2 k) (FunField k)) Q) with he
  have hem : (e : ℚ) / D.m = degX (evPath ψ Q) := by
    rw [he, Int.cast_neg, hordQ]
    field_simp
    rfl
  have hbQ : Bdd (evPath ψ Q) ((e : ℚ) / D.m) := by rw [hem]; exact Path.bdd_degX _
  have hbP : Bdd (evPath ψ P) ((e : ℚ) / D.m) := by
    by_cases hP0 : P = 0
    · subst hP0
      intro e' _
      rw [map_zero]
      rfl
    · obtain ⟨-, hordP⟩ := D.corC_ord P hP0
      have hιP : (algebraMap (Poly2 k) (FunField k)) P ≠ 0 := fun h =>
        hP0 ((IsFractionRing.injective (Poly2 k) (FunField k)) (h.trans (map_zero _).symm))
      have hfV := (D.unifV.mem_iff (div_ne_zero hιP hιQ)).1 hf
      rw [div_eq_mul_inv, D.unifV.ord_mul hιP (inv_ne_zero hιQ), D.unifV.ord_inv hιQ] at hfV
      have h1 : (D.unifV.ord ((algebraMap (Poly2 k) (FunField k)) Q) : ℚ) ≤ D.unifV.ord ((algebraMap (Poly2 k) (FunField k)) P) := by exact_mod_cast (by omega)
      rw [hordP, hordQ] at h1
      have h2 : degX (evPath ψ P) ≤ (e : ℚ) / D.m := by
        rw [hem]
        nlinarith
      intro e' he'
      exact Path.bdd_degX _ e' (lt_of_le_of_lt h2 he')
  set θP := (evPath ψ P).coeff ((e : ℚ) / D.m) with hθP
  set θQ := (evPath ψ Q).coeff ((e : ℚ) / D.m) with hθQ
  have hθQ0 : θQ ≠ 0 := by
    rw [hθQ, hem]
    exact Path.lcX_ne_zero hΦQ
  have hrP := D.corC_residue P e hbP
  have hrQ := D.corC_residue Q e hbQ
  rw [← hψ, ← hθP] at hrP
  rw [← hψ, ← hθQ] at hrQ
  have hk' : ∀ c : k, algebraMap k D.L' c ∈ D.V' := fun c => D.const_mem c
  have hξ1 : D.V'.valuation (aeval D.ξ θQ) = 1 := D.xi_transc θQ hθQ0
  have h1 := cong_div D.V' hrP hrQ ((D.V'.valuation_le_one_iff _).2 (D.aeval_xi_mem θP)) hξ1
  have c1 := cong_aeval D.V' hk' D.xi_mem hηV' hξη θP
  have c2 := cong_aeval D.V' hk' D.xi_mem hηV' hξη θQ
  have hη1 : D.V'.valuation (aeval η θQ) = 1 := val_eq_one_of_cong D.V' (cong_symm D.V' c2) hξ1
  have h2 := cong_div D.V' c1 c2 ((D.V'.valuation_le_one_iff _).2 (aeval_mem' D.V' hk' hηV' θP)) hη1
  refine ⟨aeval w θP / aeval w θQ, div_mem (aeval_memK θP) (aeval_memK θQ), ?_⟩
  have hτ : D.τ ^ e ≠ 0 := zpow_ne_zero _ D.unif.ne_zero
  have e2 : algebraMap (FunField k) D.L' ((algebraMap (Poly2 k) (FunField k)) P / (algebraMap (Poly2 k) (FunField k)) Q - aeval w θP / aeval w θQ) =
      D.τ ^ e * algebraMap (FunField k) D.L' ((algebraMap (Poly2 k) (FunField k)) P) / (D.τ ^ e * algebraMap (FunField k) D.L' ((algebraMap (Poly2 k) (FunField k)) Q)) -
        aeval η θP / aeval η θQ := by
    rw [map_sub, map_div₀, map_div₀, hη, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
      mul_div_mul_left _ _ hτ]
  exact val_lt_one_of_map D (by rw [e2]; exact cong_trans D.V' h1 h2)

end RationalFibre.PR
