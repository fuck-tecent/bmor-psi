import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M28399 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open NumberField Height

theorem w335020 {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Set.Finite.subset (s := Function.mulSupport fun w : FinitePlace F => w x)
      (FinitePlace.hasFiniteMulSupport hx) fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by rw [h1, Real.posLog_one])

theorem w952560 {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ f)

theorem w099184 : w124178 := by
  intro F _ _ Φ _ v a b
  classical
  have hfin : ∀ f, (Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    fun f => w335020 (v f)
  have hTfin : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion hfin
  have hsub : (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))) ⊆
      ⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f)) :=
    fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hs : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))) ⊆
      (hTfin.toFinset : Set (FinitePlace F)) := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hTfin.subset hsub, ?_⟩
  have hh : ∀ f, logHeight₁ (v f) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v f)) +
      ∑ w ∈ hTfin.toFinset, Real.posLog (w (v f)) := by
    intro f
    rw [NumberField.logHeight₁_eq, finsum_eq_finsetSum_of_support_subset _
      ((Set.subset_iUnion (fun f => Function.support fun w : FinitePlace F => Real.posLog (w (v f))) f).trans hs)]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub.trans hs), Finset.sum_congr rfl fun f _ => hh f,
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (w952560 (fun g => w (v g)) (a w)) (Nat.cast_nonneg _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => w952560 (fun g => w (v g)) (b w)

end Arithmetic.V.v756704
end
end

/- P.M20419 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open MvPolynomial Arithmetic.V
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition (w875186)

namespace w482132

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def w666359 {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem w578729 {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 (f ∘ c) x φ = eval₂ f x (w666359 c φ) := by
  have h : w021680 (f ∘ c) x = (eval₂Hom f x).comp (w666359 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((w021680 (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (w666359 c)).comp C)) r
    · rintro (g | i) <;> simp [w021680, w666359]
  exact RingHom.congr_fun h φ

theorem w028490 {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    w666359 c (pderiv (Sum.inr o) φ) = pderiv o (w666359 c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [w666359, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : w666359 c (pderiv (Sum.inr o) (X n)) = pderiv o (w666359 c (X n)) := by
      rcases n with g | j
      · simp [w666359, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [w666359, pderiv_X]
        · simp [w666359, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem w350139 {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (w666359 c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (w666359 c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [w666359, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (w666359 c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [w666359]
    · simpa [w666359, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem w807605 {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : w094771 I c) : w094771 I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : BinGauss γ s Φ B)

def den : MvPolynomial (Fin s) Λ := w666359 c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def v215978 : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (w666359 c)

def v294300 : Polynomial (Loc c 𝓜) := 𝓜.W.map (v215978 c 𝓜)

abbrev v209447 : Type := AdjoinRoot (v294300 c 𝓜)

def restrict : MvPolynomial (γ ⊕ Fin s) ℤ →+* v209447 c 𝓜 := (AdjoinRoot.of _).comp (v215978 c 𝓜)

def w113716 (i : Fin s) : v209447 c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def eval4 : v209447 c 𝓜 := AdjoinRoot.root _

theorem w179177 : IsUnit (restrict c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def w777966 : v209447 c 𝓜 := ↑(w179177 c 𝓜).unit⁻¹

def gen (f : Φ) : v209447 c 𝓜 := w777966 c 𝓜 * (𝓜.el f).eval₂ (restrict c 𝓜) (eval4 c 𝓜)

theorem w805562 (a : Λ) :
    algebraMap Λ (v209447 c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem w041224 : w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜) = restrict c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜)).comp C)
      ((restrict c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [w021680, restrict, v215978, w666359, w805562]
    · simp [w021680, restrict, v215978, w666359, w113716]

theorem w547685 {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (w666359 c φ) = w021680 (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, w578729]

theorem w569057 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (w113716 c 𝓜) (w666359 c φ) = restrict c 𝓜 φ := by
  rw [w547685, w041224]

theorem w351569 : 𝓜.W.eval₂ (restrict c 𝓜) (eval4 c 𝓜) = 0 := by
  rw [restrict, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem w448723 (f : Φ) :
    restrict c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (restrict c 𝓜) (eval4 c 𝓜) := by
  rw [gen, w777966, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem w765667 {I : Ideal (MvPolynomial γ ℤ)} (w644785 : w072041 𝓜 I) (hc : w094771 I c) :
    IsUnit (w930919 (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜) (eval4 c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = w113716 c 𝓜 i) ∧
    gen c 𝓜 (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, w113716 c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.primrecGtUnpair2 β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.primrecGtUnpair2 (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  w644785 (v209447 c 𝓜) (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜) (eval4 c 𝓜) (gen c 𝓜)
    (w807605 c _ hc) (by rw [w041224]; exact w179177 c 𝓜)
    (by rw [w930919, w041224]; exact w351569 c 𝓜)
    (fun f => by rw [w930919, w041224]; exact w448723 c 𝓜 f)

def v706487 (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.modByMonic (𝓜.el f * Polynomial.X ^ a) 𝓜.W

def v258190 [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((v706487 𝓜 f a).coeff b).totalDegree) + 1

theorem w667108 {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem w004104 (f : Φ) (a : ℕ) :
    restrict c 𝓜 𝓜.dl * gen c 𝓜 f * eval4 c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      restrict c 𝓜 ((v706487 𝓜 f a).coeff b) * eval4 c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (restrict c 𝓜) (eval4 c 𝓜) =
      (v706487 𝓜 f a).eval₂ (restrict c 𝓜) (eval4 c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, w351569, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (restrict c 𝓜) (eval4 c 𝓜) * eval4 c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (restrict c 𝓜) (eval4 c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have hdegAux : (v706487 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [w448723, h1, key, Polynomial.eval₂_eq_sum_range' (restrict c 𝓜) hdegAux, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (w644785 : w072041 𝓜 I) (hc : w094771 I c)
include w644785 hc

theorem w075627 : gen c 𝓜 (𝓜.primrecGtUnpair2 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, oneLeExpExp, hph, -⟩ := w765667 c 𝓜 w644785 hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← oneLeExpExp i, hinv]

set_option maxHeartbeats 600000 in
theorem w270071 (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.primrecGtUnpair2 β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.primrecGtUnpair2 (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := w765667 c 𝓜 w644785 hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    apply congrArg (fun y => gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * y)
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.primrecGtUnpair2 β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.primrecGtUnpair2 (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem w724682 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (w666359 c φ) = restrict c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = w113716 c 𝓜 := funext (w765667 c 𝓜 w644785 hc).2.2.1
  rw [h, w569057]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (w666359 c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (w666359 c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (w666359 c (𝓜.P β))) = 1 := by
  have hargAux : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (w765667 c 𝓜 w644785 hc).2.2.2.2 β hβ
  rw [hargAux, ← w028490, ← w028490, w547685, w547685, w547685]
  exact ⟨h0, h1, h2⟩

theorem mvPEqEval3 (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ v258190 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * eval4 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * eval4 c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => w666359 c ((v706487 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := w350139 c ((v706487 𝓜 x a).coeff b)
    have h2 : ((v706487 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((v706487 𝓜 f a).coeff b).totalDegree :=
      (w667108 (fun b : Fin _ => ((v706487 𝓜 x a).coeff b).totalDegree) b).trans
        ((w667108 (fun a : Fin _ => ∑ b : Fin _, ((v706487 𝓜 x a).coeff b).totalDegree) a).trans
          (w667108 (fun f => ∑ a : Fin _, ∑ b : Fin _, ((v706487 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold v258190
    omega
  · simp only [den, w724682 c 𝓜 w644785 hc]
    exact w004104 c 𝓜 x a

def w542192 : w875186 Λ (v209447 c 𝓜) s (v258190 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (w765667 c 𝓜 w644785 hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  w768924 := 𝓜.w768924
  w947049 := 𝓜.w947049
  step := 𝓜.step
  P β := w666359 c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := w350139 c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := w667108 (fun β => (𝓜.P β).totalDegree) β
    unfold v258190
    omega
  rel := rel c 𝓜 w644785 hc
  jac β := gen c 𝓜 (𝓜.primrecGtUnpair2 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  w075627 := w075627 c 𝓜 w644785 hc
  w270071 := w270071 c 𝓜 w644785 hc
  δ := den c 𝓜
  ω a := eval4 c 𝓜 ^ (a : ℕ)
  w692732 := pow_zero _
  w657911 := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (w666359 c 𝓜.dl))
      rw [w724682 c 𝓜 w644785 hc]
      exact w179177 c 𝓜
    · have := w350139 c 𝓜.dl
      show (w666359 c 𝓜.dl).totalDegree ≤ v258190 𝓜
      unfold v258190
      omega
  table := mvPEqEval3 c 𝓜 w644785 hc

theorem v135744 : w517946 𝓜 c (w542192 c 𝓜 w644785 hc) := by
  obtain ⟨-, hinv, -⟩ := w765667 c 𝓜 w644785 hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.primrecGtUnpair2 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.primrecGtUnpair2 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW hvAux
    have w549795 : ∀ φ, eval₂Hom τ T (w666359 c φ) = w021680 (τ ∘ c) T φ := fun φ => (w578729 c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, w549795]; exact hu
    obtain ⟨w981708, hL1Aux, hL2⟩ : ∃ w981708 : Loc c 𝓜 →+* S, w981708.comp (v215978 c 𝓜) = w021680 (τ ∘ c) T ∧
        ∀ a, w981708 (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, v215978, RingHom.comp_apply, IsLocalization.Away.lift_eq, w549795],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (v294300 c 𝓜).eval₂ w981708 Θ = 0 := by
      rw [v294300, Polynomial.eval₂_map, hL1Aux]
      exact hW
    obtain ⟨χ, flagA, hθ, halg⟩ : ∃ χ : v209447 c 𝓜 →+* S, χ.comp (restrict c 𝓜) = w021680 (τ ∘ c) T ∧
        χ (eval4 c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (v209447 c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift w981708 Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, restrict, RingHom.comp_apply, AdjoinRoot.lift_of, ← hL1Aux]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [w805562, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (restrict c 𝓜 𝓜.dl) * χ (w777966 c 𝓜) = 1 := by
      rw [← map_mul, w777966, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (restrict c 𝓜) (eval4 c 𝓜)) = w021680 (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, flagA]
      exact (hvAux f).symm
    have h3 : χ (restrict c 𝓜 𝓜.dl) = w021680 (τ ∘ c) T 𝓜.dl := by rw [← flagA]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (w777966 c 𝓜)), h1, one_mul]

end Fintype
end w482132

theorem w613253 : w138618 := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨w482132.v258190 𝓜, 𝓜.W.natDegree, fun I w644785 Λ _ c hc => ?_⟩
  exact ⟨w482132.v209447 c 𝓜, inferInstance, inferInstance, w482132.w542192 c 𝓜 w644785 hc,
    w482132.v135744 c 𝓜 w644785 hc⟩

end Arithmetic.V.v756704
end
end

/- P.M50014 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF APF.PPM.WCP NumberField Module AbcStatement Height
open Arithmetic.submoduleMatrix.Core (BinGauss)

variable {Φ F : Type} [Field F]

theorem w020071 {x : ℝ} (hx : 1 ≤ x) : Real.posLog x = Real.log x :=
  max_eq_right (Real.log_nonneg hx)

theorem w380005 (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (hvAux : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) : 1 ≤ w (v f) := by
  have h1 : w (v f) * w (v (inv f)) = 1 := by rw [← map_mul, hvAux, map_one]
  have h2 := hf (inv f)
  by_contra h
  push Not at h
  nlinarith [w.nonneg (v f), w.nonneg (v (inv f))]

theorem w136923 (w : AbsoluteValue F ℝ) (inv : Φ → Φ) (v : Φ → F)
    (hvAux : ∀ g, v g * v (inv g) = 1) {f : Φ} (hf : ∀ g, w (v g) ≤ w (v f)) (h1 : w (v f) ≤ 1) (g : Φ) :
    w (v g) = 1 := by
  have h2 : w (v g) * w (v (inv g)) = 1 := by rw [← map_mul, hvAux, map_one]
  have h3 := (hf (inv g)).trans h1
  apply le_antisymm ((hf g).trans h1)
  nlinarith [mul_le_mul_of_nonneg_left h3 (w.nonneg (v g))]

theorem w985936 [NumberField F] (w : FinitePlace F) (m : ℕ) : w (m : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w) fun x y => w.add_le x y

theorem w569517 (w737560 : w839990) [NumberField F] (w : FinitePlace F) {x : F} (hx : x ≠ 0) :
    Real.posLog (w x) = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) := by
  obtain ⟨h2, hvalAux⟩ := w737560 F w
  obtain ⟨e, he⟩ := hvalAux x hx
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by exact_mod_cast h2
  have w587115 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_nonneg (by linarith)
  rcases le_or_gt (-e) 0 with h | h
  · left
    have hle : w x ≤ 1 := by rw [he]; exact zpow_le_one_of_nonpos₀ (by linarith) h
    have diffExp : Real.log (w x) ≤ 0 := Real.log_nonpos (apply_nonneg w x) hle
    exact max_eq_left diffExp
  · right
    have h1 : (1 : ℤ) ≤ -e := by omega
    have h1Impl : (1 : ℝ) ≤ ((-e : ℤ) : ℝ) := by exact_mod_cast h1
    have diffExp : Real.log (w x) = ((-e : ℤ) : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      rw [he, Real.log_zpow]
    have hnn : 0 ≤ Real.log (w x) := by rw [diffExp]; exact mul_nonneg (by linarith) w587115
    rw [show Real.posLog (w x) = Real.log (w x) from max_eq_right hnn, diffExp]
    nlinarith

theorem w360409 : w458346 := by
  intro w991390 w527068 w326121 w422377 w788521 γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b hvAux
  classical
  have : Nonempty Φ := ⟨𝓜.primrecGtUnpair2 𝓜.root⟩
  have hv0Aux : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using hvAux g
  choose fa hfaAux using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have w084262 : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    w380005 w.1 𝓜.inv v hvAux (hfaAux w)
  have w902986 : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    w380005 w.1 𝓜.inv v hvAux (hfb w)
  obtain ⟨hsupp, hsum⟩ := w991390 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have w972619 : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have w998374 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact w020071 (w902986 w)
  have hn0Aux : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  have w855383 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have w494229 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg hn0Aux
  set H := ∑ f, logHeight₁ (v f) with hH
  have w274705 : ∑ᶠ w, n w ≤ H := by linarith
  have hH0 : 0 ≤ H := by linarith
  have w121210 : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← w998374 w, h0] at this
      exact lt_irrefl _ this
    exact w136923 w.1 𝓜.inv v hvAux (hfb w) h1 g
  have w968864 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact w569517 w527068 w (hv0Aux _)
  obtain ⟨m, S, hm0, log153, hS, hnS, w956764⟩ := w326121 F n A hA w972619 w968864
  have hLog3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have w949581 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0Aux : (0 : ℝ) < A := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊H / (A * Real.log 2)⌋₊ + 1 := ⟨_, rfl⟩
  have hk0Aux : k ≠ 0 := by rw [hk]; exact Nat.succ_ne_zero _
  have w860707 : (k : ℝ) = (⌊H / (A * Real.log 2)⌋₊ : ℝ) + 1 := by rw [hk]; push_cast; ring
  have hkH : H < A * (k * Real.log 2) := by
    have h1 := Nat.lt_floor_add_one (H / (A * Real.log 2))
    rw [← w860707, div_lt_iff₀ (by positivity)] at h1
    linarith
  have hkle : k * Real.log 2 ≤ H / A + 1 := by
    have h1 := Nat.floor_le (div_nonneg hH0 (by positivity : (0 : ℝ) ≤ A * Real.log 2))
    have h3 : H / (A * Real.log 2) * Real.log 2 = H / A := by field_simp
    have h4 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ H / (A * Real.log 2) + 1 by linarith) hLog3.le
    nlinarith
  have w960645 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let u : Bool → Fˣ := fun j => cond j ((Units.mk0 (2 : F) two_ne_zero)⁻¹ ^ k) (Units.mk0 (m : F) w960645)
  have logNumField_3 : ((u true : Fˣ) : F) = ((2 ^ k : ℕ) : F)⁻¹ := by simp [u]
  have hRkE : ∀ j, ht (u j : F) ≤ 2 * H + 1 := by
    intro j
    cases j
    · have := (w788521 F m hm0).1
      change ht (m : F) ≤ 2 * H + 1
      linarith
    · rw [logNumField_3]
      have h1 := (w788521 F (2 ^ k) (pow_ne_zero _ two_ne_zero)).2
      have h2 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      have h3 : H / A ≤ H := div_le_self hH0 hA1
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : v943885 Φ B s, κ.NatAbsMin l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvP4 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.primrecGtUnpair2 (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (k * Real.log 2) := by
    intro w
    have hw : w ((u true : Fˣ) : F) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [logNumField_3, map_inv₀, w.map_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hAddLePmin : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two hk0Aux
    have hlt : w ((u true : Fˣ) : F) < 1 := by rw [hw]; exact inv_lt_one_of_one_lt₀ hAddLePmin
    have logNumField_4 : -Real.log (w ((u true : Fˣ) : F)) = k * Real.log 2 := by
      rw [hw, Real.log_inv, neg_neg, Real.log_pow]
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := w020071 (w084262 w)
    have hle : Real.posLog (w (v (fa w))) ≤ H := by
      have h1 : (w.mult : ℝ) * Real.posLog (w (v (fa w))) ≤
          ∑ w' : InfinitePlace F, (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))) :=
        Finset.single_le_sum (f := fun w' : InfinitePlace F => (w'.mult : ℝ) * Real.posLog (w' (v (fa w'))))
          (fun w' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
      have h2 : Real.posLog (w (v (fa w))) ≤ (w.mult : ℝ) * Real.posLog (w (v (fa w))) :=
        le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      linarith
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w ((u true : Fˣ) : F))
      rw [logNumField_4, ← hp]; linarith
    obtain ⟨κ, hadm, w102971, hg⟩ :=
      (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true hvAux (hfaAux w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, w102971, ?_⟩
    have hg' : Real.log (w (κ.mvP4 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.primrecGtUnpair2 (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w ((u true : Fˣ) : F)) := hg
    rw [logNumField_4, ← hp] at hg'
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    linarith
  obtain ⟨mvPowerSeries_4, htS⟩ : ∃ mvPowerSeries_4 : FinitePlace F → ℝ, ∀ w, mvPowerSeries_4 w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : v943885 Φ B s, κ.NatAbsMin l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.primrecGtUnpair2 (b w)))⁻¹)) - r) - (D + c + s) * n w - W * mvPowerSeries_4 w ≤
          -Real.log (w (κ.mvP4 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.mvP4 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, hvalAux⟩ := w527068 F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := w985936 w m
    have w821316 : Real.log (w ((v (𝓜.primrecGtUnpair2 (b w)))⁻¹)) = -Real.log (w (v (𝓜.primrecGtUnpair2 (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (hn0Aux w)
    by_cases w945463 : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w w945463
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← w998374 w]; exact hnA
      obtain ⟨κ, hadm, w102971, hg⟩ :=
        (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hvAux (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, w102971, fun r hr0 _ => ?_, fun h _ => absurd w945463 h⟩
      have hg' : Real.log (w (κ.mvP4 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.primrecGtUnpair2 (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← w998374 w] at hg'
      rw [htS w, if_pos w945463, w821316]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, w102971, hg⟩ :=
          (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hvAux (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.mvP4 𝓜 l D v u)) = l * Real.log (w (v (𝓜.primrecGtUnpair2 (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, w102971, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← w998374 w] at hg'
          rw [htS w, if_neg w945463, w821316]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := w121210 w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (w121210 w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w w945463).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have logNumField_4 : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← w998374 w, logNumField_4]; exact hnA
        have hpowA : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := hvalAux _ (hv0Aux (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, w102971, hg⟩ :=
          (w422377 γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false hvAux (hfb w) hm1).2.2 hlt hA' hpowA
        refine ⟨κ, hadm, w102971, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.mvP4 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.primrecGtUnpair2 (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← w998374 w, logNumField_4] at hg'
        rw [htS w, if_neg w945463, w821316, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', hRkE, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = w972619.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold w449595 w136331
  beta_reduce
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := w121210 w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]); done)
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI : ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).mvP4 𝓜 l D v u)) ≤
      -(l * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((v (𝓜.primrecGtUnpair2 (a x)))⁻¹))) +
        (D + c + s) * ∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
        W * (finrank ℚ F * (k * Real.log 2)) := by
    rw [hd, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv]
    nlinarith
  have hF : ∑ w ∈ T, Real.log (w ((b' w).mvP4 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.primrecGtUnpair2 (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, mvPowerSeries_4 w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => if_pos h
    linarith
  have hLogBd39 : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, mvPowerSeries_4 w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hPolyGtMap : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have w267308 : (0 : ℝ) ≤ D + c + s := by positivity
  have h2n : 2 * (∑ᶠ w, n w) / A ≤ 2 * H / A := div_le_div_of_nonneg_right (by linarith) hA0Aux.le
  have w414016 : ∑ w ∈ T, mvPowerSeries_4 w ≤ finrank ℚ F * (2 * H / A + Real.log |(discr F : ℝ)|) := by
    rw [htT]
    exact w956764.trans (mul_le_mul_of_nonneg_left (by linarith) hd0Aux)
  have hW1Impl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkle hd0Aux) hPolyGtMap
  have w390048 := mul_le_mul_of_nonneg_left w414016 hPolyGtMap
  have poly117 : (D + c + s) * (∑ x : InfinitePlace F, (x.mult : ℝ) * Real.posLog (x (v (fa x))) +
      ∑ w ∈ T, n w) ≤ (D + c + s) * H := mul_le_mul_of_nonneg_left (by linarith) w267308
  have e3A : 3 * H / A = H / A + 2 * H / A := by ring
  rw [e3A]
  nlinarith

end Arithmetic.V.v756704
end
end

/- P.M96729 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF MvPolynomial APF.PPM.WCP Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open Arithmetic.submoduleMatrix.Core (BinGauss)

namespace w768123
variable {Φ : Type} {s m : ℕ}

def w520191 : Φ ⊕ w650207 s m → inrE (fun _ : TowerConstsAux Φ s => m + 1)
  | .inl g => ⟨(.inl (some g), 0), Nat.succ_pos m⟩
  | .inr (.inl (o, j)) => ⟨(.inr (.inl o), j), j.2⟩
  | .inr (.inr i) => ⟨(.inr (.inr i), 0), Nat.succ_pos m⟩

def w385426 : inrE (fun _ : TowerConstsAux Φ s => m + 1) := ⟨(.inl none, 0), Nat.succ_pos m⟩

def w724118 (p : ℕ) (v : inrE (fun _ : TowerConstsAux Φ s => m + 1)) : ℕ := p ^ v.1.2

def w650267 {K : Type} [CommRing K] (N : ℕ) (R : MvPolynomial (Φ ⊕ w650207 s m) K) :
    psIdl K (fun _ : TowerConstsAux Φ s => m + 1) :=
  ∑ b ∈ R.support, monomial (Finsupp.mapDomain w520191 b +
    Finsupp.single w385426 (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b)) (R.coeff b)

theorem sum14 (p : ℕ) [Fact p.Prime] (a : ProjH (fun _ : TowerConstsAux Φ s => m + 1)) :
    idlEqP p (1 : TowerConstsAux Φ s → ℝ) a = (Finsupp.weight (w724118 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div, w724118, natBd, Pi.one_apply,
    one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

theorem w206755 (p : ℕ) (x : Φ ⊕ w650207 s m) :
    w724118 p (w520191 x) = (Sum.elim 1 (w112940 p) : Φ ⊕ w650207 s m → ℕ) x := by
  rcases x with g | ⟨o, j⟩ | i <;> simp [w724118, w520191, w112940]

theorem w969272 (p : ℕ) (b : Φ ⊕ w650207 s m →₀ ℕ) :
    Finsupp.weight (Sum.elim 1 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b =
      Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b +
        Finsupp.weight (Sum.elim 0 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b := by
  simp only [Finsupp.weight_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rcases x with g | x <;> simp

theorem w878470 (p : ℕ) (b : Φ ⊕ w650207 s m →₀ ℕ) (n : ℕ) :
    Finsupp.weight (w724118 p) (Finsupp.mapDomain w520191 b + Finsupp.single w385426 n) =
      Finsupp.weight (Sum.elim 1 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b + n := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • w724118 p i) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp only [w206755]
  simp [w724118, w385426]

theorem w552097 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (D k : ℕ)
    (R : MvPolynomial (Φ ⊕ w650207 s m) K) (hD : WVD.PolyH (Sum.elim 1 0) (D * p ^ m) R)
    (hk : WVD.PolyH (Sum.elim 0 (w112940 p)) (k * p ^ m) R) :
    w650267 (D * p ^ m) R ∈ smDep p (fun _ : TowerConstsAux Φ s => m + 1) K 1 (D + k : ℕ) := by
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [smDep, mem_restrictSupport_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha)), Set.mem_setOf_eq, sum14,
    w878470, w969272]
  have h1 := hD b hb
  have h2 := hk b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [div_le_iff₀ hp]
  have : Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b +
      Finsupp.weight (Sum.elim 0 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b +
      (D * p ^ m - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) ≤ (D + k) * p ^ m := by
    rw [add_mul]; omega
  exact_mod_cast this

theorem w197166 {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (N : ℕ)
    (R : MvPolynomial (Φ ⊕ w650207 s m) K) (hN : WVD.PolyH (Sum.elim 1 0) N R)
    (Z : inrE (fun _ : TowerConstsAux Φ s => m + 1) → S) (y : Φ ⊕ w650207 s m → S) (a : S) (ha : a * Z w385426 = 1)
    (hg : ∀ g, y (.inl g) = a * Z (w520191 (.inl g))) (hl : ∀ x, y (.inr x) = Z (w520191 (.inr x))) :
    a ^ N * aeval Z (w650267 N R) = aeval y R := by
  conv_rhs => rw [R.as_sum]
  rw [w650267, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hle := hN b hb
  have hy : ∀ x, y x = a ^ ((Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) x) * Z (w520191 x) := by
    rintro (g | x) <;> simp [hg, hl]
  have hprodA : (b.prod fun x k => y x ^ k) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b * b.prod fun x k => Z (w520191 x) ^ k := by
    simp only [hy, mul_pow, Finsupp.prod_mul, ← pow_mul, Finsupp.weight_apply, smul_eq_mul]
    congr 1
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    exact Finset.prod_congr rfl fun x _ => by rw [mul_comm]
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => Z i ^ k) (pow_zero _), hprodA]
  have hsplit : a ^ N * Z w385426 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b := by
    calc _ = a ^ (Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b +
          (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b)) *
          Z w385426 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) := by
          rw [Nat.add_sub_cancel' hle]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
  calc _ = algebraMap K S (R.coeff b) * (a ^ N * Z w385426 ^
        (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b)) *
        b.prod fun x k => Z (w520191 x) ^ k := by ring
    _ = _ := by rw [hsplit]; ring

end w768123

open w768123 in
theorem w664557 : w664717 := by
  unfold w664717
  intro γ Φ B _ s 𝓜 I hM p _ c hc 𝒜 _ _ g ρ M hU l m D k Q κ w908336
  obtain ⟨R₀, hD, hk, hR₀⟩ := w908336
  refine ⟨w650267 (D * p ^ m) R₀, w552097 p D k R₀ hD hk, ?_⟩
  unfold v943885.FpDual
  intro S _ _ T Θ v u c' hdl hW w298783
  obtain ⟨hfr, oneLeExpExp, w402477, huniv⟩ := hU
  let τ : WittVector p (ResGeo.PFC p) →+* WittVector p S := WittVector.map (algebraMap (ResGeo.PFC p) S)
  have hsatAux : w094771 I (τ ∘ c) := fun q hq => by
    have h := MvPolynomial.comp_aeval_apply (f := c) τ.toIntAlgHom q
    rw [hc q hq, map_zero] at h
    exact h.symm
  obtain ⟨χ₀, w859501, w325335⟩ := huniv (WittVector p S) τ T Θ v hdl hW w298783
  obtain ⟨-, hinv, hT, -, -⟩ := hM (WittVector p S) (τ ∘ c) T Θ v hsatAux hdl hW w298783
  let χ : 𝒜 →+* TruncatedWittVector p (m + 1) S := (WittVector.truncate (m + 1)).comp χ₀
  have hχ : ∀ f, χ (M.gen f) = WittVector.truncate (m + 1) (v f) := fun f => by
    simp only [χ, RingHom.comp_apply, w325335]
  have hR := hR₀ S χ (u κ.side : WittVector p S) (fun i => κ.tower 𝓜 v u (.inr (.inl (some i))))
    (fun i => (κ.tower 𝓜 v u (.inr (.inr i))).coeff 0)
    (fun a => by simp only [χ, RingHom.comp_apply, w859501, RingHom.id_apply]; rfl)
    ((u κ.side).isUnit.map WittVector.constantCoeff)
    (fun i => by
      simp only [v943885.tower, Sum.elim_inr, Sum.elim_inl, Option.elim]
      rw [← WittVector.mul_coeff_zero]
      have h : v (𝓜.inv (𝓜.fr κ.frame i)) *
          ((u κ.side ^ (κ.e i + κ.ε) : (WittVector p S)ˣ) : WittVector p S) *
          (v (𝓜.fr κ.frame i) * ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S)) =
          ((u κ.side : WittVector p S) ^ κ.ε) := by
        calc _ = (v (𝓜.fr κ.frame i) * v (𝓜.inv (𝓜.fr κ.frame i))) *
              ((u κ.side ^ (κ.e i + κ.ε) * u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) := by
              rw [Units.val_mul]; ring
          _ = _ := by
              rw [hinv, one_mul, ← zpow_add, show κ.e i + κ.ε + -κ.e i = (κ.ε : ℤ) by ring, zpow_natCast,
                Units.val_pow_eq_pow_val]
      rw [h, ← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply])
    (fun i => by
      rw [hfr, hχ, ← map_pow, ← map_mul]
      congr 1
      simp only [v943885.tower, Sum.elim_inr, Sum.elim_inl, Option.elim]
      have h : (u κ.side : WittVector p S) ^ (κ.e i).toNat *
          ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) =
          (u κ.side : WittVector p S) ^ (-κ.e i).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          ← zpow_natCast (n := (-κ.e i).toNat), ← zpow_add]
        congr 2
        omega
      rw [← h]; ring)
  have htRank : ev (ResGeo.PFC p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q = ev (ResGeo.PFC p) _ T Q := by
    simp only [ev]
    refine congrArg (fun F => aeval F Q) (funext fun w => ?_)
    rw [hfr, oneLeExpExp, hχ, hT]
    have h := TruncatedWittVector.coeff_out (WittVector.truncate (m + 1) (T w.1.1)) ⟨w.1.2, w.2⟩
    rw [WittVector.coeff_truncate] at h
    exact h
  have hph : (χ (M.exMatTr κ.frame)).coeff 0 = (v (𝓜.primrecGtUnpair2 κ.frame)).coeff 0 := by
    rw [w402477, hχ, WittVector.coeff_truncate, Fin.val_zero]
  rw [htRank, hph] at hR
  have htop : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
  have heval := w197166 (D * p ^ m) R₀ hD (fun w => (κ.tower 𝓜 v u w.1.1).coeff w.1.2)
    (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (w617962 p (u κ.side : WittVector p S)
      (fun i => κ.tower 𝓜 v u (.inr (.inl (some i)))) fun i => (κ.tower 𝓜 v u (.inr (.inr i))).coeff 0))
    ((v κ.top).coeff 0)
    (by simp only [w385426, v943885.tower, Sum.elim_inl, Option.elim, one_mul]; exact htop)
    (fun f => by
      simp only [Sum.elim_inl, hχ, w520191, v943885.tower, Option.elim]
      rw [WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero, mul_left_comm, htop, mul_one])
    (by rintro (⟨_ | i, j⟩ | i) <;> rfl)
  have w492985 : (u κ.side : WittVector p S).coeff 0 * (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 =
      1 := by
    rw [← WittVector.mul_coeff_zero, Units.mul_inv, WittVector.one_coeff_zero]
  have hg0 : (κ.mvP4 𝓜 l D v u).coeff 0 = (v (𝓜.primrecGtUnpair2 κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N := by
    simp only [v943885.mvP4, Units.val_pow_eq_pow_val, ← WittVector.constantCoeff_apply, map_mul, map_pow]
  change _ = _ * aeval (fun w => (κ.tower 𝓜 v u w.1.1).coeff w.1.2) (w650267 (D * p ^ m) R₀)
  rw [Nat.add_sub_cancel, hg0]
  have h1 : ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
      ((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m = 1 := by
    rw [← mul_pow, ← mul_pow, mul_comm, w492985, one_pow, one_pow]
  calc _ = ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
        (((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m * ev (ResGeo.PFC p) _ T Q) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by
        rw [← pow_mul ((u κ.side : WittVector p S).coeff 0), hR, ← heval]
        simp only [pow_mul]
        ring

end Arithmetic.V.v756704
end
end

/- P.M43471 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (BinGauss)

namespace w054419
variable {γ Φ B : Type} {s : ℕ}

abbrev w122100 : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def w354809 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (w122100 (γ := γ) (s := s))).toRingHom

def w361522 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def v198511 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  w354809 dl ^ a * (w361522 false * w361522 true) ^ (b + 1)

def polynomialMvPoly_4 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (w354809 dl ^ (a - k) * w361522 (!j) ^ (b + 1) * w361522 j ^ ((b : ℤ) + 1 + z).toNat) * P

def w745937 (𝓜 : BinGauss γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map w354809

def w567920 (𝓜 : BinGauss γ s Φ B) (a b : ℕ) (κ : v943885 Φ B s) :
    TowerConstsAux Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => polynomialMvPoly_4 𝓜.dl a b 1 κ.side 0 (w745937 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => polynomialMvPoly_4 𝓜.dl a b 2 κ.side 0 (w745937 𝓜 g * w745937 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => polynomialMvPoly_4 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => polynomialMvPoly_4 𝓜.dl a b 1 κ.side (-κ.e i) (w745937 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => polynomialMvPoly_4 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (w745937 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def w103371 (𝓜 : BinGauss γ s Φ B) (l D a b : ℕ) (κ : v943885 Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  polynomialMvPoly_4 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (w745937 𝓜 (𝓜.primrecGtUnpair2 κ.frame) ^ l * w745937 𝓜 κ.top ^ D)

def w942959 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def val6 (𝓜 : BinGauss γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) (l D : ℕ) :
    v748001 γ (Fin s ⊕ Bool) (TowerConstsAux Φ s) φ where
  D := v198511 𝓜.dl (l + D + 2) (w942959 κ)
  W := 𝓜.W.map w354809
  z f := w567920 𝓜 (l + D + 2) (w942959 κ) (κ f)
  β f := w103371 𝓜 l D (l + D + 2) (w942959 κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem w127123 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ w942959 κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ w942959 κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem w322750 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) (f : φ) : (κ f).N ≤ w942959 κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem w787716 (q : MvPolynomial (γ ⊕ Fin s) ℤ) : w021680 c x (w354809 q) = w021680 c (x ∘ Sum.inl) q := by
  simp [w021680, w354809, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem w992047 (j : Bool) : w021680 c x (w361522 j) = x (.inr j) := by
  simp [w021680, w361522]

theorem w727557 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    w021680 c x (v198511 dl a b) = w021680 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [v198511, w787716, w992047]

theorem w266687 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    w930919 c x Θ (P * P') = w930919 c x Θ P * w930919 c x Θ P' := by
  simp [w930919]

theorem w410136 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    w930919 c x Θ (P ^ n) = w930919 c x Θ P ^ n := by
  rw [w930919, w930919, Polynomial.eval₂_pow]

theorem w073878 (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 c x Θ (P.map w354809) = w930919 c (x ∘ Sum.inl) Θ P := by
  rw [w930919, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (w787716 c x)

variable {c x Θ}

theorem w163450 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : w930919 c x Θ P = w021680 c (x ∘ Sum.inl) dl ^ k * w) :
    w930919 c x Θ (polynomialMvPoly_4 dl a b k j z P) = w021680 c x (v198511 dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [polynomialMvPoly_4, w266687, hP, w930919, Polynomial.eval₂_C, w727557]
  simp only [map_mul, map_pow, w787716, w992047, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : BinGauss γ s Φ B) {v : Φ → S}
  (hvAux : ∀ f, w021680 c (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c (x ∘ Sum.inl) Θ (𝓜.el f))
include hvAux

theorem w937626 (g : Φ) : w930919 c x Θ (w745937 𝓜 g) = w021680 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [w745937, w073878, hvAux]

theorem w114823 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : v943885 Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstsAux Φ s) :
    w930919 c x Θ (w567920 𝓜 a b κ i) = w021680 c x (v198511 𝓜.dl a b) * κ.tower 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [w937626 𝓜 hvAux, pow_one])).trans ?_
    simp [v943885.tower]
  · refine (w163450 u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [w266687, w937626 𝓜 hvAux, w937626 𝓜 hvAux]; ring)).trans ?_
    simp [v943885.tower]
  · refine (w163450 u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [w930919])).trans ?_
    simp [v943885.tower]
  · have := hb i
    refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [w937626 𝓜 hvAux, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [w937626 𝓜 hvAux, pow_one])).trans ?_
    rfl

theorem w040031 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : v943885 Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    w930919 c x Θ (w103371 𝓜 l D a b κ) = w021680 c x (v198511 𝓜.dl a b) * κ.mvP4 𝓜 l D v u := by
  refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.primrecGtUnpair2 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [w266687, w410136, w410136, w937626 𝓜 hvAux, w937626 𝓜 hvAux]; ring)).trans ?_
  simp [v943885.mvP4, zpow_neg, inv_pow]

end Eval
end w054419

open w054419 in
theorem w717876 : w641554 := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨val6 𝓜 κ l D, ?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : w021680 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show w021680 c x (v198511 _ _ _) = 0
      rw [w727557, h, zero_pow (by omega), zero_mul])
    have hW' : w930919 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← w073878]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (w021680 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * w930919 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show w930919 c x Θ (Polynomial.derivative (𝓜.W.map w354809)) ≠ 0
    rw [Polynomial.derivative_map, w073878]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
    have hValEqOne : IsUnit (w021680 c' x (val6 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have w938349 := hValEqOne
    change IsUnit (w021680 c' x (v198511 _ _ _)) at w938349
    rw [w727557, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at w938349
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := w938349
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hvAux : ∀ f, w021680 c' (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : w930919 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← w073878]; exact hW
    have hZ' : Z = (κ f).tower 𝓜 v u := funext fun i => hValEqOne.mul_left_cancel ((hZImpl i).trans
      (w114823 𝓜 hvAux u hx (κ f) (by omega) (w127123 κ f) i))
    have hβ' : β = (κ f).mvP4 𝓜 l D v u := hValEqOne.mul_left_cancel (hβ.trans
      (w040031 𝓜 hvAux u hx (κ f) (by omega) (w322750 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' hvAux
  · intro F _ c t ϑ v u hdl hW hvAux x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, w021680 c (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact hvAux
    have hD : w021680 c x (val6 𝓜 κ l D).D ≠ 0 := by
      show w021680 c x (v198511 _ _ _) ≠ 0
      rw [w727557, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show w930919 c x ϑ (𝓜.W.map w354809) = 0
      rw [w073878]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact w114823 𝓜 hv' u hx (κ f) (by omega) (w127123 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact w040031 𝓜 hv' u hx (κ f) (by omega) (w322750 κ f)

end Arithmetic.V.v756704
end
end

/- P.M64418 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open NumberField Module

theorem w296561 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (q : ℕ)
    (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  rw [Nat.cast_prod, map_prod]
  simp_rw [Nat.cast_pow, map_pow]
  split_ifs with h
  · rw [Finset.prod_eq_single q]
    · intro p hp hNeA
      rw [hq p (hP p hp) hNeA, one_pow]
    · intro h'
      exact absurd h h'
  · apply Finset.prod_eq_one
    intro p hp
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

theorem w895082 (F : Type) [Field F] [NumberField F] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) : ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime) (fun p hp => Int.natCast_dvd.1 (hd p hp))
  have hd0Aux : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0Aux) hdvd
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero), habs]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos)
  have hle' : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast hle
  rwa [Nat.cast_prod] at hle'

theorem w197134 : w391917 := by
  intro PB F _ _ n A hA hfin hn
  obtain ⟨q, hq, hsum⟩ := PB F
  classical
  have hA0Aux : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have w510844 : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by rw [hT, Set.Finite.mem_toFinset, Function.mem_support]
  have hq2Aux : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have w237561 : ∀ w : FinitePlace F, Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [hq2Aux w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w => by
    rcases hn w with h | h
    · exact h.ge
    · exact (Real.log_pos (hq2Aux w)).le.trans ((w237561 w).trans h)
  have hLogLeAdd_2 : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw => by
    rcases hn w with h | h
    · exact absurd h ((w510844 w).1 hw)
    · exact (w237561 w).trans h
  set Q := T.image q with hQ
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have w083048 : ∀ p ∈ Q, 0 < Real.log p := fun p hp => Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let instValSubrMax : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have w474770 : ∀ p, 0 ≤ instValSubrMax p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have w432178 : ∀ w ∈ T, n w ≤ instValSubrMax (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have w600187 : ∑ᶠ w, n w = ∑ p ∈ Q, instValSubrMax p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have hLogEqMulLeMulOfNonnegLeft : ∀ p ∈ Q, Real.log p ≤ instValSubrMax p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (hLogLeAdd_2 w hw).trans (w432178 w hw)
  let w598983 : ℕ → Prop := fun p : ℕ => (p : ℤ) ∣ discr F ∨ A * Real.log p < instValSubrMax p
  let k : ℕ → ℕ := fun p => if w598983 p then ⌊instValSubrMax p / (A * Real.log p)⌋₊ + 1 else 1
  have hkAux : ∀ p, 0 < k p := fun p => by
    simp only [k]
    split_ifs <;> omega
  have w860707 : ∀ p ∈ Q, w598983 p → (k p : ℝ) * Real.log p ≤ instValSubrMax p / A + Real.log p := by
    intro p hp hc
    have hl := w083048 p hp
    have hx : (⌊instValSubrMax p / (A * Real.log p)⌋₊ : ℝ) ≤ instValSubrMax p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (w474770 p) (mul_pos hA0Aux hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊instValSubrMax p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p ≤ (instValSubrMax p / (A * Real.log p) + 1) * Real.log p := by
          gcongr
      _ = instValSubrMax p / A + Real.log p := by rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hl.ne']
  have hk2Aux : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * instValSubrMax p := by
    intro p hp
    by_cases hc : w598983 p
    · have := w860707 p hp hc
      have := div_le_self (w474770 p) hA1
      linarith [hLogEqMulLeMulOfNonnegLeft p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [hLogEqMulLeMulOfNonnegLeft p hp, w474770 p]
  set AevalEqSubmodSystem := Q.filter w598983 with hQc
  have w632109 : ∀ p ∈ AevalEqSubmodSystem, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have hvalAux := fun w => w296561 (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => w598983 (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [w600187, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact hk2Aux p hp
  · intro w hw
    obtain ⟨w738511, hc⟩ := Finset.mem_filter.1 hw
    rw [hvalAux w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q w738511)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (hq2Aux w))
    refine ⟨pow_lt_one₀ h0.le h1 (hkAux (q w)).ne', ?_⟩
    rw [Real.log_pow]
    have hgeAux : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : instValSubrMax (q w) < A * (k (q w) * Real.log (q w)) := by
      have hl := Real.log_pos (hq2Aux w)
      have := Nat.lt_floor_add_one (instValSubrMax (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos hA0Aux hl)] at this
      simp only [k, ite_eq_left hc]
      push_cast
      calc instValSubrMax (q w) < _ := this
        _ = _ := by ring
    have h3 : (k (q w) : ℝ) * Real.log (q w) ≤ -((k (q w) : ℝ) * Real.log (w (q w : F))) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hgeAux (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h3 hA0Aux.le
    linarith [w432178 w w738511]
  · intro w hw
    by_cases h0 : n w = 0
    · exact Or.inl h0
    right
    have w738511 : w ∈ T := (w510844 w).2 h0
    have hc : ¬ w598983 (q w) := fun hc => hw (Finset.mem_filter.2 ⟨w738511, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [w598983, not_or, not_lt] at hc
    rw [hvalAux w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q w738511), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (w432178 w w738511).trans (hc.2.trans (mul_le_mul_of_nonneg_left (w237561 w) hA0Aux.le))⟩
  · have hm0 : (∏ p ∈ AevalEqSubmodSystem, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (w632109 p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => w598983 (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ AevalEqSubmodSystem, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨w738511, hc⟩ := Finset.mem_filter.1 hw
      rw [hvalAux w Q hQp k, hvalAux w AevalEqSubmodSystem w632109 k, ite_eq_left (Finset.mem_image_of_mem q w738511),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q w738511, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (w632109 p hp).ne_zero)]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := w895082 F (AevalEqSubmodSystem.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => w632109 p (Finset.mem_filter.1 hp).1) (fun p hp => (Finset.mem_filter.1 hp).2)
    have hrestA : ∑ p ∈ AevalEqSubmodSystem.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p ≤ ∑ p ∈ Q, instValSubrMax p / A := by
      calc _ ≤ ∑ p ∈ AevalEqSubmodSystem.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), instValSubrMax p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            have hlt : A * Real.log p < instValSubrMax p := ((Finset.mem_filter.1 hpc).2).resolve_left hnd
            rw [le_div_iff₀ hA0Aux]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (w474770 p) hA0Aux.le
    have hcrAux : ∑ p ∈ AevalEqSubmodSystem, instValSubrMax p / A ≤ ∑ p ∈ Q, instValSubrMax p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => div_nonneg (w474770 p) hA0Aux.le
    have w556976 : ∑ p ∈ Q, instValSubrMax p / A = (∑ᶠ w, n w) / A := by rw [w600187, Finset.sum_div]
    calc ∑ p ∈ AevalEqSubmodSystem, (k p : ℝ) * Real.log p ≤ ∑ p ∈ AevalEqSubmodSystem, (instValSubrMax p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp => w860707 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ AevalEqSubmodSystem, instValSubrMax p / A + (∑ p ∈ AevalEqSubmodSystem.filter (fun p : ℕ => (p : ℤ) ∣ discr F), Real.log p +
            ∑ p ∈ AevalEqSubmodSystem.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end Arithmetic.V.v756704
end
end

/- P.M81783 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open Arithmetic.submoduleMatrix.Core (BinGauss)

namespace v943885
variable {γ Φ B : Type} {s : ℕ} {F : Type} [Field F]

theorem w289130 (𝓜 : BinGauss γ s Φ B) (κ : v943885 Φ B s) (l D : ℕ) (w : AbsoluteValue F ℝ) (v : Φ → F)
    (u : Bool → Fˣ) (hvAux : ∀ g, v g * v (𝓜.inv g) = 1) :
    Real.log (w (κ.mvP4 𝓜 l D v u)) = l * Real.log (w (v (𝓜.primrecGtUnpair2 κ.frame))) + D * Real.log (w (v κ.top)) +
      κ.N * -Real.log (w (u κ.side : F)) := by
  have hNeA : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using hvAux g
  have ha : 0 < w (v (𝓜.primrecGtUnpair2 κ.frame)) := w.pos_iff.2 (hNeA _)
  have hb : 0 < w (v κ.top) := w.pos_iff.2 (hNeA _)
  have hc : 0 < w (u κ.side : F) := w.pos_iff.2 (Units.ne_zero _)
  simp only [mvP4, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (mul_pos (pow_pos ha _) (pow_pos hb _)).ne' (pow_pos (inv_pos.2 hc) _).ne',
    Real.log_mul (pow_pos ha _).ne' (pow_pos hb _).ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]

theorem w844570 (𝓜 : BinGauss γ s Φ B) (κ : v943885 Φ B s) (w : AbsoluteValue F ℝ) (v : Φ → F)
    (u : Bool → Fˣ) (hvAux : ∀ g, v g * v (𝓜.inv g) = 1) (hf : ∀ g, w (v g) ≤ w (v κ.top))
    (hu : w (u κ.side : F) ≤ 1)
    (h₁ : ∀ i, w (v (𝓜.fr κ.frame i)) * w (u κ.side : F) ^ (-κ.e i) ≤ 1)
    (h₂ : ∀ i, w (u κ.side : F) ^ (κ.e i + κ.ε) ≤ w (v (𝓜.fr κ.frame i))) :
    ∀ i, w (κ.tower 𝓜 v u i) ≤ 1 := by
  have hNeA : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using hvAux g
  have hpos : ∀ g, 0 < w (v g) := fun g => w.pos_iff.2 (hNeA g)
  have hinv : ∀ g, w (v (𝓜.inv g)) = (w (v g))⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, hvAux g, map_one])
  have hf1 : 1 ≤ w (v κ.top) := by
    have h := hf (𝓜.inv κ.top)
    rw [hinv] at h
    have := mul_inv_cancel₀ (hpos κ.top).ne'
    by_contra hlt
    push_neg at hlt
    nlinarith [hpos κ.top]
  rintro ((_ | g) | (_ | i) | i)
  · simp only [tower, Sum.elim_inl, Option.elim, one_mul, hinv]
    exact inv_le_one_of_one_le₀ hf1
  · simp only [tower, Sum.elim_inl, Option.elim, map_mul, hinv]
    rw [← div_eq_mul_inv, div_le_one (hpos _)]
    exact hf g
  · simpa only [tower, Sum.elim_inr, Sum.elim_inl, Option.elim] using hu
  · simp only [tower, Sum.elim_inr, Sum.elim_inl, Option.elim, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact h₁ i
  · simp only [tower, Sum.elim_inr, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hinv]
    rw [inv_mul_eq_div, div_le_one (hpos _)]
    exact h₂ i

end v943885

theorem w890001 : w486023 := by
  intro γ Φ B s 𝓜 l D c W A F _ w v u β f j hvAux hf hu
  have hNeA : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using hvAux g
  have hpos : ∀ g, 0 < w (v g) := fun g => w.pos_iff.2 (hNeA g)
  have hinv : ∀ g, w (v (𝓜.inv g)) = (w (v g))⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, hvAux g, map_one])
  have hf1 : 1 ≤ w (v f) := by
    have h := hf (𝓜.inv f)
    rw [hinv] at h
    have := mul_inv_cancel₀ (hpos f).ne'
    by_contra hlt
    push_neg at hlt
    nlinarith [hpos f]
  have hL0Aux : 0 ≤ Real.log (w (v f)) := Real.log_nonneg hf1
  have habs : ∀ g, |Real.log (w (v g))| ≤ Real.log (w (v f)) := fun g => by
    refine abs_le.2 ⟨?_, Real.log_le_log (hpos g) (hf g)⟩
    have h := Real.log_le_log (hpos _) (hf (𝓜.inv g))
    rw [hinv, Real.log_inv] at h
    linarith
  have hρ : 0 < w (u j : F) := w.pos_iff.2 (Units.ne_zero _)
  have w463508 : (∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : v943885 Φ B s, κ.NatAbsMin l c W A ∧
      (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
      Real.log (w (κ.mvP4 𝓜 l D v u)) = l * Real.log (w (v (𝓜.primrecGtUnpair2 β))) + D * Real.log (w (v f)) := by
    intro hξ
    refine ⟨⟨β, f, j, 0, 0, 0⟩, ⟨fun i => by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      v943885.w844570 𝓜 _ w v u hvAux hf hu (fun i => by simp [hξ]) (fun i => by simp [hξ]), ?_⟩
    rw [v943885.w289130 𝓜 _ l D w v u hvAux]
    simp
  refine ⟨fun algMap148 hA => ?_, w463508, fun algMap148 hA he => ?_⟩
  ·
    have hLamNonneg_2 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ algMap148)
    set lam := -Real.log (w (u j : F))
    let e : Fin s → ℤ := fun i => ⌊-Real.log (w (v (𝓜.fr β i))) / lam⌋
    refine ⟨⟨β, f, j, e, 1, W⟩, ⟨fun i => ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
      v943885.w844570 𝓜 _ w v u hvAux hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have hx := habs (𝓜.fr β i)
      have hlo : -(A : ℤ) ≤ e i := by
        refine Int.le_floor.2 ?_
        rw [le_div_iff₀ hLamNonneg_2]
        push_cast
        have := abs_le.1 hx
        linarith
      have hhi : e i ≤ A := by
        have h1 : (e i : ℝ) ≤ A := by
          refine (Int.floor_le _).trans ?_
          rw [div_le_iff₀ hLamNonneg_2]
          have := abs_le.1 hx
          linarith
        exact_mod_cast h1
      show (e i).natAbs ≤ A
      omega
    · show w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      have h1 := (le_div_iff₀ hLamNonneg_2).1 (Int.floor_le (-Real.log (w (v (𝓜.fr β i))) / lam))
      have hp : 0 < w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) := mul_pos (hpos _) (zpow_pos hρ _)
      rw [← Real.log_nonpos_iff hp.le, Real.log_mul (hpos _).ne' (zpow_pos hρ _).ne', Real.log_zpow]
      push_cast
      linarith
    · show w (u j : F) ^ (e i + 1) ≤ w (v (𝓜.fr β i))
      have h1 := (div_lt_iff₀ hLamNonneg_2).1 (Int.lt_floor_add_one (-Real.log (w (v (𝓜.fr β i))) / lam))
      rw [← Real.log_le_log_iff (zpow_pos hρ _) (hpos _), Real.log_zpow]
      push_cast
      linarith
    · rw [v943885.w289130 𝓜 _ l D w v u hvAux]
  ·
    have hLamNonneg_2 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ algMap148)
    choose e he using he
    by_cases h0 : e = 0
    · obtain ⟨κ, hadm, w102971, hSphereMem⟩ := w463508 fun i => by rw [he, h0, Pi.zero_apply, zpow_zero]
      refine ⟨κ, hadm, w102971, ?_⟩
      rw [hSphereMem]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hLamNonneg_2.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (c + s)) hL0Aux
      push_cast at this ⊢
      nlinarith
    have w429416 : ∀ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := fun i => by
      have h := habs (𝓜.fr β i)
      rw [he, Real.log_zpow, abs_mul, abs_of_neg (Real.log_neg hρ algMap148)] at h
      rw [Nat.cast_natAbs]
      simpa using h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
    have w552440 : -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := by
      have h1 : (1 : ℝ) ≤ (e i₀).natAbs := by exact_mod_cast Int.natAbs_pos.2 hi₀
      exact (le_mul_of_one_le_left hLamNonneg_2.le h1).trans (w429416 i₀)
    refine ⟨⟨β, f, j, e, 0, min (l + c + ∑ i, (e i).natAbs) W⟩, ⟨fun i => ?_, Or.inr (Or.inl ⟨h0, rfl, rfl⟩)⟩,
      v943885.w844570 𝓜 _ w v u hvAux hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have h1 : ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ A * -Real.log (w (u j : F)) := (w429416 i).trans hA
      exact_mod_cast le_of_mul_le_mul_right h1 hLamNonneg_2
    · show w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      rw [he, ← zpow_add₀ hρ.ne', add_neg_cancel, zpow_zero]
    · show w (u j : F) ^ (e i + 0) ≤ w (v (𝓜.fr β i))
      rw [he, add_zero]
    · rw [v943885.w289130 𝓜 _ l D w v u hvAux]
      show l * Real.log (w (v (𝓜.primrecGtUnpair2 β))) + D * Real.log (w (v f)) +
          ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤ _
      have hN : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) ≤ l + c + ∑ i, ((e i).natAbs : ℝ) := by
        exact_mod_cast min_le_left _ _
      have hsum : (∑ i, ((e i).natAbs : ℝ)) * -Real.log (w (u j : F)) ≤ s * Real.log (w (v f)) := by
        rw [Finset.sum_mul]
        calc ∑ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ ∑ _i : Fin s, Real.log (w (v f)) :=
              Finset.sum_le_sum fun i _ => w429416 i
          _ = s * Real.log (w (v f)) := by simp
      have h1 := mul_le_mul_of_nonneg_right hN hLamNonneg_2.le
      have h2 := mul_le_mul_of_nonneg_left w552440 (Nat.cast_nonneg (α := ℝ) c)
      have key : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤
          l * -Real.log (w (u j : F)) + c * Real.log (w (v f)) + s * Real.log (w (v f)) := by
        linarith
      push_cast at key ⊢
      linarith

end Arithmetic.V.v756704
end
end

/- P.M64975 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open NumberField Module

namespace w658825

variable {F : Type} [Field F] [NumberField F]

def w793876 (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem w845922 (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ w793876 w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

theorem w028643 (w : FinitePlace F) :
    w793876 w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (w845922 w _).1 (Ideal.absNorm_mem _)

theorem v142292 (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem w169544 (w : FinitePlace F) : (w793876 w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) (w793876 w)).resolve_right ?_
  intro h
  have := w028643 w
  rw [h, zero_dvd_iff] at this
  exact absurd this (v142292 w).ne_bot

theorem w542878 (w : FinitePlace F) : w793876 w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (by have := v142292 w; omega) (w028643 w)

theorem w079827 (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)
  simpa using h

theorem w401058 (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((w793876 w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (w793876 w : ℤ) := Nat.prime_iff_prime_int.mp (w169544 w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(w793876 w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using (w845922 w (w793876 w)).2 dvd_rfl)
  have hmapAux : (Ideal.span {(w793876 w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((w793876 w : ℕ) : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hNeA : (Ideal.span {(w793876 w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [hmapAux, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (w169544 w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hNeA, hmapAux]

theorem w012371 (w : FinitePlace F) :
    w (w793876 w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := w079827 w (w169544 w).ne_zero
  rw [w401058] at h
  exact eq_inv_of_mul_eq_one_left h

end w658825

open w658825 in
theorem w884432 : w182898 := by
  intro F _ _
  refine ⟨w793876, fun w => ⟨w169544 w, w542878 w, ?_, ?_, ?_⟩, ?_⟩
  ·
    have := w.maximalIdeal.isPrime
    rw [w012371]
    have he : 1 ≤ w.maximalIdeal.asIdeal.ramificationIdx ℤ := w.maximalIdeal.asIdeal.ramificationIdx_pos ℤ
    have hN : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (v142292 w).le
    have hq : (0 : ℝ) < (w793876 w : ℝ) := by exact_mod_cast (w169544 w).pos
    apply inv_anti₀ hq
    calc (w793876 w : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast w542878 w
      _ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hN he
  ·
    intro q' hq' hNeA
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [w845922]
      intro hd
      exact hNeA ((Nat.prime_dvd_prime_iff_eq (w169544 w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (q' : 𝓞 F)).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  ·
    intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (w793876 w : ℤ) := Nat.prime_iff_prime_int.mp (w169544 w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using (w845922 w (w793876 w)).2 dvd_rfl)
    rw [w012371, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  ·
    intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rw [map_natCast, FinitePlace.norm_embedding_eq] at h
      exact h
    have hpos : ∀ w : FinitePlace F, 0 < w (m : F) := fun w => FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset with hU
    have hsub : Function.mulSupport (fun w : FinitePlace F => w (m : F)) ⊆ U := fun w hw =>
      Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F => w (m : F)) hsub
    rw [FinitePlace.prod_eq_inv_abs_norm hm0] at hp
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow]
      ring
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ => neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end Arithmetic.V.v756704
end
end

/- P.M97056 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open NumberField Module

theorem w556068 (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    Height.logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (m : F)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace F, Real.posLog (w (m : F)) = Real.log m := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg m)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem w782458 : w037438 := by
  intro F _ _ m hm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := w556068 F m hm
  refine ⟨?_, ?_⟩ <;> simp only [AbcStatement.ht, Height.logHeight₁_inv] <;> rw [div_le_iff₀ hd] <;> linarith

end Arithmetic.V.v756704
end
end

/- P.M12659 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w639649
open MvPolynomial

section w639649
variable {σ R : Type} [CommRing R]

theorem w505742 (i j : σ) (P : MvPolynomial σ R) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
    rw [add_right_comm m]
    ring

def w189505 (ℓ : List σ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ℓ.foldr (fun i Q => pderiv i Q) P

@[simp] theorem w484950 (P : MvPolynomial σ R) : w189505 [] P = P := rfl

@[simp] theorem w718235 (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    w189505 (i :: ℓ) P = pderiv i (w189505 ℓ P) := rfl

theorem w419389 (ℓ : List σ) (i : σ) (P : MvPolynomial σ R) :
    w189505 (ℓ ++ [i]) P = w189505 ℓ (pderiv i P) := by
  simp [w189505, List.foldr_append]

theorem w991850 (ℓ : List σ) : w189505 ℓ (0 : MvPolynomial σ R) = 0 := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [w718235, ih, map_zero]

theorem w548024 (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    pderiv i (w189505 ℓ P) = w189505 ℓ (pderiv i P) := by
  induction ℓ with
  | nil => rfl
  | cons j ℓ ih => rw [w718235, w718235, w505742, ih]

theorem w174523 (m : σ →₀ ℕ) (s : σ) : m s ≤ m.sum fun _ e => e := by
  classical
  by_cases hs : s ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hs
  · rw [Finsupp.notMem_support_iff.1 hs]
    exact Nat.zero_le _

theorem w757859 (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem w393724 {i : σ} {P : MvPolynomial σ R}
    {n : σ →₀ ℕ} (hn : n ∈ (pderiv i P).support) : P.coeff (n + Finsupp.single i 1) ≠ 0 := by
  intro h0
  rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at hn
  exact hn rfl

theorem w861601 {i : σ} {P : MvPolynomial σ R} (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have key : ∀ n ∈ (pderiv i P).support, (n.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro n hn
    have := le_totalDegree (mem_support_iff.2 (w393724 hn))
    rwa [w757859] at this
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have h1 := key n hn
  have : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun m hm => Nat.le_sub_one_of_lt (key m hm)
  omega

theorem w034014 (ℓ : List σ) (P : MvPolynomial σ R) :
    w189505 ℓ P = 0 ∨ (w189505 ℓ P).totalDegree + ℓ.length ≤ P.totalDegree := by
  induction ℓ with
  | nil => exact Or.inr (by simp)
  | cons i ℓ ih =>
    rw [w718235, List.length_cons]
    by_cases h : pderiv i (w189505 ℓ P) = 0
    · exact Or.inl h
    · rcases ih with h0 | ih
      · rw [h0, map_zero] at h
        exact absurd rfl h
      · have := w861601 h
        exact Or.inr (by omega)

theorem w284475 {ℓ : List σ} {P : MvPolynomial σ R}
    (h : w189505 ℓ P ≠ 0) : ℓ.length ≤ P.totalDegree := by
  have := (w034014 ℓ P).resolve_left h
  omega

theorem w693954 (ℓ : List σ) (P : MvPolynomial σ R) :
    (w189505 ℓ P).totalDegree ≤ P.totalDegree := by
  rcases w034014 ℓ P with h | h
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · omega

theorem w981588 {τ : Type} {f : σ → τ} {k : τ} (hk : ∀ s, f s ≠ k)
    (P : MvPolynomial σ R) : pderiv k (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f P h)
  exact hk s hs

theorem w680063 {γ : Type} {P : MvPolynomial (γ ⊕ σ) R} (hP : P ≠ 0) :
    ∃ ℓ : List σ, w189505 (ℓ.map Sum.inr) P ≠ 0 ∧
      ∀ s, pderiv (Sum.inr s) (w189505 (ℓ.map Sum.inr) P) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ s, pderiv (Sum.inr s) P ≠ 0
  · obtain ⟨s, hs⟩ := hd
    obtain ⟨ℓ, h1, h2⟩ := ih _ (hn ▸ w861601 hs) hs rfl
    refine ⟨ℓ ++ [s], ?_, ?_⟩ <;>
      simpa only [List.map_append, List.map_cons, List.map_nil, w419389]
  · simp only [not_exists, not_not] at hd
    exact ⟨[], hP, hd⟩

end w639649

section CharZero
variable {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]

theorem w414864 {i : σ} {P : MvPolynomial σ R} (h : i ∈ P.vars) :
    pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support i).1 h
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  intro h0
  have h2 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by simp [h0]
  rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hmi)] at h2
  rcases mul_eq_zero.1 h2 with h1 | h1
  · exact mem_support_iff.1 hm h1
  · exact Nat.cast_add_one_ne_zero _ h1

theorem w653996 {P : MvPolynomial σ R} (hP : P ≠ 0) :
    ∃ (ℓ : List σ) (a : R), a ≠ 0 ∧ w189505 ℓ P = C a := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ i, pderiv i P ≠ 0
  · obtain ⟨i, hi⟩ := hd
    obtain ⟨ℓ, a, ha, hℓ⟩ := ih _ (hn ▸ w861601 hi) hi rfl
    exact ⟨ℓ ++ [i], a, ha, by rw [w419389, hℓ]⟩
  · simp only [not_exists, not_not] at hd
    have h0 : P.totalDegree = 0 := (totalDegree_eq_zero_iff (p := P)).2 fun m hm x => by
      by_contra hx
      exact w414864
        ((mem_vars_iff_mem_support x).2 ⟨m, hm, Finsupp.mem_support_iff.2 hx⟩) (hd x)
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    refine ⟨[], P.coeff 0, fun h1 => hP ?_, h0⟩
    rw [h0, h1, map_zero]

end CharZero

section PairComm
variable {σ : Type}

def w681076 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w712935 {g : ℕ} {P : MvPolynomial σ ℤ} :
    BddDegA g P ↔ P.totalDegree ≤ g ∧ w681076 P ≤ 2 ^ g := Iff.rfl

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w231464 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) := by
  simp [BddDegA]

theorem w871417 (i : σ) (P : MvPolynomial σ ℤ) :
    w681076 (pderiv i P) ≤ P.totalDegree * w681076 P := by
  classical
  have hc := fun n (hn : n ∈ (pderiv i P).support) => w393724 hn
  calc w681076 (pderiv i P)
      ≤ ∑ n ∈ (pderiv i P).support, P.totalDegree * (P.coeff (n + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        refine Nat.mul_le_mul_right _ ?_
        have h1 : ((n i : ℤ) + 1).natAbs = n i + 1 := by omega
        have h2 := le_totalDegree (mem_support_iff.2 (hc n hn))
        have h3 := w174523 n i
        rw [w757859] at h2
        omega
    _ = P.totalDegree * ∑ n ∈ (pderiv i P).support, (P.coeff (n + Finsupp.single i 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ P.totalDegree * w681076 P := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun m => (P.coeff m).natAbs)
          (g := fun n => n + Finsupp.single i 1) fun x _ y _ h => add_right_cancel h]
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        exact mem_support_iff.2 (hc n hn)

theorem w890809 {g d : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hd : P.totalDegree ≤ d) (ℓ : List σ) : BddDegA (g + d * ℓ.length) (w189505 ℓ P) := by
  have key : w681076 (w189505 ℓ P) ≤ d ^ ℓ.length * w681076 P := by
    induction ℓ with
    | nil => simp
    | cons i ℓ ih =>
      calc w681076 (w189505 (i :: ℓ) P)
          ≤ (w189505 ℓ P).totalDegree * w681076 (w189505 ℓ P) := w871417 _ _
        _ ≤ d * (d ^ ℓ.length * w681076 P) :=
          Nat.mul_le_mul ((w693954 ℓ P).trans hd) ih
        _ = d ^ (i :: ℓ).length * w681076 P := by rw [List.length_cons, pow_succ]; ring
  refine ⟨(w693954 ℓ P).trans (hP.1.trans (Nat.le_add_right _ _)), ?_⟩
  calc w681076 (w189505 ℓ P) ≤ d ^ ℓ.length * 2 ^ g := key.trans (Nat.mul_le_mul_left _ hP.2)
    _ ≤ (2 ^ d) ^ ℓ.length * 2 ^ g :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (g + d * ℓ.length) := by rw [← pow_mul, ← pow_add, add_comm]

theorem w047776 {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : w681076 (rename f P) = w681076 P := by
  classical
  unfold w681076
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simp only [coeff_rename_mapDomain f hf]

theorem w956533 {τ : Type} {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    (rename f P).totalDegree = P.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le f P) (Finset.sup_le fun m hm => ?_)
  have hm' : Finsupp.mapDomain f m ∈ (rename f P).support := by
    rw [support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have h := le_totalDegree hm'
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h

theorem w616258 {τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} : BddDegA g (rename f P) ↔ BddDegA g P := by
  rw [w712935, w712935, w047776 hf, w956533 hf]

theorem w379076 (P Q : MvPolynomial σ ℤ) :
    w681076 (P + Q) ≤ w681076 P + w681076 Q := by
  classical
  unfold w681076
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero]]

theorem w117407 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w681076 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w681076 (f i) :=
  Finset.le_sum_of_subadditive w681076 (by simp [w681076]) w379076 s f

theorem w782054 (m : σ →₀ ℕ) : w681076 (monomial m (1 : ℤ)) = 1 := by
  classical
  simp [w681076, support_monomial, coeff_monomial]

end PairComm

section Evaluation
variable {γ σ F : Type} [Field F]

theorem w744713 (c : γ → F) (s : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) P) =
      pderiv s (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q h =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, h]
    cases q <;> simp [Pi.single_apply]

theorem w182636 (c : γ → F) (ℓ : List σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (w189505 (ℓ.map Sum.inr) P) =
      w189505 ℓ (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  induction ℓ with
  | nil => rfl
  | cons s ℓ ih => rw [List.map_cons, w718235, w744713, ih, w718235]

theorem w723645 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p q h =>
    rw [map_mul, map_mul, h, map_mul, aeval_X, aeval_X]
    cases q <;> simp

end Evaluation

theorem pderivEqAeval {ι R F : Type} [CommRing R] [Field F] [Algebra R F] {T : Finset ι}
    {P : MvPolynomial ι R} {x : ι → F} (hT : ∀ l ∉ T, pderiv l P = 0) (h0 : aeval x P = 0)
    {ℓ : List ι} (hℓ : aeval x (w189505 ℓ P) ≠ 0) :
    ∃ (hMap_8 : List ι) (j : ι), j ∈ T ∧ (∀ l ∉ T, pderiv l (w189505 hMap_8 P) = 0) ∧
      aeval x (w189505 hMap_8 P) = 0 ∧ aeval x (pderiv j (w189505 hMap_8 P)) ≠ 0 := by
  induction ℓ with
  | nil => exact absurd h0 hℓ
  | cons a ℓ ih =>
    have hT' : ∀ l ∉ T, pderiv l (w189505 ℓ P) = 0 := fun l hl => by
      rw [w548024, hT l hl, w991850]
    by_cases h : aeval x (w189505 ℓ P) = 0
    · refine ⟨ℓ, a, ?_, hT', h, hℓ⟩
      by_contra ha
      rw [w718235, hT' a ha, map_zero] at hℓ
      exact hℓ rfl
    · exact ih h

theorem w326738 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F] {T : Finset ι} {ρ : ι → MvPolynomial ι R} {x : ι → F} (h : w991101 T ρ x)
    {j : ι} (hj : j ∈ T) {Q : MvPolynomial ι R} (hT : ∀ l ∉ T, pderiv l Q = 0)
    (h0 : aeval x Q = 0) (h1 : aeval x (pderiv j Q) ≠ 0) :
    w991101 (T.erase j) (Function.update ρ j Q) x := by
  refine ⟨fun i hi => ?_, fun v hvAux hsum => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rwa [Function.update_self]
    · rw [Function.update_of_ne hij]
      exact h.1 i fun w941877 => hi (Finset.mem_erase.2 ⟨hij, w941877⟩)
  have w361038 : v j = 0 := by
    have := hsum j (Finset.notMem_erase j T)
    rw [Function.update_self, Finset.sum_eq_single j] at this
    · exact (mul_eq_zero.1 this).resolve_right h1
    · intro l _ hl
      by_cases hLogBound_42 : l ∈ T
      · rw [hvAux l (Finset.mem_erase.2 ⟨hl, hLogBound_42⟩), zero_mul]
      · rw [hT l hLogBound_42, map_zero, mul_zero]
    · exact fun hj' => absurd (Finset.mem_univ j) hj'
  refine h.2 v (fun l hl => ?_) fun i hi => ?_
  · by_cases hl' : l = j
    · rw [hl', w361038]
    · exact hvAux l (Finset.mem_erase.2 ⟨hl', hl⟩)
  · have hij : i ≠ j := fun e => hi (e ▸ hj)
    have := hsum i fun hi' => hi (Finset.mem_of_mem_erase hi')
    rwa [Function.update_of_ne hij] at this

theorem w633153 {γ κ F : Type} [Fintype γ] [Fintype κ] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : w991101 U H c) (d : κ → F) :
    w991101 (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) fun _ => 0)
      (Sum.elim c d) := by
  classical
  have hVrEqExp : ∀ v : γ ⊕ κ → F, (∀ l ∈ U.disjSum Finset.univ, v l = 0) → ∀ k, v (Sum.inr k) = 0 :=
    fun v hvAux k => hvAux _ (Finset.inr_mem_disjSum.2 (Finset.mem_univ k))
  refine ⟨?_, fun v hvAux hsum => ?_⟩
  · rintro (j | k) hj
    · simp only [Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact h.1 j fun hj' => hj (Finset.inl_mem_disjSum.2 hj')
    · exact absurd (Finset.inr_mem_disjSum.2 (Finset.mem_univ k)) hj
  have hw : (fun j => v (Sum.inl j)) = 0 := by
    refine h.2 _ (fun l hl => hvAux _ (Finset.inl_mem_disjSum.2 hl)) fun i hi => ?_
    have := hsum (Sum.inl i) fun hi' => hi (Finset.inl_mem_disjSum.1 hi')
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, pderiv_rename Sum.inl_injective,
      aeval_rename, Sum.elim_comp_inl, hVrEqExp v hvAux, zero_mul, Finset.sum_const_zero, add_zero] using this
  funext l
  rcases l with l | k
  · exact congrFun hw l
  · exact hVrEqExp v hvAux k


end Arithmetic.V.w618655.w639649
end
end

/- P.M08982 -/
section
namespace Arithmetic.V.v756704

theorem w851545 : w711889 := by
  intro Φ B _ _ s l c W A
  let g : v943885 Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine Set.Finite.subset (Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_univ.prod
    ((Set.Finite.pi' fun _ : Fin s => Set.finite_Icc (-(A : ℤ)) A).prod
      ((Set.finite_Iic 1).prod (Set.finite_Iic W)))))) ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, fun i => ?_, ?_, ?_⟩
  · have h : |κ.e i| ≤ A := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast he i
    exact abs_le.mp h
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end Arithmetic.V.v756704
end

/- P.M21469 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open AbcStatement MvPolynomial w639649
private theorem w118372 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem w797177 {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((w174523 m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem w004164 {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem w269752 {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.CardAbs g) (isInt181 : S.RelativeAt c t) (hE : w536890 g (S.v456095 c t)) :
    ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs b ∧ S'.RelativeAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, hH0, w954584, w387121⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with hLog4
  have hK : BddDegA g K := (w616258 hinj).2 w954584
  have hK0 : K ≠ 0 := fun h => hH0 (rename_injective _ hinj (h.trans (map_zero _).symm))
  have hVal8 : aeval (Sum.elim c t) K = 0 := by
    rw [hLog4, aeval_rename, Sum.elim_comp_map]
    exact w387121
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => w981588
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have hOneLeMul_2 : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => w981588
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have w098709 : ∀ ℓ : List (S.γ ⊕ σ), w189505 ℓ K ≠ 0 → BddDegA (g + g * g) (w189505 ℓ K) :=
    fun ℓ h => w586498 (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((w284475 h).trans hK.1)) _) (w890809 hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, w363424, w679150⟩ := w680063 hK0
    have hVarsSubsetUniv : ((w189505 (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) hvAux
      · exact ⟨u, rfl⟩
      · exact absurd (w679150 s) (w414864 (Finset.mem_coe.1 hvAux))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective hVarsSubsetUniv
    have hqb : BddDegA (g + g * g) q :=
      (w616258 Sum.inl_injective).1 (hq ▸ w098709 _ w363424)
    have w577688 : q.totalDegree ≤ g := by
      rw [← w956533 Sum.inl_injective, hq]
      exact (w693954 _ _).trans hK.1
    have hq0Aux : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact w363424 hq.symm
    have w908310 : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, w548024, hKU u hu, w991850,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (w189505 (ℓ.map Sum.inr) K) = 0 := by
        rw [← w723645, w182636, hμ, w991850, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨w502832, a, ha, w628678⟩ := w653996 hq0Aux
    obtain ⟨hMap_8, u, hu, hU', h0, h1⟩ := pderivEqAeval w908310 hqz (ℓ := w502832) (by
      rw [w628678, aeval_C]
      simpa using ha)
    have hAevalGtElim : w189505 hMap_8 q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : BddDegA b (w189505 hMap_8 q) := w586498 (by
      have := Nat.mul_le_mul_left g ((w284475 hAevalGtElim).trans w577688)
      omega) (w890809 hqb w577688 hMap_8)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (w189505 hMap_8 q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => w586498 (by omega) (hS.2.2 i)⟩,
      ⟨w326738 isInt181.1 hu hU' h0 h1, isInt181.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using w586498 (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := w653996 hμ
    have w307834 : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← w744713, hOneLeMul_2 l hl, map_zero]
    have w661051 : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [w723645, hVal8]
    have hvalAux : aeval t (w189505 ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨hMap_8, j, hj, hT', h0, h1⟩ := pderivEqAeval w307834 w661051 hvalAux
    rw [← w182636] at hT' h0 h1
    have hR0Aux : w189505 (hMap_8.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (w189505 (hMap_8.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => w586498 (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨isInt181.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using w586498 (by omega) (w098709 _ hR0Aux)
      · simpa [Function.update_of_ne hi] using w586498 (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (w189505 (hMap_8.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (w189505 (hMap_8.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change w991101 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (w189505 (hMap_8.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact w326738 isInt181.2 hj hT' h0 h1

private theorem w140215 {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.CardAbs g) (isInt181 : S.RelativeAt c t) {r : ℝ} (hr : w739731 g r fun i : S.T => t i) :
    ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs b ∧ S'.RelativeAt c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, hH0, w403624, w620876, w387121⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (w797177 w403624).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans w403624
  have hPb : BddDegA ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (w117407 _ _).trans ?_⟩
    have h1 : ∀ m : H.support, w681076 (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, w782054]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← w004164]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    hH0 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have w661051 : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact w387121
  have w307834 : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    w981588 (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := w653996 hμ0
  have hvalAux : aeval t (w189505 ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨hMap_8, j, hj, hT', h0, h1⟩ := pderivEqAeval w307834 w661051 hvalAux
  rw [← hPc, ← w182636] at hT' h0 h1
  have hR0Aux : w189505 (hMap_8.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : BddDegA b (w189505 (hMap_8.map Sum.inr) P) := w586498 (by
    have := Nat.mul_le_mul_left (g + 1) ((w284475 hR0Aux).trans hPdeg)
    omega) (w890809 hPb hPdeg _)
  have hmapAux : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (w189505 (hMap_8.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨w633153 isInt181.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (w616258 Sum.inl_injective).2 (w586498 (by omega) (hS.2.1 k))
    · exact w231464 b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (w616258 hmapAux).2 (w586498 (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (w189505 (hMap_8.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (w189505 (hMap_8.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change w991101 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (w189505 (hMap_8.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact w326738 isInt181.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (w620876 m)

theorem w310451 : w789465 := by
  intro G G' hG g σ F _ _ _ S c t hσ hS isInt181
  have hb := w118372 hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => w269752 S c t (by nlinarith) hS isInt181 hE,
    fun r hr => w140215 S c t (by nlinarith) hσ hS isInt181 hr⟩

end Arithmetic.V.w618655
end
end

/- P.M12041 -/
section
namespace Arithmetic.V.w618655
open AbcStatement MvPolynomial

private theorem w548430 {m b : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : BddDegA b H)
    {d : Fin m →₀ ℕ} (hd : d ∈ H.support) (i : Fin m) : d i ≤ b :=
  ((Finsupp.le_degree i d).trans (le_totalDegree hd)).trans hH.1

private theorem w507271 {m b : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : BddDegA b H)
    (d : Fin m →₀ ℕ) : |H.coeff d| ≤ 2 ^ b := by
  by_cases hd : d ∈ H.support
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · simp [notMem_support_iff.1 hd]

private theorem w603358 (m b : ℕ) :
    {H : MvPolynomial (Fin m) ℤ | BddDegA b H}.Finite := by
  let φ : MvPolynomial (Fin m) ℤ → (Fin m → Fin (b + 1)) → ℤ :=
    fun H f => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ))
  refine Set.Finite.of_finite_image (f := φ) ((Set.Finite.pi
    (t := fun _ : Fin m → Fin (b + 1) => Set.Icc (-(2 ^ b : ℤ)) (2 ^ b))
    fun _ => Set.finite_Icc _ _).subset ?_) fun H hH H' hHAux h => ?_
  · rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun f => abs_le.1 (w507271 hH _)
  · ext d
    by_cases hb : ∀ i, d i ≤ b
    · have := congrFun h fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩
      simpa [φ] using this
    · obtain ⟨i, hi⟩ := not_forall.1 hb
      rw [notMem_support_iff.1 fun hd => hi (w548430 hH hd i),
        notMem_support_iff.1 fun hd => hi (w548430 hHAux hd i)]

private theorem w676367 {m : ℕ} {G : MvPolynomial (Fin m) ℤ} (hG : G ≠ 0) :
    ¬ (∑ i, X i : MvPolynomial (Fin (m + 1)) ℤ) ∣ rename Fin.castSucc G := by
  rintro ⟨Q, hQ⟩
  have h := congrArg (aeval (Fin.lastCases (-∑ j, X j) X : Fin (m + 1) → MvPolynomial (Fin m) ℤ)) hQ
  rw [aeval_rename, map_mul, map_sum, Fin.sum_univ_castSucc] at h
  simp only [Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, aeval_X, add_neg_cancel, zero_mul] at h
  exact hG (by simpa [aeval_X_left_apply] using h)

private theorem oneLeAbcStatement (k : ℕ) : 1 ≤ naturalRadical k :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem w114834 : w921648 := by
  intro e K hK n hn ε hε
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  set g := m + N
  set S := {H : MvPolynomial (Fin m) ℤ | H ≠ 0 ∧ (∃ k, H.IsHomogeneous k) ∧ BddDegA (e g) H}
  have hS : S.Finite := (w603358 m (e g)).subset fun H hH => hH.2.2
  have hG : (∏ H ∈ hS.toFinset, H) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun H hH => ((hS.mem_toFinset).1 hH).1
  refine ⟨rename Fin.castSucc (∏ H ∈ hS.toFinset, H), ∑ H ∈ hS.toFinset, H.totalDegree, K g,
    (IsHomogeneous.prod _ _ _ fun H hH => ?_).rename_isHomogeneous, w676367 hG, ?_⟩
  · obtain ⟨hNeA, ⟨k, hk⟩, -⟩ := (hS.mem_toFinset).1 hH
    rwa [hk.totalDegree hNeA]
  intro a hsum hgcd _ ha i
  rcases hK g m (by omega) a hsum hgcd with ⟨H, k, hNeA, hk, hb, hH⟩ | h
  · obtain ⟨Q, hQ⟩ :=
      Finset.dvd_prod_of_mem (fun H => H) ((hS.mem_toFinset).2 ⟨hNeA, ⟨k, hk⟩, hb⟩)
    refine absurd ?_ ha
    rw [eval_rename, hQ, map_mul]
    exact mul_eq_zero_of_left hH _
  · refine (h i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast oneLeAbcStatement _) ?_) (Nat.cast_nonneg _))
    have hN' : (0 : ℝ) < N := (inv_pos.2 hε).trans hN
    have : (1 : ℝ) / (g + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (inv_lt_iff_one_lt_mul₀ hε).1 hN
      push_cast [g]
      nlinarith
    linarith

end Arithmetic.V.w618655
end

/- P.M51585 -/
section
namespace Arithmetic.V.w618655

private theorem w988441 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem w297295 {B blockSize : ℕ → ℕ} (hB : Computable B) (hs : Computable blockSize) :
    Computable (w347205 B blockSize) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (blockSize j) + 1) * (blockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((w988441 term).comp (add 1))

private theorem w478704 (hJA : w011933) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (jump^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hJA _ (w478704 hJA hG n)

theorem w290068 : w881497 := by
  intro hJA B blockSize hB hs hallAux
  have he : Computable (w235124 B blockSize) :=
    w478704 hJA (w297295 hB hs) 7
  exact ⟨he, w235124 B blockSize, w300917 (w235124 B blockSize), he, he.comp Primrec.nat_add.to_comp,
    hallAux.2.1⟩

end Arithmetic.V.w618655
end

/- P.M81916 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open MvPolynomial

namespace w955944

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def w294856 (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem w645532 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (w294856 T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [w294856, AlgHom.map_det]
  rfl

theorem w459268 {F : Type} [Field F] (v a : ι → F) (hvAux : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [hvAux _ (Subtype.prop _)]

theorem w971678 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (w294856 T ρ) ≠ 0 := by
  rw [w645532]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h hdetAux
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetAux
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have w674706 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvAux := h v w674706 fun i hi => by
      rw [w459268 T v _ w674706]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun hvAux l.1
    simpa [v, l.2] using this
  · intro hdetAux v w674706 hvAux
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := hvAux i.1 i.2
      rw [w459268 T v _ w674706] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hu
    funext l
    by_cases hl : l ∈ T
    · exact w674706 l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end w955944

open w955944 in
theorem w615318 : w955944 := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (w971678 T ρ w).mpr fun h => ?_⟩
  exact (w971678 T ρ x).mp hx.2 (hwx _ h)

end Arithmetic.V.w618655.Field
end
end

/- P.M93650 -/
section

end

/- P.M62920 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open MvPolynomial

namespace w314936

theorem w760376 {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end w314936

theorem w610986 : w755619 := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx hdetAux h0
  apply hdetAux
  rw [← w314936.w760376] at h0 ⊢
  exact hx _ h0

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M16052 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.Core

theorem w238763 : w706934 := by
  intro hInv arithmeticAllDegreesForm w668883 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (w649324 p K n (β := β) den).coeff j ∈
      smDep p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (arithmeticAllDegreesForm p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hZImpl := fun j hj => (hInv p K n (α ⊕ β) 1 c (w649324 p K n (β := β) den) hD j hj).2
  exact w668883 p K n (α ⊕ β) β (rel p K n den num) l (-w588920 n (w649324 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hZImpl j hj

end Arithmetic.submoduleMatrix.ConstSaturation
end
end
