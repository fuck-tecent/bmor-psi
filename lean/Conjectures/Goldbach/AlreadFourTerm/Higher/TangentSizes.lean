import Conjectures.Goldbach.AlreadFourTerm.Abc.RankComparison2
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittExponentials
import Conjectures.Goldbach.AlreadFourTerm.Higher.CoordinateProximities
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.Elimination
import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelApproximations
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelRelations




/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M53488 -/
/- PowLeSum · 逐项控制向量坐标的幂与和，为切空间计算给出一致界。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.V Arithmetic.V.w618655 Arithmetic.V.w618655.Field
open Fintype (card)

private theorem w195268 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : BddDegA g P) (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w244170 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, w195268 hb hg, hx⟩

private theorem smLeExp {g g' : ℕ} {X : v386368} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : Sized g X y c w) (hg : g ≤ g') : Sized g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => w244170 (h.size.1 j) hg,
    fun l => w244170 (h.size.2.1 l) hg, fun i => w244170 (h.size.2.2 i) hg⟩

private theorem powBd215 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w016201 {G : ℕ → ℕ} (hG : ValH G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (powBd215 hG _))

private theorem w324033 {G : ℕ → ℕ} (hG : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (w016201 hG k b'))

private theorem cardBd9 {G : ℕ → ℕ} (hG : ValH G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (powBd215 hG _)

private theorem w717705 {G : ℕ → ℕ} (hG : ValH G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem w557432 {K F : Type} [Field K] [Field F] (z : PtA K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [PtA.val, h]

private theorem w812145 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : w015344 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem w294624 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : PtA K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (hvAux : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (hNeA : w015344 x v I ≠ 0) :
    w015344 x' v' I ≠ 0 ∧ z.val (w015344 x' v' I) = w015344 x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (hvAux s (I t)).1 (hinv t)⟩
  have hdetAux : w015344 x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold w015344
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have w610844 : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, w557432 z z.A.zero_mem] at this
      exact w812145 hNeA t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, w557432 z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hvalAux : z.val (w015344 x' v' I) = w015344 x v I := by
    rw [hdetAux, w557432 z M.det.2, RingHom.map_det]
    unfold w015344
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (hvAux s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, w610844, ← w557432 z (hvAux s (I t)).1, (hvAux s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => hNeA ?_, hvalAux⟩
  rw [← hvalAux, h0, w557432 z z.A.zero_mem]
  exact map_zero z.φ

private theorem w627024 {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    w449595 j u a b = w449595 j' u' a' b' := by
  unfold w449595
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem w246151 {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : w739731 e r (t ∘ E)) : w739731 e r t := by
  obtain ⟨H, hH, hdegAux, hRkE, htRank⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans hdegAux, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact hRkE _
  · rw [eval_rename]
    exact htRank

private theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w392457 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem w635282 : w854014 := by
  classical
  intro G hG hL hSR g σ ν _ _ _ _ S X c' x' v' w065508 K₀ _ _ ι evalEqPoly x₀ e hcard hT hS hvAux hJA hfg hx₀ hfr
  have dep131 : G g ≤ G^[5] g := by simpa using w324033 hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // w015344 x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have w637405 : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have w909359 : ∀ a, ι (w693344 evalEqPoly (u a)) = w015344 x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (w065508 i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (w717705 hG B (Fintype.card_subtype_le _) hcard).trans dep131
  obtain ⟨germ17, hMemUnionLeftGt, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.v456095 c' (x' ∘ .inl)) c' x'
    (smLeExp hS dep131) K₀ hfg ι (card σ) evalEqPoly (fun i => x₀ (.inl (w065508 i))) hT₀ B u hnB
    (fun a i => by rw [w637405]; exact w244170 (hS.size.2.1 _) dep131)
    (fun a => ⟨fun h0 => a.2 (by rw [← w909359, h0, map_zero]), by rw [w909359]; exact hJA a.1⟩)
  let E : w198150 := { K := X.K, τ := S.U ⊕ S.T, y := S.v456095 c' (x' ∘ .inl), indep := hS.indep }
  have w691960 : ∀ l, w854558 (G^[6] g) (S.v456095 c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact w244170 h (by simpa using w324033 hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨germ17 ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (germ17 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le germ17 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have h6Aux : g * g + 2 * g ≤ G^[6] g :=
      (powBd215 hG g).trans (by  simpa using w324033 hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : germ17.card ≤ G^[6] g := by
      have := hMemUnionLeftGt.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have h8Aux : 2 * G^[6] g ≤ G^[7] g := cardBd9 hG 6 g
    have h9Aux : G^[7] g ≤ G^[30] g := w324033 hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := hMemUnionLeftGt.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact w244170 this (w324033 hG (by norm_num) le_rfl)
    · exact w244170 (hvAux p.1 p.2) (w324033 hG (by norm_num) le_rfl)
    · exact w244170 (w691960 l) (w324033 hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc w920957 w021286 hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := w021286
  have w360840 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      w920957 s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, w015344 x v I ≠ 0 → w015344 x' v' I ≠ 0 ∧ z.val (w015344 x' v' I) = w015344 x v I :=
    fun I hI => w294624 z hx w360840 (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with w094489
  have w596599 : w449595 (fun β => z.val (ι (w693344 evalEqPoly (u β)))) (fun β i => z.val (ι (u β i))) a b =
      w449595 (w015344 x v) (fun I s => x (I s)) a₀ b₀ := by
    refine w627024 (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [w909359]; exact (key _ (ha₀ w)).2
    · rw [w909359]; exact (key _ (hb₀ w)).2
    · simp only [w637405, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [w094489, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have w190606 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have w199096 : (g : ℝ) ≤ G^[5] g := by exact_mod_cast w016201 hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs w022506
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) w022506
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at w022506
      exact w022506
    nlinarith
  have hLeTransEq_72 : 0 ≤ J := Finset.sum_nonneg fun l _ => valNonneg2 _
  have w967578 : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w936681 : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast w324033 hG (by norm_num) le_rfl
  have w881007 := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right w936681 (w392457 F)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right w936681 (valNonneg2 _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => valNonneg2 (x i)) (Finset.mem_univ l))
    a b (by rw [w596599]; exact_mod_cast hineq _ hlt)
  · have w318454 : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ w065508 :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [w318454, ← Function.iterate_succ_apply' G 5] at w881007
    obtain ⟨H, hH, hdegAux, hRkE, htRank⟩ := w246151 w065508 w881007
    exact ⟨H, hH, hdegAux.trans (w324033 hG (by norm_num) le_rfl), hRkE, htRank⟩
  · have hf : finrank ℚ F ≤ g' := by omega
    have h1 : G^[5] g ≤ G^[5] g' := w324033 hG le_rfl (by omega)
    have h2 : g' ≤ G^[5] g' := w016201 hG 5 g'
    have h3 : 2 * G^[5] g' ≤ G^[6] g' := cardBd9 hG 5 g'
    omega
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast w016201 hG 6 g'
    nlinarith

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M45659 -/
/- HcardHg · 由有限指标集的基数和增长函数的单调性合并切向量估计。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.V Arithmetic.V.w618655 Arithmetic.V.w618655.Field

namespace w424374

theorem w496146 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have hidAux : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le hidAux k b)

theorem w616064 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (w496146 hL.1 hi b).trans (hL.2 b)

theorem w586498 {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : BddDegA e H) (he : e ≤ e') : BddDegA e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem w211533 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : w536890 e t) (he : e ≤ e') :
    w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb he, hz⟩

theorem w652693 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : w739731 e r t) (he : e ≤ e') : w739731 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem w040736 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : w440010 (Sum.elim c' x') (Sum.elim c x)) : w440010 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem w392457 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem valNonneg2 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end w424374

open w424374 in
theorem w785453 : w665151 := by
  intro hTU w437969 w531083 hEvalGtElim w743664 w497603 w617340 arithmeticAllDegreesForm hTB G G' hL w080602 w082438 w252588 hPW hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT isInt181 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', w065508, w029736, w712974, hSp, kAux⟩ := w252588 g σ ν F ρ S x v c hcard hρ hS hT isInt181
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (w211533 (w531083 G hG w080602 g σ ν F S X c' x' c x w712974 hSp hind)
      (w616064 hL (by norm_num) g))
  obtain ⟨v', hT', hv', hJA⟩ := w743664 G hG w080602 w082438 g σ ν ρ S X c' x' hcard hρ w712974 kAux
    (w437969 σ ν X.K F ρ x' x (w040736 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, evalEqPoly, x₀, e, hFG, w169984, w083319⟩ := w617340 hTU hTB σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, w614938, w956333, hrel⟩ :=
    arithmeticAllDegreesForm G hG w080602 hSR g σ ν S X c' x' v' w065508 K₀ ι evalEqPoly x₀ e hcard w029736 w712974 hv' hJA hFG w169984 w083319
  rcases hEvalGtElim G hG w080602 hPW g σ ν S X c' x' 𝒢 w712974 w614938 F c x hSp with hE | ⟨z, w893298, w100591, hzx⟩
  · exact .inr (.inl (w211533 hE (w616064 hL (by norm_num) g)))
  have hvalAux := w497603 hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => w893298 _ (w956333 s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast w616064 hL (by norm_num) g'
  refine .inr (.inr (w652693 (hrel F g' r hg' hr z x v c w893298 hzx w100591 hvalAux hV ?_ ?_)
    (w616064 hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (w392457 F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (valNonneg2 _)).trans (hc j)

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M62263 -/
/- ElimMatrix · 将线性方程组的矩阵消元写成大小受控的坐标关系。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open MvPolynomial
open Arithmetic.V Arithmetic.V.w618655 Arithmetic.V.w618655.Field
open Fintype (card)

namespace w377757

theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hNeA, ⟨hdegAux, hsum⟩, htRank⟩ := h
  exact ⟨H, hNeA, ⟨hdegAux.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, htRank⟩

theorem v190449 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem w261185 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := v190449 hG b
    have h' := v190449 hG (G b)
    have h'' := v190449 hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def w405778 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem w602308 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (hdetAux : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    v732650 ρ x (w405778 ρ x) := by
  refine ⟨h0, hdetAux, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdetAux)
  have hZAux : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun hZAux i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [w405778, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end w377757

open w377757 in
theorem w167595 : w903927 := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 hdetAux
  let E : w198150 := { K := X.K, τ := S.U ⊕ S.T, y := S.v456095 c' (x' ∘ .inl), indep := hS.indep }
  have hvAux := w602308 ρ x' h0 hdetAux
  obtain ⟨-, hq, hJA⟩ := hT g σ ν X.K ρ x' _ hcard hρ hvAux
  have hx : ∀ l, w854558 (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : w913216 (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨w405778 ρ x', hvAux, fun s l => ?_, fun I => ?_⟩
  · exact w968506 (hR _ (hq s l)) (w261185 hG g)
  · exact w968506 (hR _ (hJA I)) (w261185 hG g)

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M24542 -/
/- Restrict · 把坐标限制在它们生成的子域中，沿包含映射还原等式。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open MvPolynomial Module
open Arithmetic.V Arithmetic.V.w618655 Arithmetic.V.w618655.Field
open Fintype (card)

namespace w256736

variable {ι K : Type} [Field K] [CharZero K]

def restrictA (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem w424186 (w : ι → K) : algebraMap (gen w) K ∘ restrictA w = w := rfl

theorem w908455 (w : ι → K) : gen (restrictA w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem v685085 [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (restrictA w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact w908455 w

omit [CharZero K] in
theorem mvP7 {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end w256736

open w256736 in
theorem w965172 : w129259 := by
  intro hTU hTB σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := restrictA x'
  have hcomp : ι ∘ x₀ = x' := w424186 x'
  have htRank : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [mvP7, hcomp]
  have hzeroA : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [htRank, hzero', map_zero])
  have hdetAux : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [htRank]
  have w835209 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨evalEqPoly, hderAux⟩ := hTB σ ν (gen x') ρ x₀ (w908455 x') hzeroA hdetAux w835209
  have hvAux : (fun s l => ι (evalEqPoly s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := hderAux
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, htRank]
  refine ⟨gen x', inferInstance, inferInstance, ι, evalEqPoly.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, v685085 x', hcomp, fun I => ?_⟩
  rw [w693344, RingHom.map_det, w015344, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← hvAux]
  rfl

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M89437 -/
/- BGtHspec · 扩大尺寸参数，使指定坐标满足同一有效界。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open MvPolynomial Arithmetic.V Arithmetic.V.w618655 Arithmetic.V.w618655.Field

namespace w871561

theorem w424165 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem w496146 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => w424165 hG a) k _

theorem w586498 {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : BddDegA a P) : BddDegA b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem w211533 {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : w536890 a t) :
    w536890 b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, w586498 hab hb, he⟩

end w871561

open w871561 in
theorem w541138 : w249744 := by
  intro G hG bGt w652661 g σ ν _ _ _ _ S X c' x' 𝒢 hS w614938 F _ c x hspec
  let E : w198150 := { K := X.K, τ := S.U ⊕ S.T, y := S.v456095 c' (x' ∘ .inl), indep := hS.indep }
  have hPowBound_74 : G g ≤ G^[30] g := w496146 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have saturatedFam : E.FamA (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact w211533 hPowBound_74 (hS.size.1 j)
      · exact w211533 hPowBound_74 (hS.size.2.1 l)
  obtain ⟨h, hb, hNeA, hptAux⟩ := w652661 E (G^[30] g) _ (Sum.elim c' x') 𝒢 saturatedFam hS.top w614938
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, w854558 (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      w211533 (w424165 hG _) (saturatedFam.2.2 l)
    obtain ⟨H, hH0, w954584, w216419⟩ :=
      bGt.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb hNeA
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact w496146 hG (by norm_num) g
    refine ⟨H, hH0, w586498 h32 w954584, ?_⟩
    have hvAux := w216419 F (Sum.elim c x) hspec hz
    convert hvAux using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, w893298, hzw⟩ := hptAux F (Sum.elim c x) hspec hz
    exact ⟨z, w893298, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M96831 -/
/- HvTangent · 将点处的关系传给切向量，并核对代入所得线性条件。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open MvPolynomial Arithmetic.V Arithmetic.V.w618655

namespace w206751

theorem w557432 {K F : Type} [Field K] [Field F] (z : PtA K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [PtA.val, h]

theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval y p) = aeval (f ∘ y) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w958761 {K F ι : Type} [Field K] [Field F] (z : PtA K F) (x' : ι → K) (x : ι → F)
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (p : MvPolynomial ι ℤ) :
    aeval x' p ∈ z.A ∧ z.val (aeval x' p) = aeval x p := by
  set y : ι → z.A := fun l => ⟨x' l, (hx l).1⟩
  have hy : aeval x' p = ((aeval y p : z.A) : K) := by
    rw [← z.A.coe_subtype, mvP7]
    rfl
  have hφ : z.φ ∘ y = x := by
    funext l
    rw [← (hx l).2, w557432 z (hx l).1]
    rfl
  refine ⟨hy ▸ (aeval y p).2, ?_⟩
  rw [w557432 z (hy ▸ (aeval y p).2)]
  simp only [hy, Subtype.coe_eta, mvP7, hφ]

theorem w556165 {K F : Type} [Field K] [Field F] (z : PtA K F) (c : Prop) [Decidable c] :
    z.val (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs
  · rw [w557432 z z.A.one_mem]
    exact z.φ.map_one
  · rw [w557432 z z.A.zero_mem]
    exact z.φ.map_zero

end w206751

open w206751 in
theorem w025412 : w566937 := by
  intro hU σ ν K F _ _ _ _ _ _ ρ z x' v' x v hv' hvAux hx hA s l
  have hT : v732650 ρ x (fun s l => z.val (v' s l)) := by
    refine ⟨hvAux.1, hvAux.2.1, fun s t => ?_, fun s i => ?_⟩
    · simp only [hv'.2.2.1 s t, w556165]
    · have hm : ∀ l, v' s l * aeval x' (pderiv l (ρ i)) ∈ z.A := fun l =>
        z.A.mul_mem (hA s l) (w958761 z x' x hx _).1
      have hsum := hv'.2.2.2 s i
      have h0 : z.val (∑ l, v' s l * aeval x' (pderiv l (ρ i))) = 0 := by
        rw [hsum, w557432 z z.A.zero_mem]
        exact z.φ.map_zero
      rw [← h0, w557432 z (z.A.sum_mem fun l _ => hm l)]
      have hs : (⟨∑ l, v' s l * aeval x' (pderiv l (ρ i)), z.A.sum_mem fun l _ => hm l⟩ : z.A) =
          ∑ l, (⟨v' s l, hA s l⟩ : z.A) * ⟨_, (w958761 z x' x hx (pderiv l (ρ i))).1⟩ := by
        ext
        simp
      rw [hs, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← w557432 z (hA s l), ← w557432 z, (w958761 z x' x hx _).2]
  exact (congrFun (congrFun (hU σ ν F ρ x v _ hvAux hT) s) l).symm

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M37512 -/
/- HvSubEqZero · 用减法归零判别坐标相等，整理切向量的分量条件。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open MvPolynomial Arithmetic.V.w618655

namespace w456758

private theorem w951808 {σ ν F : Type} [Fintype σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (w : σ ⊕ ν → F)
    (hdetAux : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hl : ∀ t, w (.inl t) = 0) (hs : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) (j : ν) :
    w (.inr j) = 0 := by
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (w ∘ .inr) = 0 := by
    funext i
    have := hs i
    rw [Fintype.sum_sum_type] at this
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetAux hmul) j

end w456758

theorem w183879 : w475467 := by
  intro σ ν F _ _ _ _ _ ρ x v v' hvAux hv'
  funext s l
  rw [← sub_eq_zero]
  have hl : ∀ t, (v s - v' s) (.inl t) = 0 := fun t => by
    simp [Pi.sub_apply, hvAux.2.2.1 s t, hv'.2.2.1 s t]
  have hs : ∀ i, ∑ l, (v s - v' s) l * aeval x (pderiv l (ρ i)) = 0 := fun i => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hvAux.2.2.2 s i, hv'.2.2.2 s i, sub_zero]
  rcases l with t | j
  · exact hl t
  · exact w456758.w951808 ρ x _ hvAux.2.1 hl hs j

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M40388 -/
/- Matrix · 用矩阵表示多项式运算，借助有限展开控制系数。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

namespace w466299

def w573890 {R : Type} [Ring R] (q : Polynomial R) : Matrix (Fin q.natDegree) (Fin q.natDegree) R :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = q.natDegree then -q.coeff k else 0

theorem w027152 {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (q : Polynomial R) (hq : q.Monic)
    (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (w573890 q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree, φ (w573890 q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have hNeA : (i : ℕ) + 1 ≠ k := by omega
      simp only [w573890, hNeA, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [w573890]
    · intro k _ hk
      have hNeA : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [w573890, hNeA, hd]
    · simp

theorem w057229 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (u : ι → K)
    (hu : u ≠ 0) (μ : K) (hM : M.mulVec u = μ • u) : M.charpoly.eval μ = 0 := by
  rw [Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, hM]
  funext x
  simp [Matrix.scalar_apply]

theorem w996726 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := Arithmetic.submoduleMatrix.w930355.w187810 P Q
  have h' : Arithmetic.submoduleMatrix.w930355.w526300 P + Arithmetic.submoduleMatrix.w930355.w526300 Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold Arithmetic.submoduleMatrix.w930355.w526300
    omega
  exact h.trans h'

theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (Arithmetic.submoduleMatrix.w930355.w748342 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w231464 {σ : Type} (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) := by
  simp [BddDegA]

theorem w002415 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

theorem w650111 {σ : Type} {n : ℕ} (q : Polynomial (MvPolynomial σ ℤ)) (hq : ∀ k, BddDegA n (q.coeff k))
    (i k : Fin q.natDegree) : BddDegA n (w573890 q i k) := by
  unfold w573890
  split_ifs
  · exact w002415 n
  · refine ⟨by rw [totalDegree_neg]; exact (hq k).1, ?_⟩
    have h := Arithmetic.submoduleMatrix.w930355.w423254 (q.coeff k)
    unfold Arithmetic.submoduleMatrix.w930355.w526300 at h
    rw [h]
    exact (hq k).2
  · exact w231464 n

def w061629 {R ι κ : Type} [Semiring R] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι × κ) (ι × κ) R :=
  fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) + if p.1 = q.1 then B p.2 q.2 else 0

def w484982 {R ι κ : Type} [Semiring R] (A : Matrix ι ι R) (B : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  fun p q => A p.1 q.1 * B p.2 q.2

theorem w008471 {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (φ : R →+* K) (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((w061629 A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l + m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w061629, Fintype.sum_prod_type, map_add, add_mul,
    Finset.sum_add_distrib, apply_ite φ, map_zero, ite_mul, zero_mul, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e₁ : ∑ x, φ (A p.1 x) * (a x * b p.2) = (∑ x, φ (A p.1 x) * a x) * b p.2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e₂ : ∑ x, φ (B p.2 x) * (a p.1 * b x) = a p.1 * ∑ x, φ (B p.2 x) * b x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e₁, e₂, hA, hB]
  ring

theorem w965381 {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] (φ : R →+* K)
    (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((w484982 A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l * m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w484982, Fintype.sum_prod_type, map_mul,
    Pi.smul_apply, smul_eq_mul]
  have e : ∑ x : ι, ∑ y : κ, φ (A p.1 x) * φ (B p.2 y) * (a x * b y) =
      (∑ x : ι, φ (A p.1 x) * a x) * ∑ y : κ, φ (B p.2 y) * b y := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, hA, hB]
  ring

end w466299

theorem w486744 : w466299 := by
  intro τ K _ y n V W α β hV hW hVn w041106 hα hβ
  classical
  have hpos : ∀ q : Polynomial (MvPolynomial τ ℤ), q.Monic → ∀ x : K, q.eval₂ (aeval y).toRingHom x = 0 →
      0 < q.natDegree := by
    intro q hq x hx
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [Polynomial.eq_one_of_monic_natDegree_zero hq h0] at hx
  have hd₁ := hpos V hV α hα
  have hd₂ := hpos W hW β hβ
  have hn : 1 ≤ n := hd₁.trans_le hVn.1
  have hu : (fun p : Fin V.natDegree × Fin W.natDegree => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) ≠ 0 := by
    intro h
    have := congrFun h (⟨0, hd₁⟩, ⟨0, hd₂⟩)
    simp at this
  have h₁ : ∀ i, ∑ k, (aeval y).toRingHom (w466299.w573890 V i k) * α ^ (k : ℕ) = α * α ^ (i : ℕ) :=
    fun i => by rw [w466299.w027152 _ V hV α hα i, pow_succ']
  have h₂ : ∀ j, ∑ k, (aeval y).toRingHom (w466299.w573890 W j k) * β ^ (k : ℕ) = β * β ^ (j : ℕ) :=
    fun j => by rw [w466299.w027152 _ W hW β hβ j, pow_succ']
  have oneLeExpExp : ∀ (M : Matrix (Fin V.natDegree × Fin W.natDegree) (Fin V.natDegree × Fin W.natDegree)
      (MvPolynomial τ ℤ)) (μ : K),
      (M.map (aeval y).toRingHom).mulVec (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) =
        μ • (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) →
      (Matrix.reindex finProdFinEquiv finProdFinEquiv M).charpoly.eval₂ (aeval y).toRingHom μ = 0 := by
    intro M μ hM
    rw [Matrix.charpoly_reindex, ← Polynomial.eval_map, ← Matrix.charpoly_map]
    exact w466299.w057229 _ _ hu μ hM
  have hC₁ := w466299.w650111 V hVn.2
  have hC₂ := w466299.w650111 W w041106.2
  have hz := w466299.w231464 (σ := τ) n
  refine ⟨V.natDegree * W.natDegree,
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (w466299.w061629 (w466299.w573890 V) (w466299.w573890 W)),
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (w466299.w484982 (w466299.w573890 V) (w466299.w573890 W)),
    ?_, fun i j => ⟨?_, ?_⟩,
    oneLeExpExp _ _ (w466299.w008471 _ _ _ _ _ α β h₁ h₂),
    oneLeExpExp _ _ (w466299.w965381 _ _ _ _ _ α β h₁ h₂)⟩
  · rw [pow_two]
    exact Nat.mul_le_mul hVn.1 w041106.1
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w466299.w061629]
    refine w466299.w586498 (g := n + 1) (by omega) (w466299.w996726 ?_ ?_)
    · split_ifs
      · exact hC₁ _ _
      · exact hz
    · split_ifs
      · exact hC₂ _ _
      · exact hz
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w466299.w484982]
    rw [two_mul]
    exact w466299.w248387 (hC₁ _ _) (hC₂ _ _)

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M46180 -/
/- OptionEquivLeftHPdef · 用带附加元素的指标集分离主变量，比较重编号前后的代数关系。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.CardAbs
open MvPolynomial

private theorem w814784 {σ : Type} {e e' : ℕ} (h : e ≤ e') {P : MvPolynomial σ ℤ} (hP : BddDegA e P) :
    BddDegA e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w002415 {σ : Type} (e : ℕ) : BddDegA e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := Arithmetic.submoduleMatrix.w930355.w775602 (σ := σ)
  unfold Arithmetic.submoduleMatrix.w930355.w526300 at h
  rw [h]
  exact Nat.one_le_two_pow

private theorem w248387 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA e P)
    (hQ : BddDegA e' Q) : BddDegA (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := Arithmetic.submoduleMatrix.w930355.w748342 P Q
  unfold Arithmetic.submoduleMatrix.w930355.w526300 at h
  exact h.trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 e e').symm)

private theorem w266155 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA e P) (k : ℕ) :
    BddDegA (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := Arithmetic.submoduleMatrix.w930355.w473754 P k
  unfold Arithmetic.submoduleMatrix.w930355.w526300 at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem w284832 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : BddDegA g H) (k : ℕ) : BddDegA g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem w468602 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

private theorem w847821 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem w124967 : w774416 := by
  intro E g a ⟨H, hH0, w954584, w627908⟩
  set P := optionEquivLeft ℤ E.τ H with hPdef
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ E.τ).injective).2 hH0
  have hPa : P.eval₂ (aeval E.y).toRingHom a = 0 := by
    rw [hPdef, w468602]
    exact w627908
  have hdegAux : P.natDegree ≤ g := by
    rw [hPdef, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans w954584.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at hPa
    refine w847821 E.indep (fun hc => hP0 ?_) hPa
    rw [hC, hc, map_zero]
  have hc0 : aeval E.y P.leadingCoeff ≠ 0 :=
    w847821 E.indep (Polynomial.leadingCoeff_ne_zero.2 hP0)
  refine ⟨P.leadingCoeff, P.integralNormalization, w284832 w954584 _, hc0,
    Polynomial.monic_integralNormalization hP0, ⟨?_, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_integralNormalization]
    exact hdegAux.trans (Nat.le_mul_self g)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact w002415 _
    · have h := w248387 (w284832 w954584 k)
        (w266155 (w284832 w954584 P.natDegree) (P.natDegree - 1 - k))
      refine w814784 ?_ h
      have ht : (P.natDegree - 1 - k) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - k) * g = ((P.natDegree - 1 - k) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  · have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd (aeval E.y).toRingHom a
    rw [hPa, mul_zero] at h
    exact h

end Arithmetic.V.w618655.CardAbs
end
end

/- P.M22413 -/
/- HGGPowLePowRight · 将前面的幂界代入大小估计的基础规则。 -/
section
namespace Arithmetic.V.w618655.CardAbs

theorem w399050 : w567249 :=
  w329055 w374720 w124967 w627986 w486744 w979415

end Arithmetic.V.w618655.CardAbs
end

/- P.M86053 -/
/- MvPolynomial · 对截断 Witt 坐标逐项赋权，按单项式支集估计代入值。 -/
section
noncomputable section
namespace Arithmetic.V.v621234.w731818
open APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier)

section weights

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2

theorem finsuppEq_19 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem w415493 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    0 ≤ Finsupp.weight (w724118 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [w724118, nsmul_eq_mul]; positivity

theorem w092448 {ι : Type} {dep : ι → ℕ} {a : ProjH dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (w724118 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hvAux := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • w724118 p w := fun w _ => by
    simp only [w724118, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [w724118, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvAux
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem w615456 {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (w724118 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [idlEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, natBd, w724118, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem w463160 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : idlEqP p 1 a ≤ c) : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := w615456 (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (w724118 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem w601685 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1)) : idlEqP p 1 a ≤ c := by
  have h1 := w615456 (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (w724118 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem w420796 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : MatCoeffCarrier K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WVD.mvP14 K (w724118 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ smDep p _ K 1 c :=
  depIffSupp.2 fun a ha => w601685 hn ((WVD.mvPIffSupp.1 hf a ha).trans hx)

end weights

section w739323
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def w739323 : WVD.MulSubgroups (MvPolynomial σ (MvPolynomial τ K)) := {
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WVD.mvP14 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _, add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WVD.mvP14 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WVD.mvP14 K wz).mul (hf c.1) (hg c.2) }

variable {K wz ws}

theorem w405972 : Monotone (w739323 K wz ws).F := by
  intro x y hxy f hf b
  exact WVD.monotoneMvP wz (sub_le_sub_right hxy _) (hf b)

theorem w890533 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WVD.mvP14 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (w739323 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem w300543 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (w739323 K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WVD.mvP14 K wz).one
  · exact zero_mem _

end w739323

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w850502 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : psIdl K dep) : ev K dep (Pt.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := sfE (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem w122161 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : ProjH dep) :
    ev K dep (aevalId p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := depEqQ (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem dep17 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : psIdl K dep) (I : ProjH dep) :
    (ev K dep (Pt.map (C : B →+* psIdl B dep) x + aevalId p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [eval10 (Pt.map C x) (aevalId p dep B) R (s := insert I (isRelBind p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [w850502, w122161, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJA
    rw [w850502, w122161, coeff_C_mul, coeff_monomial, if_neg hJA, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem univGt {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WVD.MulSubgroups (psIdl R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : inrE dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WVD.AnalyticAtH Φ γ m (aevalId p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aevalId p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aevalId p dep R l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _

theorem depMemFinsupp {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ γ (n - 1) (z l))
    (a : ProjH fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (w724118 p) a) := by
  unfold ev
  refine Φ.mvPLeSupp hm hK (fun v => γ * w724118 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppEq_19]

end taylor

end Arithmetic.V.v621234.w731818
end
end

/- P.M97636 -/
/- PolynomialMvPolynomial · 以代数整数及其整多项式构造坐标表达式，为限制标量作准备。 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w962366
open NumberField Module Polynomial

variable {F : Type} [Field F] [NumberField F]

def w478021 (f : ℤ[X]) (θ : 𝓞 F) (a : ℕ) : 𝓞 F :=
  ∑ i ∈ Finset.range (f.natDegree - a), f.coeff (a + 1 + i) • θ ^ i

theorem w111853 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : a < f.natDegree) :
    w478021 f θ a = w478021 f θ (a + 1) * θ + (f.coeff (a + 1) : 𝓞 F) := by
  unfold w478021
  have e : f.natDegree - a = (f.natDegree - (a + 1)) + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show a + 1 + (i + 1) = a + 1 + 1 + i by ring, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    ring
  · simp [zsmul_eq_mul]

theorem w996643 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : f.natDegree ≤ a) :
    w478021 f θ a = 0 := by
  simp [w478021, Nat.sub_eq_zero_of_le ha]

theorem w204273 {θ : 𝓞 F} {f : ℤ[X]} (hf : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ)) (a : ℕ) :
    (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (w478021 f θ a) := by
  have hint : IsIntegral ℚ (θ : F) := IsIntegral.of_finite ℚ _
  have hdegAux : (minpolyDiv ℚ (θ : F)).natDegree + 1 = f.natDegree := by
    rw [natDegree_minpolyDiv_succ hint, hf, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have top : ∀ a, f.natDegree ≤ a →
      (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (w478021 f θ a) := by
    intro a ha
    rw [w996643 f θ ha, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have step : ∀ k a, a + k = f.natDegree →
      (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (w478021 f θ a) := by
    intro k
    induction k with
    | zero => intro a ha; exact top a (by omega)
    | succ k ih =>
      intro a ha
      rw [coeff_minpolyDiv, ih (a + 1) (by omega), w111853 f θ (by omega : a < f.natDegree), hf,
        coeff_map]
      simp only [map_add, map_mul, map_intCast, eq_intCast, RingOfIntegers.coe_eq_algebraMap]
      ring
  rcases le_or_gt f.natDegree a with ha | ha
  · exact top a ha
  · exact step (f.natDegree - a) a (by omega)

theorem w367354 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumFieldPolyRankNullData F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (l : μ × Fin d → ℤ)
    (h : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0) :
    ∑ i, (∑ a : Fin d, l (i, a) • w478021 f θ a) * y i = 0 ∧
      (l ≠ 0 → (fun i => ∑ a : Fin d, l (i, a) • w478021 f θ a) ≠ 0) := by
  classical
  have hdpImpl : 0 < d := hT.rank ▸ Module.finrank_pos
  have hind := NormMulLeNormSumLeTheory.linearIndependentGtPow_4 d θ hT.indep
  have oneLeExpExp : aeval (θ : F) f = 0 := by rw [← NormMulLeNormSumLeTheory.polynomialEq_6, hT.root]; rfl
  have hminAux : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ) :=
    NormMulLeNormSumLeTheory.minpolyEqAeval d (θ : F) hind f hT.monic hT.hNatDegreeEqD oneLeExpExp
  set pb := NormMulLeNormSumLeTheory.powerBasisAux_2 d (θ : F) hind hT.rank hdpImpl with hpb
  let b : Basis (Fin d) ℚ F := pb.basis
  have hb : ∀ a, b a = algebraMap (𝓞 F) F θ ^ (a : ℕ) :=
    NormMulLeNormSumLeTheory.powerBasisEqPow_2 d (θ : F) hind hT.rank hdpImpl
  set δ : F := aeval (θ : F) (derivative (minpoly ℚ (θ : F))) with hδ
  have hValueNonneg : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ (θ : F)).aeval_derivative_ne_zero (minpoly.aeval ℚ _)
  have hτ : ∀ a, δ * b.traceDual a = algebraMap (𝓞 F) F (w478021 f θ a) := by
    intro a
    have e : b.traceDual a = (minpolyDiv ℚ (θ : F)).coeff a / δ := Module.Basis.traceDual_powerBasis_eq pb a
    rw [e, w204273 hminAux]
    field_simp
  have w430188 : ∀ x a, b.repr x a = Algebra.trace ℚ F (x * b.traceDual a) := by
    intro x a
    have e := Module.Basis.traceDual_repr_apply (b.traceDual) x a
    rw [Module.Basis.traceDual_traceDual] at e
    rw [e, Algebra.traceForm_apply]
  have w074095 : (Δ : F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have hcoAux : ∀ (x : 𝓞 F) a, b.repr (algebraMap (𝓞 F) F x) a = (co x a : ℚ) / Δ := by
    intro x a
    have hc : (Δ : F) * algebraMap (𝓞 F) F x = ∑ a : Fin d, (co x a : F) * algebraMap (𝓞 F) F θ ^ (a : ℕ) := by
      have e := congrArg (algebraMap (𝓞 F) F) (hT.coord x)
      simpa [map_sum, zsmul_eq_mul] using e
    have e : algebraMap (𝓞 F) F x = ∑ a : Fin d, ((co x a : ℚ) / Δ) • b a := by
      simp only [hb, Rat.smul_def, Rat.cast_div, Rat.cast_intCast]
      rw [← mul_right_inj' w074095, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      field_simp
    rw [e, b.repr_sum_self]
  set c : μ → F := fun i => ∑ a : Fin d, (l (i, a) : ℚ) • b.traceDual a with hc
  have hz : ∑ i, c i * algebraMap (𝓞 F) F (y i) = 0 := by
    apply (traceForm_nondegenerate ℚ F).1 _
    intro x
    rw [Algebra.traceForm_apply, ← b.sum_repr x, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [mul_smul_comm, map_smul, hb]
    have key : Algebra.trace ℚ F ((∑ i, c i * algebraMap (𝓞 F) F (y i)) * algebraMap (𝓞 F) F θ ^ (j : ℕ)) =
        (∑ p : μ × Fin d, (l p : ℚ) * (co (θ ^ (j : ℕ) * y p.1) p.2 : ℚ)) / Δ := by
      rw [Finset.sum_mul, map_sum, Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_div, hc]
      simp only [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e : (l (i, a) : ℚ) • b.traceDual a * algebraMap (𝓞 F) F (y i) * algebraMap (𝓞 F) F θ ^ (j : ℕ) =
          (l (i, a) : ℚ) • (algebraMap (𝓞 F) F (θ ^ (j : ℕ) * y i) * b.traceDual a) := by
        rw [smul_mul_assoc, smul_mul_assoc, map_mul, map_pow]
        ring_nf
      rw [e, map_smul, ← w430188, hcoAux, smul_eq_mul]
      ring
    have h0 : (∑ p : μ × Fin d, (l p : ℚ) * (co (θ ^ (j : ℕ) * y p.1) p.2 : ℚ)) = 0 := by
      exact_mod_cast h j
    rw [key, h0, zero_div, smul_zero]
  have hcast : ∀ i, algebraMap (𝓞 F) F (∑ a : Fin d, l (i, a) • w478021 f θ a) = δ * c i := by
    intro i
    rw [hc, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_zsmul, mul_smul_comm, hτ, Int.cast_smul_eq_zsmul]
  refine ⟨?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    rw [map_sum, map_zero]
    simp only [map_mul, hcast]
    rw [← mul_zero δ, ← hz, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · intro hl hc0
    apply hl
    funext p
    obtain ⟨i, a⟩ := p
    have hci : c i = 0 := by
      have e := congrArg (fun g => algebraMap (𝓞 F) F (g i)) hc0
      simp only [Pi.zero_apply, map_zero] at e
      rw [hcast] at e
      exact (mul_eq_zero.mp e).resolve_left hValueNonneg
    have hli := (Fintype.linearIndependent_iff.mp b.traceDual.linearIndependent) (fun a => (l (i, a) : ℚ)) hci a
    exact_mod_cast hli

end Arithmetic.V.v801307.w962366
end
end

/- P.M21760 -/
/- PushNegProper · 反设高度估计失效，展开量词得到矛盾所需的见证。 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD

theorem w157647 : w311242 := by
  classical
  intro P m k N f hf C
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨j₀, hMulLeAdd⟩ := P.proper
  obtain ⟨Lr, hLr⟩ := w703703 C.r
  obtain ⟨IsOpenIsConnected, hLc⟩ := w703703 fun q : Fin C.msLeVolume × Fin N × Fin C.algMapIff => C.c q.1 q.2.1 q.2.2
  let e := (Fintype.equivFin
    {q : Fin C.msLeVolume × Fin C.algMapIff × Fin m // P.w965591 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.msLeVolume × Fin C.algMapIff × Fin m) ⊕ (Fin C.msLeVolume × Fin C.algMapIff × Fin m)) ⊕
      ((Fin C.msLeVolume × Fin C.algMapIff × Fin m × Fin P.n) ⊕ (Fin C.msLeVolume × Fin C.algMapIff × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.w965591 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.w965591 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.msLeVolume * C.algMapIff * Lr * IsOpenIsConnected + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => (C.unit _ _ _ i).1,
    fun a => (e a).2, ?_⟩
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have hJA : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.w965591 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (v122144 z (hf i₀) hfi hi₀).2
  choose tFA w020604 constantH hbF huF using fun w : FinitePlace F =>
    w792380 P C z hx hxi hf hJA hu hui hy (R := C.den * (C.msLeVolume * C.algMapIff * Lr * IsOpenIsConnected + 1))
      (Dvd.intro _ rfl) w
  choose w204303 aI w249795 w577920 using fun w : InfinitePlace F =>
    w181948 P C z hx hxi hf hJA hy (R := C.den * (C.msLeVolume * C.algMapIff * Lr * IsOpenIsConnected + 1)) w
      (fun t ξ hξ => hLr t F w ξ hξ) (fun t i a ξ hξ => hLc (t, i, a) F w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (v122144 z (hJA _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (v122144 z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(w204303 w, aI w, l), w249795 w l⟩, fun l w => e.symm ⟨(tFA w, w020604 w, l), constantH w l⟩, ?_, ?_, ?_⟩
  · rw [← (w921950 z P.x hx (P.g j₀)).2]
    exact (v122144 z (w921950 z P.x hx (P.g j₀)).1 hgi hMulLeAdd).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using w577920 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M68421 -/
/- NilradicalMemNilradical · 检查幂零元与理想运算的相容性，将 Witt 展开的误差纳入子模。 -/
section
noncomputable section
namespace Arithmetic.V.v621234.w170170
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.v756704
open Arithmetic.submoduleMatrix.Core (BinGauss w647678)
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier v483322)

section w270899
variable {p : ℕ} [Fact p.Prime]

def w852681 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (m : ℕ) : WVD.MulSubgroups (WittVector p S) where
  F γ := { carrier := {a | WVD.AnalyticAtH Φ γ m a}
           zero_mem' := WVD.AnalyticAtH.aevalIff, add_mem' := fun ha hb => WVD.AnalyticAtH.add ha hb
           neg_mem' := fun ha => WVD.AnalyticAtH.exAlgClos ha }
  one := WVD.AnalyticAtH.ackMem
  mul := fun ha hb => WVD.AnalyticAtH.mul ha hb

theorem w258332 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (w852681 (p := p) Φ m).F := fun _ _ h _ ha => WVD.AnalyticAtH.mono hΦ ha h

end w270899

def w739323 {σ A : Type} [CommRing A] (𝔉 : WVD.MulSubgroups A) (w : σ → ℕ) (k : ℤ) : WVD.MulSubgroups (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp, add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring

theorem w405972 {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A} (w846735 : Monotone 𝔉.F) (w : σ → ℕ) (k : ℤ) :
    Monotone (w739323 𝔉 w k).F := fun _ _ h _ hP a => w846735 (by linarith) (hP a)

def w507173 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem w334239 (𝔉 : WVD.MulSubgroups B) (w846735 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [w021680, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hvAux : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WVD.MulSubgroups.inlMemInr 𝔉 fun i _ => by simpa using WVD.MulSubgroups.pow 𝔉 (hvAux i) (a i)
  have h2 := 𝔉.mul (WVD.MulSubgroups.natAbsMvP 𝔉 (Q.coeff a)) h1
  refine w846735 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem w064470 (𝔉 : WVD.MulSubgroups B) (w846735 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x Θ a ∈ 𝔉.F (w507173 a) := by
  rw [w930919, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (w334239 𝔉 w846735 hc hx (a.coeff k)) (by simpa using WVD.MulSubgroups.pow 𝔉 hΘ k)
  refine w846735 ?_ h
  have : (a.coeff k).totalDegree + k ≤ w507173 a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this

variable {B' : Type} [CommRing B']

theorem w377777 (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (w021680 c x Q) = w021680 (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by cases i <;> rfl
  rw [this]; rfl

theorem w417466 (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (w930919 c x Θ a) = w930919 (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [w930919, Polynomial.hom_eval₂, w930919]
  congr 1
  exact RingHom.ext fun Q => w377777 g c x Q

theorem w339912 (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ carrierA : B} (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - carrierA ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : w930919 c x Θ a - w930919 c x' carrierA a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, w417466, w417466, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℕ := p ^ v.1.2

theorem sumEqFinsupp {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : ProjH fun _ : κ => n) :
    ∑ k, domDeg p J k = Finsupp.weight (w724118 p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb => simp only [domDeg, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [domDeg, w724118, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w615456 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : ProjH fun _ : ι => n) :
    idlEqP p 1 J * (p : ℝ) ^ n = (Finsupp.weight (w724118 p) J : ℝ) * p := by
  have h := finsuppEqPow (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [valLtOne2]
  have h2 : dep3 p n (Finset.univ : Finset ι) = (w724118 p : inrE (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [dep3, w724118]
  rw [h1, h2] at h
  linarith

end Weights

section Ideals

def w844393 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) := {
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp, add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp)) }

variable {ν κ A : Type} [CommRing A] [Fintype ν]

theorem w888958 (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ w844393 ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha

theorem w060716 (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ w844393 ν κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

theorem w409913 {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : w021680 c x Q - w021680 c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, w377777, w377777, h1]

theorem w870448 {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x (Θ + X (.inl u)) a - w930919 c x Θ a - w930919 c x Θ (Polynomial.derivative a) * X (.inl u) ∈
      w844393 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (w844393 ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact w060716 u
  rw [map_sub, map_sub, map_mul, w417466, w417466, w417466, map_add]
  simp only [w930919, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

def w087034 {R : Type} [CommRing R] (𝔉 : WVD.MulSubgroups R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R := {
  carrier := 𝔉.F x
  zero_mem' := zero_mem _, add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha }

end Ideals

section w567799
variable {σ A : Type} [CommRing A] {𝔉 : WVD.MulSubgroups A}

theorem w024321 (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (w739323 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem w890533 (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (w739323 𝔉 w k).F x := by
  rw [w024321]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem w300543 (w846735 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (w739323 𝔉 w k).F 0 := by
  rw [w024321]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact w846735 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end w567799

section w161533
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)

def w152042 : ℕ :=
  max (1 + max (w507173 𝓜.W) (w507173 (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def w257417 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => w507173 (𝓜.el f)) + 2 + 2 * w152042 𝓜

variable {S : Type} [CommRing S]

def w146661 (c : γ → S) (T : Fin s → S) (Θ w341183 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C w341183 * (w930919 (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    w930919 (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - w930919 (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def w611731 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (w021680 (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - w021680 (C ∘ c) (C ∘ T) 𝓜.dl) * (C vb + X (.inl ()))

def stabRenaming (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (w930919 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - w930919 c T Θ (𝓜.el f) * vb)

theorem w706544 (c : γ → S) (T : Fin s → S) (Θ w341183 : S) :
    w146661 𝓜 c T Θ w341183 ∈ w844393 Unit (Fin s) S := by
  have h1 := w339912 (w844393 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (carrierA := C Θ + X (.inl ()))
    (fun i => by simpa using w888958 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := w870448 (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C w341183) (add_mem h1 h2)
  rw [w146661]
  convert this using 2
  ring

theorem w492902 (c : γ → S) (T : Fin s → S) (vb : S) :
    w611731 𝓜 c T vb ∈ w844393 Unit (Fin s) S := by
  have h := w409913 (w844393 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using w888958 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section w767491
variable (𝔉 : WVD.MulSubgroups S) (w846735 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include w846735 hc hT

theorem w850074 {Θ w341183 : S} (hΘ : Θ ∈ 𝔉.F 1) (w806057 : w341183 ∈ 𝔉.F 1) :
    w146661 𝓜 c T Θ w341183 ∈ (w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (w152042 𝓜) := by
  set 𝔊 := w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := w405972 w846735 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (w300543 w846735 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => w890533 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := w064470 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := w064470 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (w064470 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (w300543 w846735 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (w507173 𝓜.W : ℤ) (w507173 (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (w507173 𝓜.W : ℤ) (w507173 (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC w806057)) h4
  rw [w146661]
  refine hm ?_ h5
  simp only [w152042]; push_cast; omega

theorem w602805 {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    w611731 𝓜 c T vb ∈ (w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (w152042 𝓜) := by
  set 𝔊 := w739323 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := w405972 w846735 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (w300543 w846735 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 := fun h => w890533 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := w334239 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := w334239 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [w611731]
  refine hm ?_ h5
  simp only [w152042]; push_cast; omega

theorem w803711 {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1)
    (hvAux : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (existsCongr : η' ∈ 𝔉.F 0) (f : Φ) :
    stabRenaming 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (w507173 (𝓜.el f) + 1)) := by
  have h1 := w064470 𝔉 w846735 hc (fun i => add_mem (hT i) (w846735 zero_le_one (hε i)))
    (add_mem hΘ (w846735 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (w846735 zero_le_one existsCongr))
  have h3 := 𝔉.mul (w064470 𝔉 w846735 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hvAux _) (sub_mem h2 h3)

end w767491

theorem w142212 (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (existsCongr : η' ∈ I) (f : Φ) : stabRenaming 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := w339912 I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (carrierA := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : stabRenaming 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) * ((w930919 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      w930919 c T Θ (𝓜.el f)) * (vb + η') + w930919 c T Θ (𝓜.el f) * η') := by rw [stabRenaming]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ existsCongr))

variable {S' : Type} [CommRing S']

theorem w594404 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S)
    (f : Φ) : g (stabRenaming 𝓜 c T Θ vb v ε η η' f) =
      stabRenaming 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [stabRenaming, map_mul, map_sub, map_add, w417466, Function.comp_def]

theorem w681130 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (Θ w341183 : S) :
    eval₂Hom g y (w146661 𝓜 c T Θ w341183) = -g w341183 * (w930919 (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - w930919 (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      w930919 (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [w146661, map_mul, map_neg, map_sub, map_add, w417466, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']

theorem w120290 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S) (vb : S) :
    eval₂Hom g y (w611731 𝓜 c T vb) = -g vb * (w021680 (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      w021680 (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [w611731, map_mul, map_neg, map_sub, map_add, w377777, Function.comp_def, eval₂Hom_C,
    eval₂Hom_X']

end w161533

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)

theorem w572502 {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    w647678 (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WVD.wittIffCoeff]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem w123400 (lift : w567295) {A : Type} [CommRing A] [CharP A p] (m : ℕ) {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : w884527 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * w021680 c T 𝓜.dl = 1)
    (he : v e * w930919 c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (w277446 : ∀ i, IsNilpotent ((ε i).coeff 0)) (isNilpotentCoeff_2 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1) (-v e * (w930919 c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - w930919 c T Θ 𝓜.W - w930919 c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (existsCongr : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (w021680 c (fun i => T i + ε i) 𝓜.dl - w021680 c T 𝓜.dl) * (v b + η'))) :
    ∃ (carrierA : WittVector p A) (v' : Φ → WittVector p A), w884527 𝓜 c (T + ε) carrierA v' ∧
      ∀ f, w647678 (m + 1) (v' f) (v f * (1 + stabRenaming 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (w277446 i)
  have w423507 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 isNilpotentCoeff_2
  have w487927 : IsUnit (WittVector.constantCoeff (w021680 c x 𝓜.dl)) := by
    have h := w409913 (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← w377777, ← w377777] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : w647678 (m + 1) ((Polynomial.C (w021680 c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [w572502]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at existsCongr
    linear_combination (tr (w021680 c T 𝓜.dl)) * existsCongr +
      (1 - (tr (w021680 c x 𝓜.dl) - tr (w021680 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hValEqOne : IsUnit (((Polynomial.derivative (Polynomial.C (w021680 c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero, Polynomial.eval_C]
    exact w487927
  obtain ⟨d, hd, w644369⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD hValEqOne
  have hd1Aux : w021680 c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : w647678 (m + 1) ((𝓜.W.map (w021680 c x)).eval (Θ + η)) 0 := by
    rw [w572502, Polynomial.eval_map, map_zero]
    change tr (w930919 c x (Θ + η) 𝓜.W) = 0
    have hPolyGtMap := congrArg tr hP.2.1
    have heAux := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hPolyGtMap heAux
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (w930919 c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (w930919 c x (Θ + η) 𝓜.W)) * heAux +
      (tr (v e) * tr (w930919 c T Θ (Polynomial.derivative 𝓜.W))) * hPolyGtMap +
      (tr (w930919 c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * heAux
  have w527015 : IsUnit (((Polynomial.derivative (𝓜.W.map (w021680 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (w930919 c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := w339912 (nilradical A) (WittVector.constantCoeff ∘ c) (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 w423507 (Polynomial.derivative 𝓜.W)
    rw [← w417466, ← w417466] at h
    have hu : IsUnit (w930919 c T Θ (Polynomial.derivative 𝓜.W)) := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨carrierA, hCarrierBd, w290945⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW w527015
  rw [Polynomial.eval_map] at hCarrierBd
  refine ⟨carrierA, fun f => d * w930919 c x carrierA (𝓜.el f), ⟨IsUnit.of_mul_eq_one d hd1Aux, hCarrierBd, fun f => ?_⟩, fun f => ?_⟩
  · change w021680 c x 𝓜.dl * (d * w930919 c x carrierA (𝓜.el f)) = w930919 c x carrierA (𝓜.el f)
    rw [← mul_assoc, hd1Aux, one_mul]
  · rw [w572502] at w644369 w290945 ⊢
    have w298783 : tr (w930919 c x carrierA (𝓜.el f)) = tr (w930919 c x (Θ + η) (𝓜.el f)) := by
      rw [w417466, w417466, w290945]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, w644369, w298783]
    simp only [stabRenaming, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (w930919 c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (w930919 c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def w092275 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WVD.MulSubgroups (psIdl S fun _ : κ => n) :=
  WVD.mvP14 S fun v => -(w724118 p v : ℤ)

theorem w235771 {S κ : Type} [CommRing S] {n : ℕ} (P : psIdl S fun _ : κ => n) : P ∈ (w092275 p S κ n).F 0 := by
  have := (WVD.mvPolyIff_3 (R := S) (w := w724118 p) (s := 0) (P := P)).2 fun a _ => Nat.zero_le _
  simpa [w092275] using this

theorem w574279 {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : psIdl S fun _ : κ => m + 1} (h : P ∈ smDep3 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (w092275 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WVD.SuppFinsupp (w724118 p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ idlEqP p 1 a := ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := w615456 (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (w724118 p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WVD.mvPolyIff_3 (R := S) (w := w724118 p) (s := p ^ j)).2 hw
  simpa [w092275] using this

theorem w345947 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (aevalId p (fun _ : κ => m + 1) S i).coeff j ∈ (w092275 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aevalId, hj]
  rw [h]
  have := WVD.mvPMem2 (R := S) (fun v : inrE (fun _ : κ => m + 1) => -(w724118 p v : ℤ)) ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [w724118, w092275] using this

theorem w078448 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map (eval₂Hom g fun x : inrE (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (aevalId p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WVD.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (aevalId p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [aevalId, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem w547684 {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ] [DecidableEq κ]
    {m t : ℕ} (ε : Pt p κ A) (hε : ∀ J : ProjH fun _ : κ => m + 1, (t : ℝ) ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : inrE (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hdegAux : (t : ℝ) ≤ idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := w615456 (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (w724118 p) (Finsupp.single x (t * p ^ (m + 1))) = t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [w724118, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have w714195 : idlEqP p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [w714195]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ hdegAux
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end Arithmetic.V.v621234.w170170
end
end

/- P.M19180 -/
/- ElimInr · 沿环同态比较坐标，再对直和的两组变量作消元。 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF APF.PPM.WCP Polynomial

variable {γ ι : Type}

theorem w629416 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (w021680 c x) = w021680 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [w021680]) fun i => by cases i <;> simp [w021680]

theorem w807605 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : w094771 I c) : w094771 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem w990404 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (w021680 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → psIdl K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* psIdl K fun _ : ι => n := w021680 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : psIdl K (fun _ : ι => n) →ₐ[K] Polynomial (psIdl K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w021680]) fun i => ?_
    rcases i with g | l
    · simp [h, w021680, φ]
    · have hNeA : (⟨(e l, 0), hn⟩ : inrE fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : inrE fun _ : ι => n => w.1.1) h')
      simp only [h, w021680, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hNeA)
  have hQ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hNeA : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have htRank : (ev K (fun _ : ι => n) x : psIdl K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (w021680 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w021680]) fun i => ?_
      rcases i with g | l
      · simp [h, w021680, ev]
      · simp only [h, w021680, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← htRank]
  exact (map_ne_zero_iff _ hx).2 hNeA

def w665753 {ζ : Type} (n : ℕ) (v : inrE fun _ : ζ => n) : inrE fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem w758244 {ζ : Type} (n : ℕ) : Function.Injective (w665753 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [w665753, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem w859594 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 k) : MvPolynomial.rename (w665753 n) R ∈ smDep p _ K 1 k := by
  classical
  refine depIffSupp.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (w758244 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (depIffSupp.1 hR a ha)
  rw [idlEqP, idlEqP, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (w758244 n)]
  rfl

theorem w267614 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem w400562 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ^ p ^ (n - 1) ∈ smDep p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ∈ smDep p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine depIffSupp.2 fun a ha => le_of_eq ?_
    rw [depIffSupp2.1 (SuppWt.depMembership_12 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [natBd]
  have := powDep h1 (p ^ (n - 1))
  rwa [w267614 p hn] at this

theorem w296520 (bGt : w800262) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ w714333 p K n x a) (m : ℕ) : s ^ m ∈ w714333 p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := bGt p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem w058872 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hZImpl : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hZImpl j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem w422277 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (expBd ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (expBd ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (expBd ε i) = _
    rw [expBd, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem w082404 : w969188 := by
  intro bGt trace expansion w759709 specIdentity N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine specIdentity γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β w048350 c' hinj hD w051239 hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) Ω).injective p
  have hunit : IsUnit (w021680 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨w522971, w047762, w398161⟩ := hf f
  obtain ⟨w996509, w800151, w822346, w486499⟩ := w398161 w048350 w051239
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := w021680 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = w021680 (cc ∘ c') (cc ∘ x') := w629416 cc c' x'
  have hc0 : w094771 I (cc ∘ c') :=
    w807605 (cc.comp (WittVector.map (algebraMap (ResGeo.PFC p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have w289050 : w021680 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 w289050 h.1 h.2
  obtain ⟨w743383, w981598, w344578⟩ := w759709 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegAux : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => w743383 (finCongr hdegAux.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    w981598.trans (Fintype.prod_equiv (finCongr hdegAux) _ _ fun i => rfl)
  have w843437 : Function.Injective fun i => cc (Θ i) := w344578.comp (finCongr hdegAux.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have w074644 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResGeo.PFC p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact w990404 p (ResGeo.PFC p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero w074644 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefA, hexpAux⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have w637905 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact w843437 (sub_right_inj.1 this)
  have hwt : ∀ i, (expBd ε i).coeff 0 ≠ 0 := w422277 p ε hε0 w637905
  rw [hW] at w996509 w800151 w822346
  have w450255 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = w048350 (.inl j) := fun j =>
    (hcoefA j j.2).trans (w996509 j).symm
  have hDx : (w021680 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, aevalCoeff_5, hR⟩ := fibre Ω x' hDx
  set w385141 := hValEqOne.unit with hDv
  set w652948 := w522971.unit with w932615
  have w297402 : (w385141 : WittVector p Ω) = χ 𝒜.D := hValEqOne.unit_spec
  have w632727 : (w652948 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := w522971.unit_spec
  set EvalElimCondition : Fin 𝒜.W.natDegree → Pt p ζ Ω := fun i w => ↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with w020373
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑w652948⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (EvalElimCondition i) with w548958
  have oneLeExpExp : ∀ i, w930919 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [w930919, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have w222497 : ∀ i w, χ 𝒜.D * EvalElimCondition i w = w930919 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← w297402, w020373]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have w211779 : ∀ i, χ 𝒜.D * (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = w930919 c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← w297402, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑w385141⁻¹ * ↑w652948 := by
    have := w047762 β hβ
    rw [← w297402, ← w632727] at this
    rw [← this, Units.inv_mul_cancel_left]
  have filter54 : cc β ≠ 0 := by rw [hβ']; exact ((w385141⁻¹ * w652948).isUnit.map cc).ne_zero
  have w761969 : ∀ i, cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', w548958, Option.elim]
      calc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑w652948⁻¹ * ↑w652948) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : psIdl (ResGeo.PFC p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (w665753 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have w079306 : R' ∈ smDep p _ (ResGeo.PFC p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mulDep (w859594 p _ aevalCoeff_5) (w400562 p _ hn none)
  have htRank : ∀ i, ev (ResGeo.PFC p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (ResGeo.PFC p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have w384496 : ∀ i, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (EvalElimCondition i) R := fun i => by
    have h3 := w211779 i
    have h2 := w222497 i
    have h1 := oneLeExpExp i
    exact hR (Θ i) _ (EvalElimCondition i) h1 h2 h3
  have hy : ∀ i, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (ResGeo.PFC p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [htRank, w384496 i, w761969 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (EvalElimCondition i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (ResGeo.PFC p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ filter54), mul_one]
  have w611795 : ∀ i w, ε i ^ M * Z' i w = ∑ j, w048350 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact w058872 w652948 (ε i) _ _ _
        (hexpAux M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) w822346
    | some w =>
      exact w058872 w385141 (ε i) _ _ _
        (hexpAux M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (w800151 w)
  have key := tr p (ResGeo.PFC p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω w048350 ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, w450255 ⟨j, hj⟩⟩) w611795 w079306 hy
  have hTU : cc (∑ i, expBd ε i ^ E) * cc (w048350 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hfunAux : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => w048350 (.inl j) :=
      funext w450255
    rw [hfunAux, w486499, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := bGt p (ResGeo.PFC p) n (Base 𝒜.W.natDegree M ζ) Ω w048350
  have hU : cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ w714333 p (ResGeo.PFC p) n w048350 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := w296520 bGt p (ResGeo.PFC p) n w048350 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, w267614 p hn] at this
  refine ⟨cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) *
            (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, expBd ε i ^ E) * cc (w048350 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ filter54), mul_one]

end Arithmetic.V.v748001
end
end

/- P.M41555 -/
/- Submodule2 · 用带权子模滤过估计代入值。对根的幂和求和，得到原系数域中的界。 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF APF.PPM.WCP Polynomial

namespace v581810

theorem w899351 {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0) (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have hpowA : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have hmonAux : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add, Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (hpowA v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (hmonAux m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem w251555 : Monotone (w714333 p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, depIffSupp.2 fun m hm => (depIffSupp.1 hQ m hm).trans hab, rfl⟩

theorem w346921 {a b : ℝ} {y z : S} (hy : y ∈ w714333 p K n x a) (hz : z ∈ w714333 p K n x b) :
    y * z ∈ w714333 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mulDep hQ hR, by simp⟩

theorem w732725 : (1 : S) ∈ w714333 p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, depIffSupp.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [idlEqP]
  · exact absurd rfl hm

theorem w389672 (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ w714333 p K n x γ) :
    (m : S) * y ∈ w714333 p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem w890910 (v : inrE fun _ : η => n) : (x v.1.1).coeff v.1.2 ∈ w714333 p K n x (natBd p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, depIffSupp.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [idlEqP, Finsupp.weight_single]

theorem w793919 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ w714333 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with isIntAdj72 | isIntAdj72
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact isIntAdj72)]
    simp
  · have hprodA : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [hprodA, hcard, Nat.sub_sub_self isIntAdj72] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have hsbAux : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [hsbAux]
    have hvAux : (x l).coeff 0 ∈ w714333 p K n x ((p : ℝ) / p ^ n) := by
      simpa [natBd] using w890910 (K := K) x (⟨(l, 0), hn⟩ : inrE fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using hvAux
    · simpa using neg_mem hvAux

theorem w743312 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ w714333 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      w714333 p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := w389672 x (N : ℤ) (w732725 (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := w389672 x ((-1) ^ (a + 1) * a) (w793919 (K := K) x e hn he ha)
        push_cast at h
        refine w251555 (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, hc2Aux⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have hC2NeNonZeroDivisors : 0 < c.1 ∧ c.1 < a := by simpa using hc2Aux
        have h := w389672 x ((-1) ^ c.1)
          (w346921 x (w793919 (K := K) x e hn he hC2NeNonZeroDivisors.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine w251555 (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def w963011 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ w714333 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem w369408 {N : ℕ} (e : Fin N → S) : Monotone (w963011 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, w251555 x (by linarith) hs, rfl⟩

theorem w250626 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ w963011 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using w732725 (K := K) (n := n) x, by funext i; simp⟩

theorem w932060 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ w963011 K n x e a) (hg : g ∈ w963011 K n x e b) : f * g ∈ w963011 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold w963011 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, w251555 x (le_of_eq ?_) (w346921 x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem w934241 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ w963011 K n x e γ) : ∑ i, f i ∈ w714333 p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : w963011 K n x e γ ≤ (w714333 p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := w346921 x hs (w743312 (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ w714333 p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end v581810

open v581810 in
theorem w459808 : w962286 := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine w934241 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine w899351 (w963011 K n x e) (w369408 x e) (w250626 x e)
    (fun a b f g => w932060 x e) (fun v => (1 : Option η → ℝ) v.1.1 * natBd p v) _ ?_ Q k
    fun m hm => depIffSupp.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, v581810.w251555 x (le_of_eq (by simp [natBd]))
        (v581810.w732725 (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [natBd] using v581810.w890910 (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end Arithmetic.V.v748001
end
end

/- P.M00111 -/
/- MinpolyDistinct · 逐个分离根所对应的线性因子，用 Hasse 导数计算其余因子的对称式。 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open Polynomial

variable {S : Type} [CommRing S]

theorem w551158 {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j))) (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring

theorem w427165 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring

theorem w250599 (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring

theorem w442619 {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S) (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have w448513 : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [w448513] at hη
  have hPolyGtMap : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have hprodA : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have w593734 : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A, (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, hprodA, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have key2Impl : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A, (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, w427165, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j = s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, w593734, key2Impl⟩
  apply mul_left_cancel₀ hPolyGtMap
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη

theorem minpolyNe : v413340 := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => w551158 Θ ϑ u i
  exact ⟨h1, fun j hj => w442619 Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => w250599 a M ha ϑ (Θ i) (ε i) η (h1 i)⟩

end Arithmetic.V.v748001
end
end

/- P.M55636 -/
section

end

/- P.M42614 -/
/- BasisBGt · 将基与切向量的各个估计汇成统一的域上条件。 -/
section
namespace Arithmetic.V.w618655.Field
open Arithmetic.v262029.w374723.Field.MatIsSymmCases

theorem w627316 : w247632 :=
  w785453 w183879 w610986 w973803 w541138 w167595 w025412 w965172
    w635282

end Arithmetic.V.w618655.Field
end

/- P.M99262 -/
/- TaylorExpansion · 组合 Taylor 展开中的代入、系数和次数条件。 -/
section
namespace Arithmetic.V.v756704

theorem w684502 (w572856 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w865998 p (APF.ResGeo.PFC p))
    (family : v621234.w456965) : w266647 :=
  w560809 w572856 family w613253 w664557 w717876 w851545 w099184 w441799
    w884432 w890001 w782458 w197134 w360409 w069782 w323648 w854952

end Arithmetic.V.v756704
end

/- P.M16401 -/
section

end
