import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.Elimination
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldSizeBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightCovers
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightFramework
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

/- P.M19130 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL.w339702
open Finset NumberField Height Module

theorem w267053 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNeA
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi hNeA

theorem w142139 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra w738511
      exact hw (hout w w738511))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end Arithmetic.V.valAuxL.w339702

namespace Arithmetic.V.valAuxL
open Finset NumberField Height Module JetSystem w313156 w339702 w458312

theorem w965140 : w699226 := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => w484971 S h hl hN w
  have hfin := fun w : FinitePlace F => w614010 S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu hbbImpl using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨T1, cofNorm⟩ := w267053 x
  obtain ⟨T2A, hT2Impl⟩ := w267053 (S.w349835 v)
  obtain ⟨SpanAct, w828013⟩ := w267053 (fun k : S.Frame => S.w105166 lead x v k)
  set T := T1 ∪ T2A ∪ SpanAct with hT
  have w902941 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have w870312 : ∀ w ∉ T, w ∉ T2A := fun w hw h2 => hw (by simp [hT, h2])
  have w599381 : ∀ w ∉ T, w ∉ SpanAct := fun w hw h3 => hw (by simp [hT, h3])
  have hidAux : S.w349835 v ⟨Sum.inl, rfl⟩ = 1 := by
    have hvAux := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [hvAux, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.w349835 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.w349835 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set w990159 : InfinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (a w))) with w353089
  set w003597 : FinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (b w))) with hValuePos_35
  have hH : logHeight (S.w349835 v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    w142139 (S.w349835 v) ⟨Sum.inl, rfl⟩ hidAux T fun w hw i hi => hT2Impl w (w870312 w hw) i hi
  have hB : ∀ s, w485692 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    w142139 (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => cofNorm w (w902941 w hw) l hl'
  have hF : w449595 (S.w105166 lead x v) (S.w794167 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w + ∑ w ∈ T, w003597 w := by
    rw [w449595]
    congr 1
    refine (finsum_congr (g := w003597) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.w794167 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      rw [if_neg hn, sub_zero, hValuePos_35]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra w738511
    apply hw
    simp only [hValuePos_35]
    rw [w828013 w (w599381 w w738511) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ w990159 w + ∑ s, M s w + c0 := by
    intro w
    have hIdealEqBy : 0 < w (S.w105166 lead x v (a w)) := w.1.pos (ha w).1
    have w931902 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have w094430 : 0 < ⨆ J, w (S.w349835 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidAux, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have hprodA : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => w931902 s
    have hle : (⨆ J, w (S.w349835 v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have diffExp := Real.log_le_log w094430 hle
    rw [Real.log_mul hK.ne' (mul_pos hprodA hIdealEqBy).ne', Real.log_mul hprodA.ne' hIdealEqBy.ne',
      Real.log_prod (fun s _ => (w931902 s).ne'), ← mul_pow, Real.log_pow] at diffExp
    simp only [hP, w353089, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ w003597 w + ∑ s, M' s w := by
    intro w
    have hIdealEqBy : 0 < w (S.w105166 lead x v (b w)) := w.1.pos (hb w).1
    have w931902 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have w094430 : 0 < ⨆ J, w (S.w349835 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidAux, map_one]))
    have hprodA : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => w931902 s
    have hle : (⨆ J, w (S.w349835 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (b w)) :=
      Real.iSup_le (hbbImpl w) (by positivity)
    have diffExp := Real.log_le_log w094430 hle
    rw [Real.log_mul hprodA.ne' hIdealEqBy.ne', Real.log_prod (fun s _ => (w931902 s).ne')] at diffExp
    simp only [hP', hValuePos_35, hM']
    linarith
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * w990159 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, w098827,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, w003597 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (w003597 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e3A : ∑ s, w485692 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, e3A]
  linarith

end Arithmetic.V.valAuxL
end
end

/- P.M12997 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.w618655.Field Arithmetic.V.MatrixLinearIndependentCondition
open Fintype (card)

namespace w557829

theorem w586498 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : BddDegA g p) :
    BddDegA g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w211533 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

theorem w326829 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, h0, he⟩

theorem w864752 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w968506 h (hP.2.2.1 b), fun j => w586498 h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem w188650 (hG : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem w496146 (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (w188650 hG x)) c _

theorem v312080 (hG : ValH G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem v073861 (hG : ValH G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem w522362 (hG : ValH G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem w557432 (z : PtA K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [PtA.val, h]

theorem algMap2 (z : PtA K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem w958761 {ι : Type} (z : PtA K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (w557432 z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, w557432 z (aeval w' p).2]
  exact h2

end Points

theorem w576334 {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have hvAux : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [hvAux, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [hvAux, logHeight_smul_eq_logHeight w hc]

theorem w441119 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w785592 {m k g g₁ R : ℕ} {hp hf H S finiteSum d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + finiteSum + m * S + (m + 2) * d * Real.log R)
    (w875129 : finiteSum ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have hd0Aux : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have diffExp : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have hR0Aux : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left diffExp (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) hR0Aux) (mul_nonneg hL hd0Aux.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0Aux.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ hd0Aux]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem w085190 (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R degEv, m ≤ g → R ≤ G g → m * G (G g + degEv) + (m + 2) * R ≤ G' (g + degEv)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (w496146 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := w496146 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (w522362 hG h1 le_rfl).1
    exact (v073861 hG (v073861 hG h2)).trans (top 5 g (by norm_num))
  · intro m R degEv hm hR
    set b := g + degEv
    have hg : g ≤ G^[0] b := Nat.le_add_right g degEv
    have hdn : degEv ≤ G^[1] b := (Nat.le_add_left degEv g).trans (w496146 hG (Nat.zero_le 1) b)
    have w048693 : G g ≤ G^[1] b := v073861 hG hg
    have h2 : G g + degEv ≤ G^[2] b := (w522362 hG w048693 hdn).1
    have h3 : G (G g + degEv) ≤ G^[3] b := v073861 hG h2
    have hMBound : m ≤ G^[3] b := (hm.trans hg).trans (w496146 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + degEv) ≤ G^[4] b := (w522362 hG hMBound h3).2
    have hm2Aux : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (w188650 hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (w522362 hG hm2Aux (hR.trans w048693)).2.trans (w496146 hG (by norm_num) b)
    exact (w522362 hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem w726627 {G' : ℕ → ℕ} (w395855 : w919304) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : w440010 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have hzeroA : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hzeroA, logHeight_zero, zero_div]
  have := (w395855 P F y).2.1
  have := logHeight_nonneg y
  have := w441119 F
  positivity

end w557829

open w557829 in
theorem w348893 : w057562 := by
  classical
  intro hclosedAux w395855 G G' hL w080602 w694869 w667848 w386317 g P T m k N f 𝒞 p q w241891 logHt8 hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, w924906, w604278⟩ := w085190 hL g
  by_cases hf : f = 0
  · exact Or.inr (w726627 w395855 hf hpq F y hy)
  obtain ⟨n, R, u, comapBd17, hnR, w642618, w774396, hR, hu, hJA, w335891⟩ := w667848 g P T m k N f 𝒞 hf logHt8 w241891 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (w188650 hG g)
  obtain ⟨w075280, w887203, w748577⟩ := w386317 (G g) P T (Fin n) u (w864752 hg₁ logHt8) w241891
    (by rw [Fintype.card_fin]; omega) (fun β i => w326829 hg₁ (hu β i)) hJA
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHt8.2.1 }
  have liftAux_38 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (w188650 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (logHt8.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := logHt8.1; have := w188650 hG g; omega
  have saturatedFam : E.FamA (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => w968506 (by omega) (logHt8.2.2.1 l)⟩
  have w614938 : w133511 (G g + G (G g)) E.y (comapBd17 ∪ w075280) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add w642618.1 w887203.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact w968506 (by omega) (w642618.2 a ha)
    · exact w968506 (by omega) (w887203.2 a ha)
  obtain ⟨h, w659220, listHeightLog, w835553⟩ := w694869 E _ (Fin (P.M + 1)) P.x (comapBd17 ∪ w075280) saturatedFam P.w501751 w614938
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, hH0, w252779, w387121⟩ := w080602.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => w968506 ((hg₁.trans liftAux_38).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (w188650 hG _)))) (logHt8.2.2.1 l)) w659220 listHeightLog
    exact Or.inl ⟨H, hH0, w586498 hb2 w252779, w387121 F y hy hyh⟩
  obtain ⟨z, w893298, hzx⟩ := w835553 F y hy hyh
  have hvalAux : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases w748577 F z (fun a ha => w893298 a (Finset.mem_union_right _ ha)) with hE | w875129
  · refine Or.inl (w211533 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, w276914, w769121, w101753, w636813, w348315, w493937⟩ := w335891 F z (fun a ha => w893298 a (Finset.mem_union_left _ ha))
  rw [hvalAux] at w493937 w101753
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := hclosedAux F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ w636813 w348315 hR hfz hy0 w276914 w769121
    ((w395855 P F y).2.2 w101753) w493937
  have hmem : ∀ i, f i ∈ z.A := fun i => w893298 _ (Finset.mem_union_left _ (w774396 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine w576334 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := w958761 z P.x hxA (p i)
    have hj := w958761 z P.x hxA (p j)
    rw [hvalAux] at hi hj
    rw [← hi.2, ← hj.2, ← algMap2 z hi.1 (hmem j), ← algMap2 z hj.1 (hmem i), hK]
  have w268779 : ∑ l : Fin m, w449595 (fun a => z.val (P.w965591 (u a))) (fun a i => z.val (u a i)) (w636813 l)
      (w348315 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        (G (G g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => w875129 (w636813 l) (w348315 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvalAux] at this
    exact_mod_cast this
  rw [(w395855 P F y).1]
  exact w785592 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) (w441119 F) hR
    (by positivity) hpf hS w268779 (by exact_mod_cast w604278 m (by have := hCB.1; omega))
    (by exact_mod_cast w924906 m R _ (by have := hCB.1; omega) (by omega))
end Arithmetic.V.w618655.w798481
end
end

/- P.M75530 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open AbcStatement MvPolynomial Module

namespace w368785

variable {K : Type} [Field K] [CharZero K]

theorem w592472 {ι : Type} {g : ℕ} {y : ι → K} (hy : AlgebraicIndependent ℚ y) {a : K}
    (ha : w854558 g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hH0, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have hmapAux : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact hH0 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hmapAux))

theorem v837297 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : w260337 g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (w592472 hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E := (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.w501751 ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

theorem w268920 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

theorem w875597 (hD : w866641) (hE : w850248.w469660) {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧ ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, w378312⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, w268920]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [w378312]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [w268920, w378312] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli hspImpl, fun i j => by rw [Basis.mk_apply]; exact w378312 i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

theorem matNeZero4 {n : ℕ} {t : Fin n → K} (evalEqPoly b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) : (Matrix.of fun l j => evalEqPoly j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => evalEqPoly.repr (b l) j) * Matrix.transpose (Matrix.of fun l j => evalEqPoly j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← w268920, evalEqPoly.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem w784675 {n : ℕ} {t : Fin n → K} (evalEqPoly b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => evalEqPoly j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => evalEqPoly j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (evalEqPoly j)) (u i), w268920, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end w368785

theorem w518379 : w851057 := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := w368785.w875597 hD hE (w368785.v837297 P T hP)
  have hδ := w368785.matNeZero4 P.evalEqPoly b hbt
  set δ := (Matrix.of fun l j => P.evalEqPoly j ((P.x ∘ T) l)).det
  let P' : Pair := { P with evalEqPoly := b }
  have w083319 : ∀ u, P.w965591 u = P'.w965591 u * δ := fun u => w368785.w784675 P.evalEqPoly b hb u
  let 𝒞' : MatrixLinearIndependentCondition.v748001 P' m k fun i => f i / δ ^ m :=
    { msLeVolume := 𝒞.msLeVolume, algMapIff := 𝒞.algMapIff, chartA := 𝒞.chartA, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [w083319, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change MatrixLinearIndependentCondition.w806722 P (𝒞.chartA t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chartA t) ^ k) = _
        rw [show MatrixLinearIndependentCondition.w806722 P (𝒞.chartA t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chartA t) ^ k) =
          MatrixLinearIndependentCondition.w806722 P (𝒞.chartA t) (𝒞.s t) * (f i / P.x (𝒞.chartA t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end Arithmetic.V.w618655.w798481
end
end

/- P.M08974 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section w487288

variable {R : Type} [CommRing R]

private def algMapIff (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def w768310 (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem w305189 (x : Fin n → R) : algMapIff x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem w254793 (x : Fin n → R) (i : Fin n) :
    algMapIff x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem w646325 (x : Fin n → R) : algMapIff x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem w098088 (s : Fin n) : w768310 (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem w960668 (s i : Fin n) :
    w768310 (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem w900524 (s : Fin n) : w768310 (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem w765766 (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem w513897 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem w358125 {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem w335763 {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (algMapIff y j) = algMapIff (f ∘ y) j := by
  induction j using w358125 <;> simp [map_sum]

end w487288

private def w514256 (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  algMapIff fun i => X (.inl i)

private theorem w546454 {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (w514256 n j) = algMapIff x j := by
  rw [w514256, ← AlgHom.coe_toRingHom, w335763]
  congr 1
  funext i
  simp

private theorem w474632 {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (w514256 n j)) =
      w768310 s j := by
  unfold w514256
  induction j using w358125 <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def fldE (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def w622088 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  w768310 s k.1 / algMapIff x k.1 - w768310 s k.2 / algMapIff x k.2

private theorem w277142 (x : Fin n → F) (hx : ∀ j, algMapIff x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => w622088 x s (fldE o c)).det * ∏ j, algMapIff x j =
      (if o = Fin.last _ then 1 else -1) * algMapIff x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, algMapIff x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have hOneEq_12 : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have w625366 : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using w358125 with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false w513897)]
    have hM : (Matrix.of fun s c => w622088 x s (fldE 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [w622088, fldE, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := w159965.w355453 n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, w305189]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => w622088 x s (fldE i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [w622088, fldE, Matrix.of_apply]
      by_cases hc : c = i
      · subst hc
        by_cases hs : s = c
        · subst hs
          simp
          field_simp
          ring
        · simp [hs]
          field_simp
          ring
      · by_cases hs : s = c
        · subst hs
          simp [hc]
        · simp [hc, hs, Ne.symm hs]
    have h := w159965.w355453 n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, w254793]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (w765766 i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => w622088 x s (fldE (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [w622088, fldE, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := w159965.w355453 n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, w646325, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w721313Aux08974 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    BddDegA g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem w004384 {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : BddDegA g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, submoduleMatrix.w930355.w526300 (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      submoduleMatrix.w930355.w289370 _ _
    change submoduleMatrix.w930355.w526300 _ ≤ _
    calc submoduleMatrix.w930355.w526300 (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ submoduleMatrix.w930355.w526300 (1 : MvPolynomial σ ℤ) +
            ∑ i, submoduleMatrix.w930355.w526300 (X (f i) : MvPolynomial σ ℤ) :=
          (submoduleMatrix.w930355.w187810 _ _).trans (Nat.add_le_add_left (submoduleMatrix.w930355.w856059 _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, submoduleMatrix.w930355.w775602]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem w597311 {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    BddDegA g (w514256 n j) := by
  unfold w514256
  induction j using w358125 with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using w721313Aux08974 (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := w004384 (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [w646325]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change submoduleMatrix.w930355.w526300 _ ≤ _
    rw [submoduleMatrix.w930355.w423254]
    exact hb.2

private theorem w911388 {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : algMapIff x j = 0) : w536890 e x := by
  revert hj
  induction j using w358125 with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, w721313Aux08974 (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, w004384 id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [w646325, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem w331226 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem w914967 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w745953 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 2 * b ≤ G b := by
  have := w914967 hG b
  nlinarith

private theorem w045138 {G : ℕ → ℕ} (hG : ValH G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := w331226 hG (g + d)
  have h2 := w914967 hG (G (g + d))
  nlinarith

private theorem w659456 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (w331226 hL.1 b).le) hk) b).trans (hL.2 b)

private theorem w854226 {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hS : S ≤ n * H) (h : H - B ≤ 1 / ((((g + 3) ^ 2 : ℕ) : ℝ) + 1) * S + C) :
    H ≤ (1 + 1 / (g + 1) : ℝ) * B + 2 * C := by
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at h
  have hq : (0 : ℝ) < (g + 3) ^ 2 + 1 := by positivity
  have he : 1 / (((g : ℝ) + 3) ^ 2 + 1) * S ≤ H / (g + 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq (by positivity)]
    have h1 : S * (g + 2) ≤ n * H * (g + 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (n : ℝ) * (g + 2) ≤ (g + 3) ^ 2 + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hH]
  have h3 : H / (g + 2) * (g + 2) = H := div_mul_cancel₀ H (by positivity)
  have h4 : H * (g + 1) ≤ (B + C) * (g + 2) := by nlinarith
  rw [show (1 + 1 / (g + 1) : ℝ) * B + 2 * C = ((g + 2) * B + 2 * C * (g + 1)) / (g + 1) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith

end Bounds

section Frames

variable {F : Type} [Field F]

private def mat3 (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  algMapIff x k.1 / algMapIff x k.2

private def w271542 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (w768310 s k.1 - w768310 s k.2 * mat3 x k) / algMapIff x k.2

private theorem w292592 (x : Fin n → F) (hx : ∀ j, algMapIff x j ≠ 0) (o : Fin (n + 2)) :
    w015344 (mat3 x) (w271542 x) (fldE o) =
      (Matrix.of fun s c => w622088 x s (fldE o c)).det := by
  unfold w015344
  congr 1
  ext s c
  have h1 := hx (fldE o c).1
  have h2 := hx (fldE o c).2
  simp only [Matrix.of_apply, w271542, mat3, w622088]
  field_simp

private theorem w040088 (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, algMapIff x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (w015344 (mat3 x) (w271542 x) (fldE o))) =
      Real.log (abv (algMapIff x o)) - ∑ j, Real.log (abv (algMapIff x j)) := by
  have h := congrArg abv (w277142 x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (algMapIff x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have hJA : abv (w015344 (mat3 x) (w271542 x) (fldE o)) =
      abv (algMapIff x o) / ∏ j, abv (algMapIff x j) := by
    rw [w292592 x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [hJA, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def w599872 (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (algMapIff x j)).choose

private theorem w210469 (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (algMapIff x j)) = f (algMapIff x (w599872 x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (algMapIff x j)).choose_spec)
    (le_ciSup (f := fun j => f (algMapIff x j)) (Finite.bddAbove_range _) (w599872 x f))

end Frames

section primeAlgNumbers

variable {F : Type} [Field F] [NumberField F]

private theorem w343794 (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (algMapIff x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using w358125 with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [w646325, map_neg_eq_map, h])

private theorem w162841 (x : Fin n → F) (hx : ∀ j, algMapIff x j ≠ 0) :
    logHeight (algMapIff x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          MatrixLinearIndependentCondition.logNorm w ≤
      w449595 (w015344 (mat3 x) (w271542 x)) (fun I s => mat3 x (I s))
        (fun v => fldE (w599872 x v)) (fun w => fldE (w599872 x w)) := by
  classical
  obtain ⟨T, hT⟩ := valAuxL.w339702.w267053 (algMapIff x)
  have hunit : ∀ w ∉ T, ∀ j, w (algMapIff x j) = 1 := fun w hw j => hT w hw j (hx j)
  have w353089 : ∀ (v : InfinitePlace F) o,
      Real.log (v (w015344 (mat3 x) (w271542 x) (fldE o))) =
        Real.log (v (algMapIff x o)) - ∑ j, Real.log (v (algMapIff x j)) :=
    fun v o => w040088 v.1 x hx o
  have hValuePos_35 : ∀ (w : FinitePlace F) o,
      Real.log (w (w015344 (mat3 x) (w271542 x) (fldE o))) =
        Real.log (w (algMapIff x o)) - ∑ j, Real.log (w (algMapIff x j)) :=
    fun w o => w040088 w.1 x hx o
  have hprodA : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (algMapIff x j)) +
      ∑ w ∈ T, Real.log (w (algMapIff x j)) = 0 :=
    fun j => CharZeroH.w111065 _ (hx j) T fun w hw => hunit w hw j
  have w065358 : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra w738511
    rcases hw with h | ⟨i, h⟩
    · have := hunit w w738511 (Fin.last _)
      rw [w646325, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w w738511 i.castSucc.succ)
  have w967068 : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      MatrixLinearIndependentCondition.logNorm w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then MatrixLinearIndependentCondition.logNorm w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨w065358 w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (algMapIff x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (w015344 (mat3 x) (w271542 x) (fldE (w599872 x v)))) +
      ∑ w ∈ T, Real.log (w (w015344 (mat3 x) (w271542 x) (fldE (w599872 x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (algMapIff x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (algMapIff x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (algMapIff x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (algMapIff x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (algMapIff x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (algMapIff x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => hprodA j
    rw [valAuxL.w339702.w142139 (algMapIff x) 0 (w305189 x) T hT]
    simp only [w353089, hValuePos_35, mul_sub, Finset.sum_sub_distrib, w210469]
    linarith
  unfold w449595
  rw [w967068, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [mat3, map_div₀] at hs
        by_cases ha : w (algMapIff x (fldE (w599872 x w) s).1) = 1
        · refine absurd (w343794 x w (j := (fldE (w599872 x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (w343794 x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra w738511
    apply hw
    have hnot : ¬∃ s, w (mat3 x (fldE (w599872 x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [mat3, map_div₀, hunit w w738511, div_one]
    simp only [hValuePos_35, hunit w w738511, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end primeAlgNumbers

theorem w613709 : w039142 := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := w659456 hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, algMapIff x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := w331226 hL.1 g
    have h2 := w331226 hL.1 (G g)
    have h3 := w331226 hL.1 (G (G g))
    exact Or.inl (w911388 (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have hbdAux : ∀ j, BddDegA ((g + 3) ^ 2)
      (w514256 n j) :=
    w597311 (by nlinarith)
  have htan : v732650 (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (w514256 n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (w514256 n k.2) * mat3 x k =
          aeval (Sum.elim x Empty.elim) (w514256 n k.1) := by
    intro k
    rw [w546454, w546454]
    have := hz k.2
    exact ⟨this, by rw [mat3]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (w514256 n k.2) *
          w271542 x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (w514256 n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (w514256 n k.2)) * mat3 x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, w474632, w546454]
    have := hz k.2
    unfold w271542
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => w514256 n k.1)
      (fun k => w514256 n k.2) hcard
      (fun i => i.elim) (fun k => ⟨hbdAux k.1, hbdAux k.2⟩) F (Sum.elim x Empty.elim) _ (mat3 x)
      (w271542 x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using w045138 hL.1 g 0
    exact Or.inl (w211533 ((hL.1.1         h1).trans hg3) hE)
  right
  have hJA : ∀ o, w015344 (mat3 x) (w271542 x) (fldE o) ≠ 0 := fun o h => by
    have := w277142 x hz o
    rw [← w292592 x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => fldE (w599872 x v)) (fun w => fldE (w599872 x w)) (fun _ => hJA _)
    (fun _ => hJA _)
  have hHt : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (algMapIff x) := by
    have : algMapIff x ∘ Fin.castSucc = Fin.cons 1 x := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => F) _ _ _
    rw [← this]
    exact logHeight_comp_le _ _
  have hS : ∑ l, logHeight₁ (Sum.elim x Empty.elim l) ≤
      n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc ∑ i, logHeight₁ (x i)
        ≤ ∑ _i : Fin n, logHeight (Fin.cons 1 x : Fin (n + 1) → F) :=
          Finset.sum_le_sum fun i _ => ?_
      _ = n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by simp
    rw [logHeight₁_eq_logHeight]
    have : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
      funext j
      fin_cases j <;> simp
    rw [this]
    exact logHeight_comp_le _ _
  have w967068 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      MatrixLinearIndependentCondition.logNorm w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := w854226
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), MatrixLinearIndependentCondition.logNorm w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [w162841 x hz])
  have hG2Aux : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (w045138 hL.1 g (finrank ℚ F))
    have h2 := w745953 hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      w659456 hL (k := 4) (by norm_num) _
    omega
  have w129781 : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast hG2Aux
  unfold w300917
  nlinarith [mul_le_mul_of_nonneg_right w129781 hD]

end Arithmetic.V.w618655.w798481
end
end

/- P.M98933 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open MvPolynomial NumberField Height AbcStatement

private theorem w799702 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem w632534 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  calc G (G (G b)) ≤ G^[96] (G (G (G b))) :=
        Function.id_le_iterate_of_id_le
          (fun c => by have := w799702 hG.1 c; change c ≤ G c; omega) 96 _
    _ = G^[99] b := by rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]; rfl
    _ ≤ G' b := hG.2 b

private theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b :=
  calc G b ≤ G (G (G b)) := by
        have := w799702 hG.1 (G b)
        have := w799702 hG.1 (G (G b))
        omega
    _ ≤ G' b := w632534 hG b

private theorem w713612 {G G' : ℕ → ℕ} (hG : Lift G G') {g m : ℕ} (hm : m + 1 ≤ g) :
    ((m + 1 : ℕ) : ℝ) * Real.exp (G (g + 1)) ≤ G' g := by
  have h2 := w799702 hG.1
  have hX := h2 (g + 1)
  have w162600 : G (g + 1) ≤ G (G g) := hG.1.1 (by linarith [h2 g])
  have w083233 : (m + 1) * 3 ^ G (g + 1) ≤ G' g :=
    calc (m + 1) * 3 ^ G (g + 1) ≤ (G (g + 1) + 2) ^ 2 * (G (g + 1) + 2) ^ G (g + 1) :=
          Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
      _ = (G (g + 1) + 2) ^ (G (g + 1) + 2) := by ring
      _ ≤ G (G (g + 1)) := hG.1.2 _
      _ ≤ G (G (G g)) := hG.1.1 w162600
      _ ≤ G' g := w632534 hG g
  have hexpAux : Real.exp (G (g + 1)) ≤ 3 ^ G (g + 1) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
  calc ((m + 1 : ℕ) : ℝ) * Real.exp (G (g + 1)) ≤ ((m + 1 : ℕ) : ℝ) * 3 ^ G (g + 1) := by gcongr
    _ ≤ G' g := by exact_mod_cast w083233

private theorem w498248Aux98933 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
        simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w801087 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ k ∈ s, P k).support, ((∑ k ∈ s, P k).coeff a).natAbs ≤
      ∑ k ∈ s, ∑ a ∈ (P k).support, ((P k).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (w498248Aux98933 _ _).trans (Nat.add_le_add_left ih _)

private theorem w774836 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs ≤ c.natAbs := by
  classical
  calc _ ≤ ∑ a ∈ {s}, ((monomial s c).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_monomial_subset
    _ = c.natAbs := by simp

private theorem w721313Aux98933 {g n : ℕ} (hg : 1 ≤ g) (i : Fin n) :
    BddDegA g (X i : MvPolynomial (Fin n) ℤ) :=
  ⟨(isHomogeneous_X ℤ i).totalDegree_le.trans hg,
    (w774836 (Finsupp.single i 1) 1).trans (Nat.one_le_two_pow)⟩

private theorem w843611 {g n : ℕ} (hn : n ≤ g) (hg : 1 ≤ g) :
    BddDegA g (∑ i, X i : MvPolynomial (Fin n) ℤ) :=
  ⟨(IsHomogeneous.sum _ _ 1 fun i _ => isHomogeneous_X ℤ i).totalDegree_le.trans hg,
    (w801087 _ _).trans <| (Finset.sum_le_sum fun i _ =>
      w774836 (Finsupp.single i 1) 1).trans <| by
        simpa using (hn.trans_lt (Nat.lt_two_pow_self)).le⟩

private def w000605 {m : ℕ} (D : ℕ) (H : MvPolynomial (Fin m) ℤ) :
    MvPolynomial (Fin (m + 1)) ℤ :=
  ∑ s ∈ H.support, monomial (Finsupp.cons (D - s.degree) s) (H.coeff s)

private theorem w051958 {m : ℕ} (y : ℕ) (s : Fin m →₀ ℕ) :
    (Finsupp.cons y s).degree = y + s.degree := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ]

private theorem w892464 {m : ℕ} (H : MvPolynomial (Fin m) ℤ) :
    (w000605 H.totalDegree H).IsHomogeneous H.totalDegree :=
  IsHomogeneous.sum _ _ _ fun s hs => isHomogeneous_monomial _ <| by
    rw [w051958]
    exact Nat.sub_add_cancel (le_totalDegree hs)

private theorem w501158 {m : ℕ} (D : ℕ) (H : MvPolynomial (Fin m) ℤ) :
    ∑ a ∈ (w000605 D H).support, ((w000605 D H).coeff a).natAbs ≤
      ∑ a ∈ H.support, (H.coeff a).natAbs :=
  (w801087 _ _).trans
    (Finset.sum_le_sum fun _ _ => w774836 _ _)

private theorem w737939 {m : ℕ} (H : MvPolynomial (Fin m) ℤ) (y : Fin (m + 1) → ℚ)
    (hy : y 0 ≠ 0) : aeval y (w000605 H.totalDegree H) =
      y 0 ^ H.totalDegree * aeval (fun i => y i.succ / y 0) H := by
  have hH : aeval (fun i => y i.succ / y 0) H =
      ∑ s ∈ H.support, aeval (fun i => y i.succ / y 0) (monomial s (H.coeff s)) := by
    conv_lhs => rw [H.as_sum]
    rw [map_sum]
  rw [hH]
  simp only [w000605, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_succ,
    Finsupp.cons_zero, Finsupp.cons_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← pow_sub_mul_pow (y 0) (show s.degree ≤ H.totalDegree from le_totalDegree hs)]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  field_simp

private theorem w958345 {m : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : H ≠ 0) :
    w000605 H.totalDegree H ≠ 0 := by
  intro h0
  refine hH (MvPolynomial.funext fun z => ?_)
  have h := w737939 H (Fin.cons 1 fun i => (z i : ℚ)) one_ne_zero
  simp only [h0, map_zero, Fin.cons_zero, Fin.cons_succ, one_pow, div_one, one_mul,
    w159965.w753715] at h
  rw [map_zero]
  exact_mod_cast h.symm

private theorem w378178 {n : ℕ} (a : Fin (n + 1) → ℤ) (hsum : ∑ i, a i = 0)
    (hgcd : Finset.univ.gcd a = 1) : Finset.univ.gcd (Fin.init a) = 1 := by
  have hd : ∀ i, Finset.univ.gcd (Fin.init a) ∣ Fin.init a i :=
    fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hlast : Finset.univ.gcd (Fin.init a) ∣ a (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact (Finset.dvd_sum fun i _ => hd i).neg_right
  have h1 : Finset.univ.gcd (Fin.init a) ∣ 1 := hgcd ▸ Finset.dvd_gcd fun i _ => by
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hd j
  exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) h1

private theorem w058442 {m : ℕ} (b : Fin (m + 1) → ℤ) (c : ℤ) (hb : b 0 ≠ 0)
    (hsum : ∑ i, b i + c = 0) : 1 + ∑ j : Fin m, (b j.succ : ℚ) / b 0 = -(c : ℚ) / b 0 := by
  have hb' : (b 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have h : ((∑ i, b i + c : ℤ) : ℚ) = 0 := by rw [hsum, Int.cast_zero]
  rw [Fin.sum_univ_succ] at h
  push_cast at h
  rw [← Finset.sum_div]
  field_simp
  linear_combination h

private theorem w070482 {m : ℕ} (b : Fin (m + 1) → ℤ) (c : ℤ) (hb : ∀ i, b i ≠ 0)
    (hc : c ≠ 0) (hsum : ∑ i, b i + c = 0) :
    ∑ᶠ (w : FinitePlace ℚ) (_ : w (1 + ∑ j : Fin m, (b j.succ : ℚ) / b 0) ≠ 1 ∨
      ∃ j : Fin m, w ((b j.succ : ℚ) / b 0) ≠ 1), MatrixLinearIndependentCondition.logNorm w ≤
        Real.log (naturalRadical ((∏ i, b i) * c).natAbs) := by
  obtain ⟨e, he⟩ := RationalAbc.v786994.w745143
  set S : Set (FinitePlace ℚ) := {w | w (1 + ∑ j : Fin m, (b j.succ : ℚ) / b 0) ≠ 1 ∨
    ∃ j : Fin m, w ((b j.succ : ℚ) / b 0) ≠ 1}
  have hprodA : (∏ i, b i) * c ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hb i) hc
  have hmem : ∀ w ∈ S, (e w : ℕ) ∈ ((∏ i, b i) * c).natAbs.primeFactors := by
    intro w hw
    refine Nat.mem_primeFactors.2 ⟨(e w).2, ?_, Int.natAbs_ne_zero.2 hprodA⟩
    by_contra hnd
    have := Fact.mk (e w).2
    have honeA : ∀ n : ℤ, n ∣ (∏ i, b i) * c → w (n : ℚ) = 1 := by
      intro n hn
      have h1 : padicNorm (e w) (n : ℚ) = 1 := (padicNorm.int_eq_one_iff n).2 fun hp =>
        hnd (Int.natCast_dvd.1 (hp.trans hn))
      rw [(he w).2, RationalAbc.w440787, Option.elim, h1, Rat.cast_one]
    have hb1 : ∀ i, w (b i : ℚ) = 1 := fun i =>
      honeA _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem b (Finset.mem_univ i)) c)
    have hc1 : w (c : ℚ) = 1 := honeA _ (Dvd.intro_left _ rfl)
    rcases hw with hw | ⟨j, hj⟩
    · rw [w058442 b c (hb 0) hsum, map_div₀, map_neg_eq_map, hc1, hb1, div_one] at hw
      exact hw rfl
    · rw [map_div₀, hb1, hb1, div_one] at hj
      exact hj rfl
  have hsub : (fun w => (e w : ℕ)) '' S ⊆ (((∏ i, b i) * c).natAbs.primeFactors : Set ℕ) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hmem w hw
  have hinj : Set.InjOn (fun w => (e w : ℕ)) S := fun w _ w' _ h => e.injective (Subtype.ext h)
  have hfin : ((fun w => (e w : ℕ)) '' S).Finite := (Finset.finite_toSet _).subset hsub
  change ∑ᶠ w ∈ S, MatrixLinearIndependentCondition.logNorm w ≤ _
  calc ∑ᶠ w ∈ S, MatrixLinearIndependentCondition.logNorm w = ∑ᶠ w ∈ S, Real.log ((e w : ℕ) : ℝ) :=
        finsum_mem_congr rfl fun w _ => by rw [MatrixLinearIndependentCondition.logNorm, (he w).1]
    _ = ∑ᶠ p ∈ (fun w => (e w : ℕ)) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ ((∏ i, b i) * c).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          fun p _ _ => Real.log_natCast_nonneg p
    _ = Real.log (naturalRadical ((∏ i, b i) * c).natAbs : ℝ) := by
        rw [naturalRadical, Nat.cast_prod, Real.log_prod]
        exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem w534922 : w872573 := by
  intro G G' hG hT g n hn a hsum hgcd
  have hg : g + 2 ≤ G' g := (w799702 hG.1 g).trans (w499395 hG g)
  obtain _ | m := n
  · refine absurd hgcd ?_
    rw [Finset.gcd_eq_zero_iff.2 fun i _ => by
      obtain rfl := Fin.fin_one_eq_zero i
      simpa using hsum]
    exact zero_ne_one
  by_cases hz : ∃ j : Fin (m + 1), a j.castSucc = 0
  · obtain ⟨j, hj⟩ := hz
    exact Or.inl ⟨X j, 1, X_ne_zero j, isHomogeneous_X ℤ j, w721313Aux98933 (by omega) j,
      by simpa [Fin.init] using hj⟩
  simp only [not_exists] at hz
  have hsum' : ∑ i, Fin.init a i + a (Fin.last (m + 1)) = 0 := by
    rw [← hsum]
    exact (Fin.sum_univ_castSucc a).symm
  by_cases hl : a (Fin.last (m + 1)) = 0
  · refine Or.inl ⟨∑ j, X j, 1, fun h => ?_, IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_X ℤ j,
      w843611 (by omega) (by omega), ?_⟩
    · have h1 := congrArg (eval fun _ => (1 : ℤ)) h
      simp at h1
      omega
    · simpa [hl] using hsum'
  have hb0Aux : ((Fin.init a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hz 0)
  rcases hT g m (by omega) ℚ (fun j => (Fin.init a j.succ : ℚ) / Fin.init a 0) with
    ⟨H, hH0, w954584, w708344⟩ | h
  · refine Or.inl ⟨w000605 H.totalDegree H, H.totalDegree, w958345 hH0,
      w892464 H, ⟨(w892464 H).totalDegree_le.trans
        (w954584.1.trans (w499395 hG g)), (w501158 _ _).trans
        (w954584.2.trans (Nat.pow_le_pow_right two_pos (w499395 hG g)))⟩, ?_⟩
    have h := w737939 H (fun i => (Fin.init a i : ℚ)) hb0Aux
    rw [w708344, mul_zero, w159965.w753715] at h
    exact_mod_cast h
  right
  intro i
  set M : ℤ := ⨆ j, |Fin.init a j| with hM
  have hbMAux : ∀ j, |Fin.init a j| ≤ M := fun j =>
    le_ciSup (f := fun j => |Fin.init a j|) (Finite.bddAbove_range _) j
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Int.one_le_abs (hz 0)).trans (hbMAux 0)
  have hcons : (Fin.cons 1 fun j => (Fin.init a j.succ : ℚ) / Fin.init a 0 : Fin (m + 1) → ℚ) =
      (Fin.init a 0 : ℚ)⁻¹ • (((↑) : ℤ → ℚ) ∘ Fin.init a) := by
    funext j
    induction j using Fin.cases with
    | zero => simp [hb0Aux]
    | succ j => simp [div_eq_inv_mul]
  rw [hcons, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero hb0Aux),
    ← logHeight_eq_log_mulHeight,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one (w378178 a hsum hgcd), ← hM, w300917,
    Module.finrank_self, discr_rat] at h
  have hS := w070482 (Fin.init a) (a (Fin.last _)) hz hl hsum'
  rw [show (∏ j, Fin.init a j) * a (Fin.last _) = ∏ j, a j from
    (Fin.prod_univ_castSucc a).symm] at hS
  have hR : 0 < (naturalRadical (∏ j, a j).natAbs : ℝ) := by exact_mod_cast w159965.oneLeAbcStatement _
  have hMle : (M : ℝ) ≤
      Real.exp (G (g + 1)) * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ) := by
    rw [Real.rpow_def_of_pos hR, ← Real.exp_add]
    calc (M : ℝ) = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 <| by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 1 + 1 / (g + 1))
        simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at h
        linarith
  have hai : |(a i : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) * M := by
    have : |a i| ≤ (m + 1 : ℕ) * M := by
      induction i using Fin.lastCases with
      | last =>
        rw [eq_neg_of_add_eq_zero_right hsum', abs_neg]
        calc |∑ j, Fin.init a j| ≤ ∑ j, |Fin.init a j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (m + 1), M := Finset.sum_le_sum fun j _ => hbMAux j
          _ = (m + 1 : ℕ) * M := by simp
      | cast j =>
        exact (hbMAux j).trans
          (le_mul_of_one_le_left ((abs_nonneg _).trans (hbMAux j)) (by push_cast; omega))
    exact_mod_cast this
  calc |(a i : ℝ)| ≤ ((m + 1 : ℕ) : ℝ) * M := hai
    _ ≤ ((m + 1 : ℕ) : ℝ) *
        (Real.exp (G (g + 1)) * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)) := by gcongr
    _ = ((m + 1 : ℕ) : ℝ) * Real.exp (G (g + 1)) *
        (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ) := by ring
    _ ≤ G' g * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ) := by
        gcongr
        exact w713612 hG (by omega)

end Arithmetic.V.w618655.w798481
end
end

/- P.M97451 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.w618655.MatFld.w606065
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.w249689 Arithmetic.V.v801307
  Arithmetic.V.v801307.w468141

def w627607 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    Pt p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (psIdl K fun _ : v409706 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => aevalId p (fun _ : v409706 α β μ × Fin d => n) K (l, q.2))
    (w101214 (den q.2) (num q.2) e u a E mon q.1)

def w590413 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → v409706 α β μ × Fin d :=
  fun l => (.inl l, i)

theorem w457772 {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (w590413 (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem w777754 (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (w280455 K m) (w101214 (den q.2) (num q.2) e u a E mon q.1))) ∈
      sm15 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have he : (w627607 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (w280455 K m) (w101214 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← w567809]
    exact w244309 m (fun l => (l, q.2)) _
  rw [← he]
  exact w125452 m _ k q hk

theorem w823502 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
                (rename (fun l => w590413 (μ := μ) i (Sum.inl l)) (map (w280455 K m) (den i))) ∈
      sm15 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have h := w777754 den num e u a E mon m k hk (.inr (.inl false), i)
  simpa only [w101214, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, w590413] using h

theorem w769587 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      sm15 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have h := w777754 den num e u a E mon m k hk (.inr (.inl true), i)
  simpa only [w101214, map_sub, map_mul, map_pow, map_X, rename_X] using h

theorem w282111 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
                  (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      sm15 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have h := w777754 den num e u a E mon m k hk (.inr (.inr (b, j)), i)
  simpa only [w101214, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, w590413] using h

omit [CharP K p] in
theorem w341184 (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (pull p K n (w590413 (μ := μ) i)).toRingHom (rel p K n (den i) (num i) l) =
      w627607 p K n den num e u a E mon (.inl l, i) := by
  simp only [rel, w627607, w092630, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    w003238, w634049, w101214, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X,
    Function.comp_def, w590413]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem w376706 (n k : ℕ) (w887421 : w455595 p K n) (i : Fin d) :
    (sm15 p K n k (rel p K n (den i) (num i))).map (pull p K n (w590413 (μ := μ) i)).toLinearMap ≤
      sm15 p K n k (w627607 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (w887421 (w590413 i) (w457772 i)).2.2.2.2 (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i))
    _ _ k (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l j _ => by
      rw [w341184 den num e u a E mon n i l]

omit [CharP K p] in
theorem w161766 (n : ℕ) (w887421 : w455595 p K n) (i : Fin d) {γ : Type} (g : γ → α ⊕ β)
    (P : MvPolynomial γ K) :
    pull p K n (w590413 (μ := μ) i) (grpOver p _ K (rename g P)) =
      grpOver p _ K (rename (fun x => w590413 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(w887421 (w590413 i) (w457772 i)).2.2.2.1, rename_rename]
  rfl
end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem w666800 (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (grpOver p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (grpOver p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w075015, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (depEqCoeff _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem w233588 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (w280455 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← w567809, h, eval₂_comp_left, eval_map]
  rfl

theorem w444929 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hmonAux : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmonAux h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

end Arithmetic.V.w618655.MatFld.w606065
end
end

/- P.M41552 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.w249689 Arithmetic.V.v801307
  Arithmetic.V.v801307.w468141 Arithmetic.V.w618655.MatFld.w606065

set_option maxHeartbeats 4000000 in
theorem w841533 : w487287 := by
  intro hGGIndepHspanHsize G G' hGG' w691511 d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), w409695 hGG' d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨w040448, hAddBound_22, hD⟩ := w691511 d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at hAddBound_22
  have hk₀ := (w289940 hGG' d N n k a a' κ E _ w040448 hAddBound_22).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden hmonAux hsurj hτ hsmImpl hkill hValueNonneg_24 hγ
    x hx
  obtain ⟨-, -, -, w887421, -⟩ := hGGIndepHspanHsize p K (m + 1)
  have hk1Aux : 1 ≤ k' := by omega
  have hkkImpl : k ≤ k' := by omega
  have hAddBound_22 : (w040448 : ℝ) ≤ k' := by exact_mod_cast (show w040448 ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have w427030 : (d * (k + (E * N + κ * a' + k) + E) + w040448 : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + w040448 ≤ k' by omega)
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have w916769 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have ht0Aux : 0 ≤ t := (inl57 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold w363468 at hkill
  choose 𝒳 w015779 w048716 hloc form w799991 w755710 w000349 using hkill
  set τ' := fun q : v409706 α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → psIdl K (fun _ : v409706 α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set w625294 := sm15 p K (m + 1) k' (w627607 p K (m + 1) den num e u a E mon) with hLogBound
  set Z := fun j => null p K (m + 1) k' (w627607 p K (m + 1) den num e u a E mon) τ' γ U j with hZImpl
  have hx' : ∀ Q ∈ Z (d + 1), ev K (fun _ : v409706 α β μ × Fin d => m + 1) x Q = 0 := hx
  set w929335 := fun i : Fin d => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with w075897
  set w048350 := fun i : Fin d => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with w051239
  set w597595 := fun i : Fin d => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with w623420
  set sm29 := fun i : Fin d => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with w703229
  set ub := fun i : Fin d => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with hubAux
  set w381785 := fun i : Fin d => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
    (rename (fun l => w590413 (μ := μ) i (Sum.inl l)) (map (w280455 K m) (den i))) with w440617
  set w448691 := fun i : Fin d => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
    (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) (form i)) with w170025
  set P := fun i : Fin d => pull p K (m + 1) (w590413 (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have hU0Aux : U 0 () = ∏ i, w597595 i := by simp only [hU, w623420, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, sm29 i) ^ Γ j := fun j => by
    simp only [hU, w703229, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : v409706 α β μ) (i : Fin d),
      grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (l, i)) ∈ smDep p _ K 1 1 :=
    fun l i => depMembership_4 m 1 (l, i) zero_le_one
  have w041117 : ∀ (l : v409706 α β μ) (i : Fin d),
      grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (l, i)) ∈ smDep p _ K τ' (τ l) :=
    fun l i => depMembership_4 m τ' (l, i) (inl57 l)
  have w837071 : ∀ i, w381785 i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine w896042 ?_ (w094907 m
      (rename (fun l => w590413 (μ := μ) i (Sum.inl l)) (map (w280455 K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun l => w590413 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((w889084 (w280455 K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have w696204 : ∀ i, w381785 i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine w896042 ?_ (w094907 m
      (rename (fun l => w590413 (μ := μ) i (Sum.inl l)) (map (w280455 K m) (den i))) τ' t ht0Aux fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun l => w590413 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((w889084 (w280455 K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ht0Aux
  have w990671 : ∀ i, w448691 i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine w896042 ?_ (w094907 m
      (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) (form i)) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun s => w590413 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (w755710 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have w990476 : ∀ i, w448691 i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine w896042 ?_ (w094907 m
      (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) (form i)) τ' t ht0Aux fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun s => w590413 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (w755710 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ht0Aux
  have hR1 : ∀ i, w929335 i - w048350 i * w381785 i ∈ w625294 := fun i => w823502 den num e u a E mon m k' hk1Aux i
  have hR2Impl : ∀ i, w597595 i - ub i ^ a * w929335 i ^ E ∈ w625294 :=
    fun i => w769587 den num e u a E mon m k' hk1Aux i
  have hPdeg : ∀ i (ω : v409706 α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ smDep p (fun _ : α ⊕ β => m + 1) K (ω ∘ w590413 (μ := μ) i) c →
        P i A ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K ω c :=
    fun i => (w887421 (w590413 i) (w457772 i)).1
  have w151981 : ∀ i,
      (sm15 p K (m + 1) k (rel p K (m + 1) (den i) (num i))).map (P i).toLinearMap ≤ w625294 :=
    fun i => (Submodule.map_mono (Arithmetic.submoduleMatrix.w249689.unfoldSubmodLe hkkImpl _)).trans
      (w376706 den num e u a E mon (m + 1) k' w887421 i)
  have w224487 : ∀ i (M : Submodule K (psIdl K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * smDep p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have w344368 : ∀ i, P i (w445050 p K (m + 1) (β := β) (den i)) = w381785 i := fun i => by
    rw [w372345]
    exact w161766 (m + 1) w887421 i Sum.inl _
  have w577635 : ∀ i, P i (w397321 p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [w264736, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (w161766 (m + 1) w887421 i Sum.inl (X u)).trans (by rw [rename_X]; try rfl)
  have w627885 : ∀ i, P i (grpOver p _ K (rename (fun s => Sum.inl (e s)) (form i))) = w448691 i :=
    fun i => w161766 (m + 1) w887421 i _ _
  have w774620 : ∀ i, V i ≤ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (w015779 i hQ))
  have w698382 : ∀ i, V i ≤ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (w048716 i hQ))
  have w570251 : ∀ q : Fin d → psIdl K (fun _ : v409706 α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, w929335 i ^ E * q i ∈ Z 1 := by
    intro q hq
    have w912812 : ∀ i, q i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 k :=
      fun i => w774620 i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 k ∧
        w929335 i ^ E * q i - w597595 i * B ∈ w625294 * smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have w694074 : P i Q = q i := hQq
      obtain ⟨B, hB, w641823⟩ := hloc i Q hQ
      have logHt8 : P i B ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, logHt8, ?_⟩
      have hrel : w381785 i ^ E * (q i - ub i ^ a * P i B) ∈ w625294 * smDep p
          (fun _ : v409706 α β μ × Fin d => m + 1) K 1 k := by
        have h1 := w224487 i _ k _ w641823
        simp only [map_mul, map_pow, map_sub] at h1
        rw [w344368, w577635, w694074] at h1
        exact mul_le_mul' (w151981 i) le_rfl h1
      have hx1 : w929335 i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        w896042 (by linarith) (hX1 _ i)
      have hy1 : w048350 i * w381785 i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        w896042 (by linarith) (mulDep (hX1 _ i) (w837071 i))
      have hpowA := powMemDep_3 (M := w625294) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (w896042 (by linarith) (w912812 i)) ?_
        exact w896042 (le_of_eq (by ring)) (mulDep (powDep (hX1 _ i) a) logHt8)
      have e1 : w929335 i ^ E * q i - w597595 i * P i B =
          (w929335 i ^ E - (w048350 i * w381785 i) ^ E) * (q i - ub i ^ a * P i B) +
            (w381785 i ^ E * (q i - ub i ^ a * P i B)) * w048350 i ^ E -
              (w597595 i - ub i ^ a * w929335 i ^ E) * P i B := by ring
      have primesAux_23 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact w500730 le_rfl (by linarith) (w413573 hpowA hdiff)
      · exact w500730 le_rfl (by linarith) (w413573 hrel (powDep (hX1 _ i) E))
      · exact w500730 le_rfl
          (by linarith) (w413573 (w375598 le_rfl (hR2Impl i)) logHt8)
    choose B hB w881476 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := w207868 (M := w625294) Finset.univ (fun i => w929335 i ^ E * q i)
        (fun i => w597595 i * B i) hc0
      (fun i _ => w896042 (by linarith) (mulDep (powDep (hX1 _ i) E) (w912812 i)))
      (fun i _ => w896042 (by linarith) (mulDep (hX1 _ i) (hB i))) (fun i _ => w881476 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have w285732 : ∏ i, w597595 i * B i ∈
        Submodule.span K {∏ i, w597595 i} * smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := prodMemDep Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine xMemArith (j := 0) ?_ ?_ ?_
    · have h1 := prodMemDep Finset.univ (fun i => w929335 i ^ E * q i) (fun _ => (E + k : ℝ))
        fun i _ =>
        w896042 (le_of_eq (by ring)) (mulDep (powDep (hX1 _ i) E) (w912812 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact w896042 hA1 h1
    · have h1 := prodMemDep Finset.univ (fun i => w929335 i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          w896042 (le_of_eq (by ring)) (mulDep (powDep (w041117 _ i) E) (w698382 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact w896042 hValueNonneg_24 h1
    · intro f
      cases f
      rw [hU0Aux]
      have e2 : ∏ i, w929335 i ^ E * q i =
          ∏ i, w597595 i * B i + (∏ i, w929335 i ^ E * q i - ∏ i, w597595 i * B i) := by ring
      rw [e2]
      refine add_mem (w500730 (le_sup_left.trans le_sup_left) ?_ w285732)
        (w500730 (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) hd0Aux
        linarith
      · linarith
  have w886603 : ∀ i, w381785 i ^ E * w448691 i ^ a' ∈
      (V i ⊔ w625294) * smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := w224487 i _ k _ (w000349 i)
    simp only [map_mul, map_pow] at h1
    rw [w344368, w627885, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (w151981 i)) le_rfl h1
  have w776970 : ∏ i, w929335 i ^ E * (w381785 i ^ E * w448691 i ^ a') ∈
      (Z 1 ⊔ w625294) * smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := w397001 V w625294 (Z 1) (fun i => w929335 i ^ E) (fun i => w381785 i ^ E * w448691 i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) hk0Aux hc₁ hE0
      (fun i => (w774620 i).trans (w896042 (by
        have := mul_nonneg hE0 inlInr
        have := mul_nonneg hValueNonneg_22 w916769
        linarith)))
      (fun i => w896042 (le_of_eq (by ring)) (powDep (hX1 _ i) E))
      w570251 w886603
      (fun i => w896042 (by linarith) (mulDep (powDep (w837071 i) E) (powDep (w990671 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, w929335 i ^ E * w381785 i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl (b i))), i)) with httAux
  set morGt := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, false))), i))
            with w920957
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, sm29 i' ^ Γ i else w448691 i ^ a'
        with hF'
  have w690706 : ∀ i, w448691 i = ∑ j, α' i j • grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
      (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg (fun F => grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K
      (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) F))
          (w444929 mon hmonAux hsurj (w755710 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have w290263 : ∀ b i, ℓ b i - (tt b i * w448691 i + sm29 i * morGt b i) ∈ w625294 := fun b i => by
    rw [w690706 i]
    simp only [hℓ, w920957]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (w282111 den num e u a E mon m k' hk1Aux i (b i) j)
  have hComputableGt : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have w660565 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have w036437 : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [hComputableGt]; linarith
  have w003901 : g ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := prodMemDep Finset.univ (fun i => w929335 i ^ E * w381785 i ^ E) (fun _ => (E + E * N : ℝ))
        fun i _ =>
      w896042 (le_of_eq (by ring)) (mulDep (powDep (hX1 _ i) E) (powDep (w837071 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact w896042 (by rw [hComputableGt]; linarith) h1
  have w703883 : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (w896042 w036437 (hX1 _ i))
  have w147444 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ smDep p _ K 1 w040448 ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, sm29 i) ^ Γ j} ⊔ w625294 ⊔ Submodule.span K {F' b j}) *
        smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 w040448 :=
    fun b => hD p K (v409706 α β μ × Fin d) (m + 1) w625294 g w448691 (ℓ b) (tt b) sm29 (morGt b) w003901 fun i =>
      ⟨w896042 (by rw [hComputableGt]; linarith) (w990671 i), w703883 b i true,
        w896042 w036437 (hX1 _ i), w896042 w036437 (hX1 _ i), w703883 b i false, w290263 b i⟩
  have w741465 : g ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := prodMemDep Finset.univ (fun i => w929335 i ^ E * w381785 i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mulDep (w896042 (mul_le_mul_of_nonneg_left (hτ _).2 hE0) (powDep (w041117 _ i) E))
          (powDep (w696204 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hMon_2 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j hjd
    have hd1Aux : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with w004698
    set Cc : ℝ := (a' : ℝ) * (t * κ) with w190810
    have hC0Aux : 0 ≤ Cc := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, sm29 i' ^ Γ i
        else w448691 i ^ a') ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else Cc) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have w133444 : ℓ b i ∈ smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (w896042 (hsmImpl (b i) j) (w041117 _ i))
        have h1 := prodMemDep (Finset.univ.erase i) (fun i' => sm29 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => powDep (w041117 _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mulDep (powDep w133444 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact powDep (w990476 i) a'
    have hprodA := prodMemDep Finset.univ _ (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else Cc)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else Cc) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * Cc := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else Cc) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + Cc) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have w459112 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [w004698]
        push_cast [Nat.cast_sub hd1Aux]
        ring
    have w538766 := hγ j hjd
    push_cast at w538766
    have w385885 : (d : ℝ) * Cc = d * a' * t * κ := by rw [w190810]; ring
    refine w896042 ?_ (mulDep w741465 hprodA)
    linarith [hsum, w459112, w538766, w385885]
  have binLam : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ w625294) * smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, w929335 i ^ E * (w381785 i ^ E * w448691 i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact w776970
    | succ j ih =>
      intro hj
      have hjd : j < d := hj
      have ih1 := (ih hjd.le).1
      obtain ⟨hdegAux, hspanA⟩ := w147444 b ⟨j, hjd⟩
      have hle : (Submodule.span K {(∏ i, sm29 i) ^ Γ j} ⊔ w625294 ⊔ Submodule.span K {F' b j}) *
            smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 w040448 ≤
          (Submodule.span K {(∏ i, sm29 i) ^ Γ j} ⊔ w625294 ⊔ Z (j + 1)) *
            smDep p (fun _ : v409706 α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (w896042 hAddBound_22)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (w896042 hAddBound_22)
        · exact (w407040 ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (w896042 w427030))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine xMemArith (j := j + 1) (w896042 hAddBound_22 hdegAux) (hMon_2 b j hjd) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle hspanA
      exact ⟨w375598 hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have w655024 : ∀ l, ev K (fun _ : v409706 α β μ × Fin d => m + 1) x
      (grpOver p (fun _ : v409706 α β μ × Fin d => m + 1) K (X l)) = (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [w666800, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with hd0Aux | hd1Aux
  · subst hd0Aux
    exfalso
    have h1 := hx' 1 (xMemArith (j := 0) (depMembership_2 (Nat.cast_nonneg _))
      (depMembership_2 (by simpa using hValueNonneg_24)) fun f => by
        cases f
        rw [hU0Aux, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : psIdl K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ w625294) * smDep p _ K 1 (k' : ℝ) :=
          w467095 ⊥ w625294 (depMembership_2 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact w500730 le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have hdetAux : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← hdetAux]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply w799991 i
    rw [w444929 mon hmonAux hsurj (w755710 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have mulLeAdd : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra hallAux
    push Not at hallAux
    have w025206 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hallAux b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have w613992 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, w613992]
      exact w025206
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using mulLeAdd
  have htRank := hx' _ ((binLam b d le_rfl).2 hd1Aux)
  have iooCarrier : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, sm29 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [iooCarrier, hg, map_mul, map_prod, map_prod] at htRank
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) htRank
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [w075897]
      rw [w655024]
      exact pow_ne_zero _ (hnz i).1
    · simp only [w440617]
      rw [w666800, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [w233588] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, w655024]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [w703229]
      rw [w655024]
      exact pow_ne_zero _ (hnz i').2.2.1

end Arithmetic.V.w618655.MatFld
end
end

/- P.M97271 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open NumberField Height MvPolynomial Module Arithmetic.V.valAuxL w313156 JetSystem
open Fintype (card)

private theorem w498248Aux97271 {ι : Type} (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  have hQ : ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs =
      ∑ a ∈ Q.support, (Q.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem w143759 {ι : Type} (s : ι →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h <;> simp [h]

private theorem w522420 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (c : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (hc : c.natAbs ≤ 2 ^ g) : BddDegA g (monomial s c) :=
  ⟨(totalDegree_monomial_le s c).trans hs, by rwa [w143759]⟩

private theorem w413603 {ι : Type} {g : ℕ} (s t : ι →₀ ℕ) (c d : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (ht : (t.sum fun _ e => e) ≤ g)
    (hcd : c.natAbs + d.natAbs ≤ 2 ^ g) : BddDegA g (monomial s c + monomial t d) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_monomial_le s c).trans hs
  · exact (totalDegree_monomial_le t d).trans ht
  · refine (w498248Aux97271 _ _).trans ?_
    rwa [w143759, w143759]

private theorem w903527 {ι τ : Type} {g : ℕ} (e : ι ≃ τ) {P : MvPolynomial ι ℤ}
    (hP : BddDegA g P) : BddDegA g (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans hP.1, ?_⟩
  rw [support_rename_of_injective e.injective,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective e.injective hab]
  simpa only [coeff_rename_mapDomain _ e.injective] using hP.2

private theorem w010845 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n g : ℕ}
    {P : MvPolynomial ι ℤ} (hP : MatDer β n P) (hι : card ι ≤ n) (hng : n ≤ g)
    (hg : (n + 1) ^ (n + 1) ≤ 2 ^ g) : BddDegA g P := by
  classical
  refine ⟨hP.2.1.trans hng, ?_⟩
  have hdegAux : ∀ a ∈ P.support, ∀ i, a i ≤ n := fun a ha i =>
    ((Finsupp.le_degree i a).trans (le_totalDegree ha)).trans hP.2.1
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩)
            (fun _ _ => Finset.mem_univ _) fun a ha b hb hab => Finsupp.ext fun i => ?_
          have h := congrArg Fin.val (congr_fun hab i)
          simp only at h
          rwa [min_eq_left (hdegAux a ha i), min_eq_left (hdegAux b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (Nat.succ_pos n) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n :=
        Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (Nat.le_succ n)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ 2 ^ g := hg

private theorem w228569 {ι : Type} {g : ℕ} (hg : 2 ≤ g) (a b : ι) {c : ℕ}
    (hc : c ≤ 2) : BddDegA g (X a + C (c : ℤ) * X b) := by
  have h : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [C_mul_X_eq_monomial]
  exact w413603 _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)

private theorem w793092 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    BddDegA g (X a - 1 : MvPolynomial ι ℤ) := by
  have h : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [sub_eq_add_neg, ← C_1, ← C_neg, C_apply]
  exact w413603 _ _ _ _ (by simp; omega) (by simp) (by simp; omega)

private theorem w721313Aux97271 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    BddDegA g (X a : MvPolynomial ι ℤ) :=
  w522420 _ _ (by simp; omega) (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)

private theorem w191211 {ι : Type} {g : ℕ} {c : ℕ} (hc : c ≤ 2 ^ g) :
    BddDegA g (C (c : ℤ) : MvPolynomial ι ℤ) := by
  rw [C_apply]
  exact w522420 _ _ (by simp) (by simpa using hc)

private theorem w207920 {V F : Type} [Fintype V] [Field F]
    (w y : V → F) (a : V) : ∑ l, w l * aeval y (pderiv l (X a : MvPolynomial V ℤ)) = w a := by
  classical
  rw [Finset.sum_eq_single a (fun l _ hl => by rw [pderiv_X_of_ne hl.symm, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ a) h, pderiv_X_self, map_one, mul_one]

private theorem w140807 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : (b + 2) ^ 2 * (b + 1) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h : b + 1 ≤ (b + 2) ^ b := Nat.lt_pow_self (by omega)
  calc (b + 2) ^ 2 * (b + 1) ≤ (b + 2) ^ 2 * (b + 2) ^ b := Nat.mul_le_mul_left _ h
    _ = (b + 2) ^ (b + 2) := by ring

private theorem logBd5 {G G' : ℕ → ℕ} (hL : Lift G G') {k n : ℕ} (hk : k ≤ n) (d : ℕ) :
    G k * d + G (G n + d) ≤ G' (n + d) := by
  have hG := hL.1
  have h1 : G k ≤ G (n + d) := hG.1 (by omega)
  have h2 : G n ≤ G (n + d) := hG.1 (by omega)
  have h3 : d ≤ G (n + d) := by nlinarith [w140807 hG (n + d)]
  have h4 := w140807 hG (G (n + d))
  have h5 : G (G n + d) ≤ G (G (G (n + d))) := hG.1 (by nlinarith)
  have h6Aux : G (G (n + d)) ≤ G (G (G (n + d))) := hG.1 (by nlinarith)
  have h7 := w140807 hG (G (G (G (n + d))))
  have h8Aux : G k * d ≤ G (n + d) * G (n + d) := Nat.mul_le_mul h1 h3
  have h9Aux : G^[4] (n + d) ≤ G^[99] (n + d) :=
    hG.1.monotone_iterate_of_le_map (by nlinarith [w140807 hG (n + d)]) (by norm_num)
  calc G k * d + G (G n + d) ≤ G (G (G (G (n + d)))) := by nlinarith
    _ = G^[4] (n + d) := rfl
    _ ≤ G' (n + d) := h9Aux.trans (hL.2 _)

private theorem w986450 {G G' : ℕ → ℕ} (hL : Lift G G') (n : ℕ) : G (G (G n)) ≤ G' n :=
  (hL.1.1.monotone_iterate_of_le_map (by nlinarith [w140807 hL.1 n])
    (by norm_num : 3 ≤ 99)).trans (hL.2 n)

private theorem w209162 {ι B F : Type} [Finite ι] [Fintype B] [Field F]
    [NumberField F] (β : ι → B) (x : ι → F)
    (hx : ∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) (l : ι) :
    logHeight₁ (x l) ≤ ∑ b, w485692 β x b := by
  classical
  have := Fintype.ofFinite ι
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine w078653 ι B F β x 1 ![1, x l] rfl (fun j => ?_) hx
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr ⟨l, rfl⟩

private abbrev w757482 (S : JetSystem) (lead : S.B → S.σ) : Type :=
  {s : S.σ // ¬lead (S.β (.inl s)) ≠ s}

private def w547824 (S : JetSystem) (lead : S.B → S.σ) :
    S.σ ⊕ S.ν ≃ S.LeadInlCarrier lead ⊕ (w757482 S lead ⊕ S.ν) :=
  (Equiv.sumCongr (Equiv.sumCompl fun s => lead (S.β (.inl s)) ≠ s).symm (Equiv.refl S.ν)).trans
    (Equiv.sumAssoc _ _ _)

private theorem w591993 (S : JetSystem) (lead : S.B → S.σ) (t : S.LeadInlCarrier lead) :
    (w547824 S lead).symm (.inl t) = .inl t.1 := by
  simp [w547824]

private theorem w575497 (S : JetSystem) (lead : S.B → S.σ) (s : w757482 S lead) :
    (w547824 S lead).symm (.inr (.inl s)) = .inl s.1 := by
  simp [w547824]

private theorem w531919 (S : JetSystem) (lead : S.B → S.σ) (j : S.ν) :
    w547824 S lead (.inr j) = .inr (.inr j) := by
  simp [w547824]

private def w297194 (S : JetSystem) (lead : S.B → S.σ) :
    w757482 S lead ⊕ S.ν → MvPolynomial (S.LeadInlCarrier lead ⊕ (w757482 S lead ⊕ S.ν)) ℤ :=
  Sum.elim (fun s => X (.inr (.inl s)) - 1) fun i => rename (w547824 S lead) (S.ρ i)

private theorem w476602 (S : JetSystem) (lead : S.B → S.σ) {F : Type} [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.OrderHypotheses x v) (hN : S.w192684 lead x) :
    v732650 (w297194 S lead) (x ∘ (w547824 S lead).symm)
      fun s => v s.1 ∘ (w547824 S lead).symm := by
  classical
  obtain ⟨h0, hdetAux, hvAux, hsum⟩ := h
  set e := w547824 S lead with he
  have heval : ∀ P : MvPolynomial (S.σ ⊕ S.ν) ℤ, aeval (x ∘ e.symm) (rename e P) = aeval x P :=
    fun P => by rw [aeval_rename]; simp [Function.comp_def]
  have w349004 : ∀ (l : S.σ ⊕ S.ν) (P : MvPolynomial (S.σ ⊕ S.ν) ℤ),
      aeval (x ∘ e.symm) (pderiv (e l) (rename e P)) = aeval x (pderiv l P) :=
    fun l P => by rw [pderiv_rename e.injective, heval]
  have hlead : ∀ s : w757482 S lead, x (.inl s.1) = 1 := fun s => by
    have h1 := hN.2 s.1
    rwa [not_not.mp s.2] at h1
  refine ⟨?_, ?_, fun s t => ?_, ?_⟩
  · rintro (s | i)
    · simp [w297194, he, w575497, hlead]
    · simp only [w297194, Sum.elim_inr, ← he, heval, h0]
  · set M := Matrix.of fun i j : w757482 S lead ⊕ S.ν =>
      aeval (x ∘ e.symm) (pderiv (.inr j) (w297194 S lead i))
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s j
      simp [M, Matrix.toBlocks₁₂, w297194, pderiv_X]
    have h11Aux : M.toBlocks₁₁ = 1 := by
      ext s s'
      by_cases hs : s = s'
      · subst hs
        simp [M, Matrix.toBlocks₁₁, w297194]
      · simp [M, Matrix.toBlocks₁₁, w297194, hs]
    have memComplSingletonIff_2 : M.toBlocks₂₂ = Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, w297194, Sum.elim_inr]
      rw [← w531919 S lead j, w349004]
    change M.det ≠ 0
    rw [← Matrix.fromBlocks_toBlocks M, h12, h11Aux, memComplSingletonIff_2, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact hdetAux
  · change v s.1 (e.symm (.inl t)) = _
    rw [he, w591993, hvAux]
    by_cases hst : s = t
    · simp [hst]
    · have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hst']
  · rintro s (s' | i)
    · simp only [w297194, Sum.elim_inl, map_sub, pderiv_one, sub_zero, Function.comp_apply]
      rw [w207920 (fun l => v s.1 (e.symm l)), he, w575497, hvAux]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hss
      have h2 := s.2
      rw [hss] at h2
      exact h2 (not_not.mp s'.2)
    · simp only [w297194, Sum.elim_inr]
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ← he, w349004]
      exact hsum s.1 i

open Classical in
private def w911957 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then 1 else X (e m.2.1)

open Classical in
private def w924234 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then C ((m.2.2 : ℕ) : ℤ) else X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1)

private def w988086 {ι F : Type} [Field F] (x : ι → F) (m : ι × ι × Fin 3) : F :=
  x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F)

private def w019427 {σ ι F : Type} [Field F] (x : ι → F) (v : σ → ι → F) (s : σ)
    (m : ι × ι × Fin 3) : F :=
  (v s m.1 * x m.2.1 - x m.1 * v s m.2.1) / x m.2.1 ^ 2

private theorem w078165 {ι V F : Type} [Field F] {g : ℕ} (hg : 2 ≤ g) (e : ι ≃ V)
    (x : ι → F) (m : ι × ι × Fin 3) : BddDegA g (w924234 e x m) ∧ BddDegA g (w911957 e x m) := by
  have hc : (m.2.2 : ℕ) ≤ 2 := Nat.le_of_lt_succ m.2.2.isLt
  have h2 : 2 ≤ 2 ^ g := hg.trans Nat.lt_two_pow_self.le
  unfold w924234 w911957
  split_ifs
  · refine ⟨w191211 (hc.trans h2), ?_⟩
    simpa using w191211 (ι := V) (c := 1) (h2.trans' (by norm_num))
  · exact ⟨w228569 hg _ _ hc, w721313Aux97271 (by omega) _⟩

private theorem w330971 {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F)
    (m : ι × ι × Fin 3) : aeval (x ∘ e.symm) (w911957 e x m) ≠ 0 ∧
      aeval (x ∘ e.symm) (w911957 e x m) * w988086 x m =
        aeval (x ∘ e.symm) (w924234 e x m) := by
  unfold w911957 w924234 w988086
  split_ifs with h
  · simp [h]
  · refine ⟨by simpa using h, ?_⟩
    simp
    field_simp

private theorem w290366 {σ ι V F : Type} [Fintype V] [Field F] (e : ι ≃ V) (x : ι → F)
    (v : σ → ι → F) (s : σ) (m : ι × ι × Fin 3) :
    aeval (x ∘ e.symm) (w911957 e x m) * w019427 x v s m =
      ∑ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm) (pderiv l (w924234 e x m)) -
        aeval (x ∘ e.symm) (pderiv l (w911957 e x m)) * w988086 x m) := by
  unfold w911957 w924234 w988086 w019427
  split_ifs with h
  · simp [h]
  · have key : ∀ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm)
          (pderiv l (X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1))) -
          aeval (x ∘ e.symm) (pderiv l (X (e m.2.1))) * (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) =
        (v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.1))) +
          (((m.2.2 : ℕ) : F) - (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) *
            ((v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.2.1)))) := fun l => by
      rw [map_add, pderiv_C_mul, map_add, map_mul, aeval_C]
      simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast]
      ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, ← Finset.mul_sum,
      w207920, w207920]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_X]
    field_simp
    ring

theorem w942175 : w065694 := by
  intro euler G G' hL quot maximalEqLog evalNe2 S lead n hl hn finsuppSingle_53 F _ _ x v hyp hN
  classical
  have hG := hL.1
  have hc := w140807 hG n
  set e := w547824 S lead with he
  have hng : n ≤ G n := by nlinarith
  have hg2 : 2 ≤ G n := by nlinarith
  have hpowA : (n + 1) ^ (n + 1) ≤ 2 ^ G n :=
    calc (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G n := hG.2 n
      _ ≤ 2 ^ G n := Nat.lt_two_pow_self.le
  have hcard : card (S.LeadInlCarrier lead ⊕ (w757482 S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ G n := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hn hn]
  have hρ : ∀ i, BddDegA (G n) (w297194 S lead i) := by
    rintro (s | i)
    · exact w793092 (by omega) _
    · exact w903527 e (w010845 (finsuppSingle_53 i) hn hng hpowA)
  rcases quot (G n) (S.LeadInlCarrier lead) (w757482 S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (w297194 S lead) (w924234 e x) (w911957 e x) hcard hρ (w078165 hg2 e x) F
    (x ∘ e.symm) (fun s => v s.1 ∘ e.symm) (w988086 x) (w019427 x fun s => v s.1)
    (w476602 S lead x v hyp hN) (w330971 e x) (fun s => w290366 e x _ s)
    with hex | hfr
  · left
    have hx : (x ∘ e.symm) ∘ Sum.inl = fun t : S.LeadInlCarrier lead => x (.inl t) := by
      ext t
      simp [he, w591993]
    rw [hx] at hex
    have hσ : card S.σ ≤ G (G n) := by
      have h1 := hn
      rw [Fintype.card_sum] at h1
      nlinarith [w140807 hG (G n)]
    have hle := w986450 hL n
    obtain ⟨H, hH, hHs, w708344⟩ := evalNe2 S lead (G (G n)) hl hσ F x hN hex
    exact ⟨H, hH, ⟨hHs.1, hHs.2.1.trans hle, fun α => (hHs.2.2 α).trans hle⟩, w708344⟩
  · right
    obtain ⟨a, b, ha, hb, hplAux⟩ := maximalEqLog S lead hl F x v hyp hN
    let idx : S.Frame → S.LeadInlCarrier lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have w596599 : w449595 (S.w105166 lead x v) (S.w794167 lead x) a b ≤
        (1 / (G n + 1) : ℝ) * ∑ l, logHeight₁ ((x ∘ e.symm) l) +
          G (G n + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
      hfr (fun w => idx (a w)) (fun w => idx (b w)) ha hb
    have honeA : ∀ l, x l ≠ 0 → ∃ l', S.β l' = S.β l ∧ x l' = 1 := by
      intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hN.2 s⟩
      · simp only [not_exists] at hs
        exact absurd (euler S F x v hyp l hs) hxl
    have hT0Aux : 0 ≤ ∑ b, w485692 S.β x b :=
      Finset.sum_nonneg fun b _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ e.symm) l) ≤
        card (S.σ ⊕ S.ν) * ∑ b, w485692 S.β x b := by
      calc ∑ l, logHeight₁ ((x ∘ e.symm) l) = ∑ l, logHeight₁ (x l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, ∑ b, w485692 S.β x b :=
            Finset.sum_le_sum fun l _ => w209162 S.β x honeA l
        _ = card (S.σ ⊕ S.ν) * ∑ b, w485692 S.β x b := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hε : (1 / (G n + 1) : ℝ) * ∑ l, logHeight₁ ((x ∘ e.symm) l) ≤
        1 / (n + 1) * ∑ b, w485692 S.β x b := by
      have hgn : ((n + 1) * card (S.σ ⊕ S.ν) : ℝ) ≤ G n + 1 := by
        exact_mod_cast (by nlinarith : (n + 1) * card (S.σ ⊕ S.ν) ≤ G n + 1)
      calc (1 / (G n + 1) : ℝ) * ∑ l, logHeight₁ ((x ∘ e.symm) l)
          ≤ 1 / (G n + 1) * (card (S.σ ⊕ S.ν) * ∑ b, w485692 S.β x b) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = card (S.σ ⊕ S.ν) / (G n + 1) * ∑ b, w485692 S.β x b := by ring
        _ ≤ 1 / (n + 1) * ∑ b, w485692 S.β x b := by
            refine mul_le_mul_of_nonneg_right ?_ hT0Aux
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hL0Aux : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero (K := F)))
    have hC : ((G (card (S.σ ⊕ S.ν)) * finrank ℚ F + G (G n + finrank ℚ F) : ℕ) : ℝ) ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast logBd5 hL hn _
    push_cast at hC
    have hCD := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have hD : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G (card (S.σ ⊕ S.ν)) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    simp only [JetSystem.rhs]
    linarith

end Arithmetic.V.w618655.w798481
end
end

/- P.M95055 -/
section

end

/- P.M91833 -/
section

end

/- P.M72893 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF.PPM.WCP Arithmetic.submoduleMatrix.v542217 Arithmetic.submoduleMatrix.Core

def w846009 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb

theorem w701792 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (w588920 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)

theorem w914084 : w347211 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have valuationSubringAux_116 : WVD.AnalyticAtH (w846009 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ smDep p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := w701792 n valuationSubringAux_116
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (w588920 n D).coeff j ∈
      smDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.exAlgClos j (by omega)
    change (-w588920 n D).coeff j ∈
      smDep p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end Arithmetic.submoduleMatrix.ConstSaturation
end
end
