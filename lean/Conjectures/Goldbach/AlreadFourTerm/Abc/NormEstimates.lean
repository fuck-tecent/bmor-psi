import Conjectures.Goldbach.AlreadFourTerm.Abc.LimitDecomposition
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinatesChange
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M05968 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
open ContainsSpecialLinearNumField
theorem ContainsSpecialLinearNumField.tensorProductMemAdjoin {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)
theorem hkOneLeCast : ArithConstantTupleCond := by
  intro h1f _ mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u g τ γ x p _ N y' hA hρ hu hp hN _ hy
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := intermediateFieldPos (s := s) hk
  have hNBound_7 : 3 ≤ intermediateFieldAux_2 k s * N := (intermediateFieldBound_6 hk dvdRflAlg).trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvPolyGt k = k * k + k := by rw [mvPolyGt]; ring
  have hkkImpl : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ φ n s k ρ u p ofNatH hρ hu
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n),
    r = fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n,
    U = fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hρ hp hN hy
  have hπ := mulNegOfNegOfPos_5 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hu hp hN hy
  have hcp := mulNegOfNegOfPos_6 h1f ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u p N y' hp hN hy
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg g τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hU]
  have hm : ∀ j, (max6 k s (j + 1) N : ℝ) ≤ mvPolyBound k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (valuePos_24 hk j) inlInr).le
  have hprodA : ∀ (j : ℕ) (P : Fin (max6 k s (j + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n),
      (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U j) →
      ∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, supEq_3]
    refine depBound_3 ?_ (powLeDep (infLeLeftNullLe j) _ (prodMemPow hP))
    have h1 := mul_le_mul_of_nonneg_right (mulBoundAux_25 (s := s) hk (j + 1)) inlInr.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvPolyGt k by linarith) (by linarith) (mul_pos (valuePos_24 hk j) inlInr).le
    linarith
  have hI : sm15 p (ResGeo.PFC p) n k r ≤ smDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine ContainsSpecialLinearNumField.tensorProductMemAdjoin (ev (ResGeo.PFC p) (fun _ : κ => n) r) fun a ha => depBound_3 ?_ (supEq_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) fun _ : ι => n, (∀ a, P a ∈ submodSubfield_8 p n k r τ γ U i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s), R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ VecPow p (subgroupAux_11 ι κ φ n s) N y' (sgElim κ n x i) from
    fun i P hP R h1 h2 => submodSubfieldIffDep.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Impl
  subst hij
  have hs : 0 < s := i.pos
  have hNe2 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs i.2.le) inlInr.le
  have hqm : mvPolyGt k * max6 k s (i + 1) N + intermediateFieldIoc_2 k s (i + 1) * N ≤ intermediateFieldIoc_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (valuePos_40 hk).le
    rw [addEq_93 i.2]
    linarith
  have hOT : (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (hprodA i P hP) hR2Impl) (by linarith)
  refine qMemSubmodSubfield_2 (submodSubfieldIffDep.2 ⟨hOT, hCutEqMin i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hplAux, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplAux
  obtain ⟨hDLeG, submonoidAux⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have matrixAux_61 : g i f ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastEq : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 submonoidAux
  have hCastLeEq : (g i f : ℝ) ≤ k := Nat.cast_le.2 matrixAux_61
  show _ ∈ VecPow p (subgroupAux_11 ι κ φ n s) N y' (((subgroupElim_3 κ n x i ⊓ sections κ n i) ⊓ natAddZeta κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (x.2.2.1 i f) + intermediateFieldAux_2 k s)))
  rw [submodSubfieldEq_2, submodSubfieldEq_2, submodSubfieldEq_2, hDLeG]
  obtain ⟨Z₀, dependsOnAux_13⟩ : ∃ Z₀, Z₀ = VecPow p (subgroupAux_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ⊔ VecPow p (subgroupAux_11 ι κ φ n s) N y' (sections κ n i) ⊔
    VecPow p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n) ⊔ VecPow p (subgroupAux_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldAux_2 k s))) := ⟨_, rfl⟩
  have aevalEqAeval : VecPow p (subgroupAux_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ≤ Z₀ :=
    dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftEq_2 : VecPow p (subgroupAux_11 ι κ φ n s) N y' (sections κ n i) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftEq : VecPow p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : VecPow p (subgroupAux_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldAux_2 k s))) ≤ Z₀ := dependsOnAux_13 ▸ le_sup_right
  rw [← dependsOnAux_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supId (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (supId (κ := κ) (φ := φ) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * intermediateFieldAux_2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, max6 k s (a + 1) N := ⟨_, rfl⟩
  have b1A : 3 * intermediateFieldAux_2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2A : (b : ℝ) ≤ 3 * intermediateFieldAux_2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * intermediateFieldAux_2 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * mvPolyBound k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (rangeLeMul hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvPolyBound k s (i + 1) * N < max6 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := mulLeAdd_8 hk i.2
  have s2 := lamBound_18 hk i.2
  have hMulLeMulOfNonnegRightEq_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightEq_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, max6 k s (i + 1) N = E + b + c := by
    have : b + c ≤ max6 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ max6 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨max6 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (max6 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraAux_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0A : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U i) * smDep p _ _ 1 k) ^
      max6 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine pSExpand (y := k * k) ?_ hI ((nullBound_3 i).trans (depBound_3 hkkImpl)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact depBound_3 (mul_le_mul_of_nonneg_right hCastLeEq (by linarith)) (powDep (supEq_3.1 (logDetGt i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : maxIntermediateField k s (i + 1) (g i f) = g i f * (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s := by
        rw [maxIntermediateField, maxAux_7, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s by linarith) hOneLeCastEq
        linarith
      have := submodSubfieldIffDep.2 (hπ i f (maxIntermediateField k s (i + 1) (g i f)) (g i f * E) _ _ (le_max_left _ _) (by
        have h1 : (mvPolyBound k s (i + 1) - 2 * mvPolyBound k s i - 4 * intermediateFieldAux_2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeEq subalgebraAux_4) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submodSubfieldEq_2] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 valueNonpos this
    · rw [sm15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine ContainsSpecialLinearNumField.tensorProductMemAdjoin (ev (ResGeo.PFC p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupp3.1 (powLeDep_2 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupp.1 (powLeDep inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := submodSubfieldIffDep.2 (hY i a _ _ (by linarith) (mulDep (supEq_3.2 hC) hR2Impl) (by push_cast; linarith))
      rw [submodSubfieldEq_2] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftEq_2 hLeSupOfLeLeftEq this
    · rw [hc]
      refine nullLeZ (fun a => max6 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ smDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine depBound_3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkImpl c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mulDep (hprodA j P' hP') hR2Impl) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (supId p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJA => ?_)).1 (hLeSupOfLeLeftEq_2 (submodSubfieldIffDep.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalEqAeval (submodSubfieldBound_2 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ (⟨j, hjs⟩ : Fin s))) (intermediateFieldIoc k s (i + 1) * N) := depIffSupp.2 fun a ha =>
          (suppLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (depIffSupp.1 hR1 a ha)
        refine depBound_3 ?_ (mulDep ((hS J hJA).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (intermediateFieldBound_4 hk (show j + 1 < i + 1 by omega) i.2) inlInr.le
        show _ ≤ intermediateFieldIoc k s (j + 1) * N
        linarith
      · refine depBound_3 ?_ (mulDep (hS J hJA).2.1 hR2Impl)
        have := mul_le_mul_of_nonneg_right (leInductionBaseLe hk (show j + 1 ≤ i from hj) i.2.le) inlInr.le
        show _ ≤ intermediateFieldIoc_2 k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)
end Arithmetic.ConstTuple
end
end
/- P.M79082 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open ContainsSpecialLinearNumField
namespace PlaceA
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}
def bottomA (l : L) (h : 0 < dep l) : inrE dep := ⟨(l, 0), h⟩
theorem aevalEqEqBottom (l : L) (h : 0 < dep l) : (aevalId p dep K l).coeff 0 = X (bottomA l h) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos h
theorem depEq_35 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    algIndepEqZero dep K (wittVec2 p K y) (X (bottomA l h)) = (y l : psIdl K dep) + X (bottomA l h) := by
  rw [algIndepEqZero, Pt.wittVecE4, depEqCoeff]
  show ((wittVec2 p (psIdl K dep) y + aevalId p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, wittVecE8, aevalEqEqBottom l h]
theorem evalMemSubmodDep_2 {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* psIdl K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : psIdl K dep) ∈ smDep3 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : psIdl K dep) ∈ smDep3 p dep K ω 1 := by
  have mul : ∀ {Q : psIdl K dep} (R : psIdl K dep), Q ∈ smDep3 p dep K ω 1 → Q * R ∈ smDep3 p dep K ω 1 := fun R hQ => by
    simpa using mulDep4 hQ (depIffSupp3.2 fun a _ => degNonneg hω a : R ∈ smDep3 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : psIdl K dep) =
        (ψ F - ((eval g F : ℤ) : psIdl K dep)) * ψ (X l) + (ψ (X l) - (g l : psIdl K dep)) * ((eval g F : ℤ) : psIdl K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))
theorem depMembership_13 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottomA l h) ^ p ^ m) ^ j : psIdl K dep) ∈ smDep2 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SigDep.depDep2 (p := p) (K := K) (ω := ω) (bottomA l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * natBd p (bottomA l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powDep2 (e ▸ h1) j
theorem powMemSubmodDep [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : psIdl K dep} (h : algIndepEqZero dep K y Q ∈ smDep3 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : psIdl K dep) : R * Q ^ a * R' ∈ smDep4 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mulDep5 hω ?_ _
  rw [smDep4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDep.qDep2 (powDep5 h a) (by rwa [mul_one])
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}
theorem subgroupMemSubmodDep {T : Finset (sgA ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : sgA ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    algIndepEqZero (subgroupAux_11 ι κ φ (m + 1) s) _ (wittVec2 p _ y) (supId p (m + 1) (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) ∈ smDep3 p _ _ (valLtOne2 T) 1 := by
  refine evalMemSubmodDep_2 (SigDep.valNonneg21 T)
    ((((algIndepEqZero (subgroupAux_11 ι κ φ (m + 1) s) _ (wittVec2 p _ y)).comp ((supId p (m + 1)).comp
      (grpOver p (fun _ : ι => m + 1) (ResGeo.PFC p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < subgroupAux_11 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : supId (κ := κ) (φ := φ) (s := s) p (m + 1) ((aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l).coeff 0) =
      X (bottomA _ h0) := by
    rw [aevalEqEqBottom l (Nat.succ_pos m)]
    exact rename_X _ _
  have e3A : ((y (.inl l) : ℤ) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) p m) _
  show algIndepEqZero (subgroupAux_11 ι κ φ (m + 1) s) _ (wittVec2 p _ y) (supId p (m + 1) (grpOver p (fun _ : ι => m + 1) (ResGeo.PFC p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, grpOver, aeval_X, map_pow, map_pow, e2, depEq_35, Nat.add_sub_cancel, add_pow_char_pow, e3A,
    (add_sub_cancel_left)]
  have := SigDep.qDep5 (depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := valLtOne2 T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, valLtOne2, if_pos (hT l)] at this
end PlaceA
open PlaceA
theorem sizedSupLeSupRight_2 : CardMvPolyCond_7 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ ofNatH ofNat2 _ z ρ u p _ N y' hu _ _ hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have idealEq_2 : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold subgroupAux_11; split <;> omega))
  have logDetGt := (mvPolyCastRingHom ι κ φ (m + 1) s k (fun _ => 0) u p ofNatH (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : sgA ι κ φ s → ℤ => subgroupMemSubmodDep (p := p) (m := m) (T := subgroupAux_10 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [subgroupAux_10]) y (u i f)
  generalize supId (κ := κ) (φ := φ) (s := s) p (m + 1) (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at logDetGt iU ⊢
  have h0 : 0 < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hSubfieldEq_8 := fun y => depEq_35 (p := p) (K := ResGeo.PFC p) y _ h0
  have hDepMembershipEq := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipEq
  generalize (X (bottomA _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) = π at hSubfieldEq_8 hDepMembershipEq
  have hBottomEqBy : π ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (hDepMembershipEq 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  refine submodSubfieldIffDep.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submodSubfieldEq_2, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ smDep5 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (mulDep (powDep hBottomEqBy j) (powDep (Submodule.sub_mem _ logDetGt hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldAux_2 k s) * N < j
  · refine Submodule.mem_sup_right (submodSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealEq_2 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, depE9, mul_assoc]
    refine SigDep.mulSmDep (SigDep.valNonneg21 _)
      (SigDep.qDep2 (SigDep.qDep5 (hDepMembershipEq _ j)) ?_) _
    rwa [valLtOne2, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : sgA ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ smDep4 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y)
          (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) := fun y e => by
      have h1 := SigDep.qDep5 (hDepMembershipEq (valLtOne2 (subgroupAux_10 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, valLtOne2, if_pos (by simp [subgroupAux_10])] at h1
      refine powMemSubmodDep (SigDep.valNonneg21 _) ?_ ?_ _ _
      · rw [map_sub, hSubfieldEq_8, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ VecPow p (subgroupAux_11 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s))) := fun g =>
      submodSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealEq_2 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [eisensteinSeriesUpperHalfPlane]))⟩
    refine Submodule.mem_sup_left (qMemSubmodSubfield_2 (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow g
end Arithmetic.ConstTuple
end
end
/- P.M78817 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
namespace OfDvdSumNonposTheory
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
theorem addEq_540 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
theorem finsuppEq_92 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjH dep) :
    idlEqP p (valLtOne2 T) a = (Finsupp.weight (dep3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsuppEqPow (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp
theorem depFinsupp2 {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : inrE dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : inrE dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WVD.MulSubgroups.mvPEqMap2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
theorem pMembership_6 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WVD.mvP14 K fun v => -(w v : ℤ)).F 0 := WVD.mvPIffSupp.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen
section saGt
variable {σ : Type}
theorem finsupp16 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem finsuppEq_36 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end saGt
section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
def depAux_75 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n
variable {p} in
theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  unfold subgroupAux_11; split <;> omega
variable (φ s) in
def subfieldSubgroup_3 (ρ : κ → MvPolynomial ι ℤ) : Pt p (Bool × κ) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) := fun toAffPt =>
  if toAffPt.1 then aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ toAffPt.2) -
      aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
  else aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
theorem depSubfield {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 1 m (aevalId p dep (ResGeo.PFC p) l) := by
  have h := depMem3 (p := p) (K := ResGeo.PFC p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h
theorem depSubgroup_2 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (toAffPt : Bool × κ) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n Finset.univ) (k : ℤ) m (subfieldSubgroup_3 φ s p ρ toAffPt) := by
  have hm : Monotone (dep4 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n Finset.univ).F := WVD.monotoneMvP _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (depSubfield (τ := sgA ι κ φ s) (dep := subgroupAux_11 ι κ φ n s) p (.inr (.inl toAffPt.2)) rfl m).mono hm hk'
  unfold subfieldSubgroup_3
  split_ifs
  · have hr := ArFm.totalEval hm zero_le_one
      (fun l => depSubfield (τ := sgA ι κ φ s) (dep := subgroupAux_11 ι κ φ n s) p (.inl l) rfl m) (hρ toAffPt.2)
    rw [sub_eq_add_neg]
    exact (hr.ofeqA (by ring)).add hy.exAlgClos
  · exact hy
end subgroupElim_2
section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ) in
def univFilter_12 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = false
variable (κ) in
def EsImpl : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = true
theorem aevalEqEqElimInr_4 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = X (⟨(l, j), hj⟩ : inrE dep) := by
  simp only [aevalId, WittVector.coeff_mk]; exact dif_pos hj
theorem aevalEqEqZero_8 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = 0 := by
  simp only [aevalId, WittVector.coeff_mk]; exact dif_neg hj
theorem subfieldGtDep {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE dep => -(dep3 p n Finset.univ v : ℤ)) (-1) m
      (aevalId p dep (ResGeo.PFC p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalEqEqElimInr_4 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(dep3 p n Finset.univ (⟨(l, j), hj⟩ : inrE dep) : ℤ) := by
      simp [dep3, hl]
    rw [hw]; exact WVD.mvPMem2 _ _
  · rw [aevalEqEqZero_8 p l hj]; exact zero_mem _
theorem subfieldSubgroupMemSubfield_2 (ρ : κ → MvPolynomial ι ℤ) (v : inrE (depAux_75 κ n)) :
    (subfieldSubgroup_3 φ s p ρ v.1.1).coeff v.1.2 ∈
      (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ φ n s) =>
        -(dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(dep3 p n (univFilter_12 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < subgroupAux_11 ι κ φ n s (.inr (.inl c)) := hj
    have hc : (subfieldSubgroup_3 φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ φ n s)) :=
      aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ univFilter_12 κ := by simp [univFilter_12]
    have h2 : (.inr (.inl c) : sgA ι κ φ s) ∈ subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ := by simp [subgroupAux_29]
    have hw : (dep3 p n (univFilter_12 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ) =
        dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ φ n s)) := by
      simp only [dep3]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact WVD.mvPMem2 _ _
  · have hw : (dep3 p n (univFilter_12 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ) = 0 := by simp [dep3, univFilter_12]
    rw [hw]; exact pMembership_6 _ _
theorem monotoneDep_2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) : Monotone (dep10 dep (ResGeo.PFC p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WVD.monotoneMvP _ h (AddSubgroup.mem_comap.1 hP))
theorem pMemDep_5 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) dep) : P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (pMembership_6 _ _)
variable {p} in
theorem subfieldSubgroupMemDep_2 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (v : inrE (depAux_75 κ n)) :
    (subfieldSubgroup_3 φ s p ρ v.1.1).coeff v.1.2 ∈
      (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i)
        (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(dep3 p n (EsImpl κ) v : ℤ)) := by
  set y := wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have hmI := monotoneDep_2 p (n := n) (dep := subgroupAux_11 ι κ φ n s) (subgroupAux_10 (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (dep3 p n (EsImpl κ) (⟨((false, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ) = 0 := by simp [dep3, EsImpl]
    rw [hw]; exact pMemDep_5 p _ _ _
  · have hU : ∀ l : sgA ι κ φ s, l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ i → subgroupAux_11 ι κ φ n s l = n →
        WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) l -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y l) := fun l hl hd => by
      have h := depMem9 (p := p) (K := ResGeo.PFC p) (dep := subgroupAux_11 ι κ φ n s) (n := n)
        (subgroupAux_10 (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have hmapAux : ∀ l, Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y l =
        ((eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [Pt.map, hy, wittVec2]
    have h3 : aeval (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m)) (ρ c) =
        Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m)) =
          wittVec2 p _ (fun m => eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => hmapAux (.inl m)
      rw [e1, ArFm.evalEqEval6, hmapAux]
      rfl
    have hsub := ArFm.evalAux10 hmI (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m))
      (u := fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m))
      (fun m => by rw [hmapAux]; exact ArFm.wittVec34 _)
      (fun m => hU (.inl m) (by simp [subgroupAux_10]) rfl) (ρ c)
    have hE : WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (subfieldSubgroup_3 φ s p ρ (true, c)) := by
      have e : subfieldSubgroup_3 φ s p ρ (true, c) =
          (aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
            aeval (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
          aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [subgroupAux_10]) rfl).exAlgClos
    have hw : (-(dep3 p n (EsImpl κ) (⟨((true, c), j), hj⟩ : inrE (depAux_75 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [dep3, EsImpl, depAux_75]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split
section depAux_154
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ n) in
def sinA : Pt p κ (psIdl (ResGeo.PFC p) (depAux_75 κ n)) := fun c =>
  aevalId p (depAux_75 κ n) (ResGeo.PFC p) (false, c) + aevalId p (depAux_75 κ n) (ResGeo.PFC p) (true, c)
theorem finsuppEq_63 (B : ProjH (fun _ : κ => n)) (a : ProjH (depAux_75 κ n))
    (ha : a ∈ (ev (ResGeo.PFC p) (fun _ : κ => n) (sinA κ n p) (monomial B 1)).support) :
    Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (dep3 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : inrE (depAux_75 κ n) → ℤ) (c : ResGeo.PFC p),
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (depAux_75 κ n)) c ∈ (WVD.mvP14 (ResGeo.PFC p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c
  apply le_antisymm
  · have hV : ∀ c m, WVD.AnalyticAtH (dep4 p (depAux_75 κ n) (ResGeo.PFC p) n Finset.univ) 1 m (sinA κ n p c) :=
      fun c m => (depSubfield p (τ := Bool × κ) (dep := depAux_75 κ n) (false, c) rfl m).add
        (depSubfield p (τ := Bool × κ) (dep := depAux_75 κ n) (true, c) rfl m)
    have h := depFinsupp2 (dep4 p (depAux_75 κ n) (ResGeo.PFC p) n Finset.univ) (hK _)
      (fun v : inrE (fun _ : κ => n) => (dep3 p n Finset.univ v : ℤ)) (sinA κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (dep3 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [WVD.finsupp2, WVD.finsupp2] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_75 κ n) => -(dep3 p n Finset.univ v : ℤ))
        (-1) m (sinA κ n p c) :=
      fun c m => (subfieldGtDep p (τ := Bool × κ) (dep := depAux_75 κ n) (false, c) rfl m).add
        (subfieldGtDep p (τ := Bool × κ) (dep := depAux_75 κ n) (true, c) rfl m)
    have h := depFinsupp2 (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_75 κ n) => -(dep3 p n Finset.univ v : ℤ)) (hK _)
      (fun v : inrE (fun _ : κ => n) => -(dep3 p n Finset.univ v : ℤ)) (sinA κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(dep3 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [finsupp16, finsupp16] at h2
    exact_mod_cast neg_le_neg_iff.1 h2
theorem subfieldEqSupEq_2 (ρ : κ → MvPolynomial ι ℤ) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 φ s p ρ) (ev (ResGeo.PFC p) (fun _ : κ => n) (sinA κ n p) (monomial B 1)) =
      supId (κ := κ) (φ := φ) (s := s) p n (ev (ResGeo.PFC p) (fun _ : κ => n)
        (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : psIdl (ResGeo.PFC p) (depAux_75 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
    (ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) : psIdl (ResGeo.PFC p) (depAux_75 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s))
  let ε : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
    (supId (ι := ι) (κ := κ) (φ := φ) (s := s) p n : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (aevalId p (depAux_75 κ n) (ResGeo.PFC p) (b, c))) =
      WittVector.truncate n (subfieldSubgroup_3 φ s p ρ (b, c)) := fun b =>
    wittVecE2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aevalId p (fun _ : ι => n) (ResGeo.PFC p) m) =
      aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [aevalEqEqElimInr_4 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ φ n s) (.inl m) (show j < subgroupAux_11 ι κ φ n s (.inl m) from hjm)]
      show rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : inrE (fun _ : ι => n)) : psIdl (ResGeo.PFC p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [aevalEqEqZero_8 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqZero_8 p (dep := subgroupAux_11 ι κ φ n s) (.inl m) (show ¬ j < subgroupAux_11 ι κ φ n s (.inl m) from hjm), map_zero]
  have htrAux : WittVector.truncate n (WittVector.map σ (sinA κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))) := by
    rw [ArFm.mvP7, funext hε, sinA, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) +
      (aeval (fun m => aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
        aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrAux
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end depAux_154
section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
theorem subfieldSubfieldSubgroup_3 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjH (depAux_75 κ n)) :
    ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (monomial a 1) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 (k * idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := depFinsupp2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (dep4 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_75 κ n) => (k : ℤ) * (dep3 p n Finset.univ v : ℤ)) (subfieldSubgroup_3 (n := n) φ s p ρ) (fun v => by
      have h1 := (depSubgroup_2 (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (dep3 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [dep3, depAux_75]
      rw [e]; exact h1) a
  rw [finsuppEq_36] at h
  refine depIffSupp.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [WVD.finsupp2] at h2
  have h3 : (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : idlEqP p (1 : sgA ι κ φ s → ℝ) b = idlEqP p (valLtOne2 (Finset.univ : Finset (sgA ι κ φ s))) b := by
    congr 1; funext l; simp [valLtOne2]
  rw [e1, finsuppEq_92 (p := p) (dep := subgroupAux_11 ι κ φ n s) (n := n) (addBound_32 hn) Finset.univ b, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring
theorem subfieldSubfieldSubgroup_4 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : ProjH (depAux_75 κ n)) :
    ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (monomial a 1) ∈
      smDep3 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (idlEqP p (valLtOne2 (univFilter_12 κ)) a) := by
  have h := depFinsupp2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ φ n s) =>
      -(dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_75 κ n) => -(dep3 p n (univFilter_12 κ) v : ℤ)) (subfieldSubgroup_3 (n := n) φ s p ρ) (subfieldSubgroupMemSubfield_2 p ρ) a
  rw [finsupp16] at h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_12 κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_92 (p := p) (dep := subgroupAux_11 ι κ φ n s) (n := n) (addBound_32 hn) _ b, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_12 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_12 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
variable {p} in
theorem subgroupSubfield_3 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (a : ProjH (depAux_75 κ n)) :
    algIndepEqZero (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) (monomial a 1)) ∈
      smDep3 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (idlEqP p (valLtOne2 (EsImpl κ)) a) := by
  have h := depFinsupp2 (K := ResGeo.PFC p) (dep := depAux_75 κ n) (dep10 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := φ) κ i)
      (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => pMemDep_5 p _ _ _) (fun v : inrE (depAux_75 κ n) => -(dep3 p n (EsImpl κ) v : ℤ)) (subfieldSubgroup_3 (n := n) φ s p ρ)
    (subfieldSubgroupMemDep_2 hn z ρ u i g) a
  rw [finsupp16] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h' b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (EsImpl κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (subgroupAux_10 (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_92 (p := p) (dep := subgroupAux_11 ι κ φ n s) (n := n) (addBound_32 hn) _ b, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (EsImpl κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (EsImpl κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono
section main
open APF.PPM (sm6)
theorem qMemDep_11 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : sm6 (IhCases τ V)) (l : List (sm6 (IhCases τ V)))
    {q : smDep5 p dep (ResGeo.PFC p) N} (h₀ : q ∈ smSm3 p dep N y x₀) (h : ∀ x ∈ l, q ∈ smSm3 p dep N y x) :
    q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ smSm3 p dep N y x ⊓ smSm3 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩
theorem mulEqSupp2 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main
end OfDvdSumNonposTheory
open OfDvdSumNonposTheory in
theorem sizedSupLeSupRight : CardMvPolyCond_6 := by
  intro hcongAux_6 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (sgA ι κ φ s)) l, 0 ≤ valLtOne2 T l := fun T l => by unfold valLtOne2; split_ifs <;> norm_num
  have hmodAux : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (addBound_32 hn l))
  rw [← subfieldEqSupEq_2 p ρ B, mulEqSupp2 _ _ A (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _ : κ => n) (sinA κ n p) (monomial B 1) with hG
  set σ := ev (ResGeo.PFC p) (depAux_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) with hσ
  have hdegAux : ∀ a ∈ G.support, idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p 1 B := fun a ha => by
    have e1 : idlEqP p (1 : κ → ℝ) B = idlEqP p (valLtOne2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valLtOne2]
    rw [e1, finsuppEq_92 (p := p) (dep := depAux_75 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppEq_92 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppEq_63 p B a ha]
  have hOT : ∀ S : Finset (ProjH (depAux_75 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ smDep5 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup_3 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha)] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y' (.inl ())))
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldAux_2 k s * N) := by
    refine hcongAux_6 p (subgroupAux_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (intermediateFieldAux_2 k s * N)
      (fun l _ => hmodAux _ l) subset_rfl ?_
    have h0 : wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittVec2, eisensteinSeriesUpperHalfPlane]
    rw [h0, depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Aux := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_4 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ smDep7 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldAux_2 k s * N) :=
      depIffSupp5.2 fun b hb => ha2Aux.trans_le (depIffSupp3.1 h1 b hb)
    have h3 := mulDep6 h2 (depIffSupp3.2 fun b _ => degNonneg (hω _) b : A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecA : ∀ g : ι → Fin (trEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inr (i, g)))))
          (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldAux_2 k s * N) := by
    intro g
    refine hcongAux_6 p (subgroupAux_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * intermediateFieldAux_2 k s * N) (fun l _ => hmodAux _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Aux, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit : idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a =
        idlEqP p (valLtOne2 (univFilter_12 κ)) a + idlEqP p (valLtOne2 (EsImpl κ)) a := by
      rw [← addEq_540]; congr 1; funext toAffPt
      rcases toAffPt with ⟨b, c⟩; cases b <;> simp [valLtOne2, univFilter_12, EsImpl]
    have hE : 2 * intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (EsImpl κ)) a := by
      have := hdegAux a ha1Aux; push_neg at ha2Aux; linarith
    have h1 := subgroupSubfield_3 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (wittVec2 p (ResGeo.PFC p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (valLtOne2 (subgroupAux_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldAux_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb => hE.trans_le (depIffSupp3.1 h1 b hb))
    have h3 := mulDep5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsSuppBelow
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (sections κ n i) ⊔ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold sections
  refine qMemDep_11 p _ N y' _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA g
end Arithmetic.ConstTuple
end
end
/- P.M20729 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section lists
theorem sumEq_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]
theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]
theorem univEq_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _
end lists
section specIdentity
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}
theorem comapNonneg (h1 : MvPolyAlgNumbers) (x x' : sm6 (IhCases ι V)) : 0 ≤ comapA p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1
theorem comapEqZero (h1 : MvPolyAlgNumbers) {x x' : sm6 (IhCases ι V)} (h : smSm3 p dep N y x' ≤ smSm3 p dep N y x) :
    comapA p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h
theorem comapBound_4 (h1 : MvPolyAlgNumbers) (x x' x'' : sm6 (IhCases ι V)) :
    comapA p dep N y x x'' ≤ comapA p dep N y x x' + comapA p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1
theorem comapBound_3 (h1 : MvPolyAlgNumbers) (x x' x'' : sm6 (IhCases ι V)) :
    comapA p dep N y x (x' ⊓ x'') ≤ comapA p dep N y x x' + comapA p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1
theorem depBound_16 (h1f : PrimeDepCond_5) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    smSm3 p dep N y (.atom (.t v T θ)) ≤ smSm3 p dep N y (.atom (.t w T' θ)) := by
  show (smDep4 dep _ (wittVec2 p _ (y v)) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
    (smDep4 dep _ (wittVec2 p _ (y w)) (valLtOne2 T') (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)
theorem depBound_15 {x₀ b : sm6 (IhCases ι V)} {l : List (sm6 (IhCases ι V))} (hb : b ∈ l) :
    smSm3 p dep N y (sm6.sm45 x₀ l) ≤ smSm3 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ t) ≤ smSm3 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)
theorem sumLeRel {r : SmRules ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, comapA p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sumEq_80 r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => comapA p dep N y r.S f.P + comapA p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR
end specIdentity
section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
private theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u <;> simp [subgroupAux_11] <;> omega
theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : sgA ι κ φ s) ∈ (subgroupAux_10 κ i : Finset (sgA ι κ φ s)) := by
  simp [subgroupAux_10]
theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupAux_10 κ j : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10] at hl ⊢
  exact hl.trans h
theorem subgroupInclusion_2 (i : Fin s) : (subgroupAux_29 κ : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10, subgroupAux_29] at hl ⊢
def subgroupMvPoly {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    sgA ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0
def sg22 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    sgA ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0
theorem evalEqSubgroup {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : sgA ι κ φ s) :
    eval (fun a => w (e.symm a)) (subgroupMvPoly e ρ u i l) = sg22 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [subgroupMvPoly, sg22] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]
theorem inrSubgroup (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : sgA ι κ φ s) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = sg22 ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [eisensteinSeriesUpperHalfPlane, sg22]; split_ifs <;> rfl)
theorem subgroupAux_46 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : sgA ι κ φ s) :
    sg22 ρ u i z l ≡ eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [sg22, eisensteinSeriesUpperHalfPlane]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _
theorem inrInl_14 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) (hl : l ∈ (subgroupAux_10 κ j : Finset (sgA ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [subgroupAux_10] at hl; simp [eisensteinSeriesUpperHalfPlane, hl, hl.trans h])
theorem inlInr_42 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : sgA ι κ φ s) (hl : l ∈ (subgroupAux_29 κ : Finset (sgA ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ()) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [subgroupAux_29] at hl <;> rfl
theorem elimTraceEnd_6 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    {v w : elim6 ι s (trEnd ι n s k)} {l : sgA ι κ φ s}
    (h : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (addBound_32 hn l))
end spec
section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
theorem depBoundSubgroupInclusion (h1f : PrimeDepCond_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ}
    (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i : Fin s) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y' (natAddZeta (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion_2 i) (fun l hl => elimTraceEnd_6 hn hy (inlInr_42 z ρ u i l hl))
theorem depBoundSubgroupInclusion_2 (h1f : PrimeDepCond_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ}
    (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion h) (fun l hl => elimTraceEnd_6 hn hy (inrInl_14 z ρ u h l hl))
theorem constantSizeCUnfold_2 (h1f : PrimeDepCond_5) (h2 : C2Impl) (h11Aux : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hsk : s ≤ k)
    (hι : Fintype.card ι ≤ k) (hn : 0 < n) (hnk : n ≤ k) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : constantSizeC k < p) {N : ℝ} (hN : (constantSizeC k : ℝ) ≤ N)
    {y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (hy : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    smSm3 p (subgroupAux_11 ι κ φ n s) N y' (sections (ι := ι) (φ := φ) (k := k) κ n i) ≤
      smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) := by
  obtain ⟨-, hθ, -, -, hE, -, -⟩ := h11Aux k s hk hsk
  have hR : (0 : ℝ) < constantSizeC k := by unfold constantSizeC; positivity
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecA : arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s) < p := lt_trans (hE _ _ hι hnk).1 hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldAux_7 k s : ℕ) : ℝ) * (intermediateFieldAux_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldAux_2 k s ≤ intermediateFieldAux_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  have hdegAux : ∀ l, (subgroupMvPoly (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [subgroupMvPoly, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [subgroupMvPoly]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPoly]
  intro q hq
  change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
    (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inl i)))) (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N)
  have hQ : (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s)) →
      (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
        (wittVec2 p (ResGeo.PFC p) fun l => eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (valLtOne2 (subgroupAux_10 κ i))
        (intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N) := by
    intro ω hω
    let g : ι → Fin (trEnd ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hSc4 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have htRank : ∀ l, eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) =
        eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [inrSubgroup, hSc4]
      exact evalEqSubgroup (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    unfold sections at hq
    have hmem := depBound_15 (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g, by simp, rfl⟩) hq
    change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) ∈ smDep4 (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
      (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inr (i, g))))) (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) at hmem
    have h3 := h1f p (subgroupAux_11 ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (subgroupAux_10 κ i) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l]
        rw [htRank]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (addBound_32 hn l))) subset_rfl hmem
    rwa [show 2 * intermediateFieldAux_2 k s * N = intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (intermediateFieldAux_7 k s) p hspecA (ResGeo.PFC p) (sgA ι κ φ s) (subgroupAux_11 ι κ φ n s)
    (subgroupMvPoly (Fintype.equivFin ι) ρ u i) k (subgroupAux_10 κ i) N (intermediateFieldAux_2 k s * N) (intermediateFieldAux_2 k s * N) q (addBound_32 hn) hdegAux
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (subgroupAux_11 ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (subgroupMvPoly (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (subgroupAux_10 κ i) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (subgroupMvPoly (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l]
  rw [evalEqSubgroup]
  exact ((subgroupAux_46 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (addBound_32 hn l))
end main
section valEqZero23
def constantSizeCAux (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCImpl k)
def eRImpl (k s : ℕ) : ℝ := 1 / ((constantSizeC k : ℝ) * (mvPolyBound k s 1 * eCImpl k))
private theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCImpl k := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCImpl
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))
theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold eCImpl
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith
private theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  rw [if_neg hj]
  apply mul_pos
  · unfold mvPolyGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Aux))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Aux 2)) _
theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolyGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)
end valEqZero23
theorem valuePosOneNeZero : evalDistinct_5 := by
  intro h1 h1f h2 h11Aux ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk z ρ u x p _ N y' dp dq hρ hu hp hN hPowBd4 hy hdpImpl
    hMatBd hR
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolyBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Aux : (0 : ℝ) < constantSizeC k := by unfold constantSizeC; positivity
  have hA : 0 ≤ constantSizeCAux k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ eRImpl k s := (one_div_pos.2 (mul_pos hR0Aux (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n ⟨j, h⟩) (sgElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact comapNonneg h1 _ _
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => comapEqZero h1 (depBoundSubgroupInclusion h1f hn hy i)
  have ext4 : ∀ i j : Fin s, j ≤ i → comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (submodSubgroup_2 κ n j) = 0 :=
    fun i j h => comapEqZero h1 (depBoundSubgroupInclusion_2 h1f hn hy h)
  have hSLeSubmodCompletion : ∀ i : Fin s, comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sections κ n i) = 0 :=
    fun i => comapEqZero h1 (constantSizeCUnfold_2 h1f h2 h11Aux hk hsk hι hn hnk hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYImpl i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3, dif_pos hjs, Finset.sum_range_succ]
      refine (comapBound_3 h1 _ _ _).trans ?_
      have h2' := comapBound_4 (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i)
        (submodSubgroup_2 κ n ⟨j, hjs⟩) (sgElim κ n x ⟨j, hjs⟩)
      rw [ext4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepA : ∀ i : Fin s, r i ≤ constantSizeCAux k * ∑ j ∈ Finset.range i, r j + eRImpl k s := by
    intro i
    rw [hrj i]
    have hRangeEqSumNonneg_2 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ sections κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSYImpl i, add_zero]
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSLeSubmodCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := comapNonneg (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ sections κ n i ⊓ natAddZeta κ n)
    have hClBallMem := comapNonneg (p := p) (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') h1 (submodSubgroup_2 κ n i) (sgElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hdpImpl]
      exact univEq_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ sections κ n i ⊓ natAddZeta κ n) + 1 / (constantSizeC k : ℝ) := by
      have h := sumLeRel (dep := subgroupAux_11 ι κ φ n s) (N := N) (y := y') (o := (.inl () : elim6 ι s (trEnd ι n s k)))
        (dp := dp) (R := (constantSizeC k : ℝ))
        (D := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ sections κ n i ⊓ natAddZeta κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf
          exact comapEqZero h1 (depBound_16 h1f (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairIdentity))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have hXAux_3 := hMatBd.2.1 i
    have hXAux_2 := hMatBd.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (hMatBd.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : mvPolyBound k s 1 ≤ mvPolyBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolyBound k s (i + 1) := valuePos_24 hk (by omega)
    have heAux : eCImpl k ≠ 0 := he.ne'
    have hOneLeC_3 : mvPolyBound k s 1 ≠ 0 := hc1.ne'
    have hR' : (constantSizeC k : ℝ) ≠ 0 := hR0Aux.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (sgElim κ n x i)
    set D := comapA p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ sections κ n i ⊓ natAddZeta κ n)
    set sr5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolyBound k s (i + 1)
    have h3 : c * eCImpl k * X ≤ c * (k : ℝ) ^ 2 / 3 * sr5 + 1 / (constantSizeC k : ℝ) := by
      have h4 : c * eCImpl k * X ≤ (S0 - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hClBallMem
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * sr5 := mul_le_mul hXAux_2 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * eCImpl k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCImpl k * (constantSizeCAux k * sr5 + eRImpl k s) = c * (k : ℝ) ^ 2 / 3 * sr5 + c / ((constantSizeC k : ℝ) * mvPolyBound k s 1) := by
      unfold constantSizeCAux eRImpl
      field_simp
    have e2 : 1 / (constantSizeC k : ℝ) ≤ c / ((constantSizeC k : ℝ) * mvPolyBound k s 1) := by
      rw [div_le_div_iff₀ hR0Aux (mul_pos hR0Aux hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExp4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + eRImpl k s ≤ (constantSizeCAux k + 2) ^ j * eRImpl k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ constantSizeCAux k * ∑ j' ∈ Finset.range j, r j' + eRImpl k s := hstepA ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ constantSizeCAux k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepA i
  have h6Aux := hExp4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by linarith : (0 : ℝ) ≤ constantSizeCAux k + 2)
  have bAux_3 : arTuple k s i / (constantSizeC k : ℝ) = (constantSizeCAux k + 2) ^ ((i : ℕ) + 1) * eRImpl k s := by
    unfold arTuple constantSizeCAux eRImpl
    rw [mul_one_div, div_div]
    ring
  rw [bAux_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]
end Arithmetic.ConstTuple
end
end
/- P.M01112 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
theorem oneLeConstantSizeC (k : ℕ) : 1 ≤ constantSizeC k := Nat.one_le_two_pow
def CardConstantSizeCCond_2 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ k < T.k ∧ T.k ≤ constantSizeC k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → EvalPairwise s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.RulesSumCond_2 p N y (fun v l => intHt (y v l) / J) → NullSF n s k p z ρ u g τ γ
theorem constantSizeCAux_5 (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), CardConstantSizeCCond_2 ι κ φ n s k) :
    CardConstantSizeCCond constantSizeC := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hwf, flagA⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M hJA hz hρ hu hM lam80
  have hPowEqOneLePow_4 := oneLeConstantSizeC k
  have hConstantSizeCEqBy : J₀ ≤ (J₀ + Q + 1) * constantSizeC k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) hPowEqOneLePow_4
    omega
  have hConstantSizeCEqMulLeMulRight : (Q + 1) * constantSizeC k ≤ (J₀ + Q + 1) * constantSizeC k := Nat.mul_le_mul_right _ (by omega)
  have hJ0Aux : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast hConstantSizeCEqBy) hJA
  have isCoprimeIdeal_4 : (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast hConstantSizeCEqMulLeMulRight) hJA
  have hLeTransEq_72 : (0 : ℝ) ≤ J := le_trans (by positivity) isCoprimeIdeal_4
  obtain ⟨T, hT, y, hV, hK⟩ := flagA Q J z ρ u g τ γ isCoprimeIdeal_4 ⟨hz, hρ, hu⟩
  obtain ⟨_, hkT, _⟩ := hwf T hT
  have hMulEq_354 : intHt M ≤ T.k * J :=
    le_trans lam80 (mul_le_mul_of_nonneg_right (by exact_mod_cast hkT.le) hLeTransEq_72)
  obtain ⟨p, hp, N, hPDvdM, hPowEqPoly, hN, hPowBd4, hr⟩ := hH T hT J hJ0Aux y hV M hM hMulEq_354
  exact ⟨p, hp, hPDvdM, lt_trans hkT hPowEqPoly, hK p N hPowEqPoly hN hPowBd4 hr⟩
end Arithmetic.ConstTuple
end
end
/- P.M29216 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
namespace DivLeDivOfNonnegLeftHQTheory
theorem valueEqZero_128 : intHt 0 = 0 := by simp [intHt]
theorem logBound_44 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    intHt (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have diffExp : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : intHt (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith
theorem valEqZero23 (h11Aux : ConstantSizeCIntermediateField) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ constantSizeC k ∧ 2 / (constantSizeC k : ℝ) ≤ eCImpl k / k ∧ eCImpl k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gBA d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := h11Aux k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ constantSizeC k := by exact_mod_cast oneLeConstantSizeC k
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eCImpl k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eCImpl; ring
  have logAux_152 : 0 ≤ Real.log (constantSizeC k : ℝ) := Real.log_nonneg hR1
  have hLog3 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (constantSizeC k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) logAux_152, mul_nonneg (by linarith : (0:ℝ) ≤ k) hLog3]
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ constantSizeC k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
theorem aevalEqCoeff {t R J : ℝ} (hJA : 0 ≤ J) (ht : 1 / R ≤ t) : intHt 0 ≤ (t - 1 / R) * J := by
  rw [valueEqZero_128]; exact mul_nonneg (by linarith) hJA
theorem hasDerivAtGtAeval {a τ t e R J : ℝ} (hJA : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJA
  linarith
theorem arrEq {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
theorem mulBoundAux_16 {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
theorem mulLeAck {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) hRLeJ hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith
theorem a4A {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left hJ0Aux hIdealEqPosOfNeZero hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith
theorem submodAux_50 {Q J : ℝ} (hJA : 0 ≤ J) : Q * intHt 0 ≤ J := by rw [valueEqZero_128, mul_zero]; exact hJA
theorem intermediateFieldBound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith
theorem valuationBound_18 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by nlinarith
  have hLtOfLtOfLeEq_12 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hLtOfLtOfLeEq_12 hIdealEqPosOfNeZero]; nlinarith
  have h1Impl : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0Aux
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6Aux : Q * R ≤ J := by nlinarith
  nlinarith
end DivLeDivOfNonnegLeftHQTheory
open DivLeDivOfNonnegLeftHQTheory in
theorem cardConstantSizeC_2 : CardMvPolyCond_18 := by
  intro mulNegOfNegOfPos h11Aux ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ x hJA hH hA hMvPEqK
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivEq, hL⟩ := valEqZero23 h11Aux (d := Fintype.card ι) (n := n) hk dvdRflAlg c1 ofNat2
  have hIdealEqPosOfNeZero : (0:ℝ) < constantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (constantSizeC k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (constantSizeC k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (constantSizeC k : ℝ) ≤ 2 / (constantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have hConstantSizeCEq : (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; nlinarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQPos : 0 < (Q + 1) * constantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have inl57 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ intHt (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hIdealEqBy
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (constantSizeC k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (constantSizeC k : ℝ) ≤ (subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (constantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBA (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change intHt (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l) ≤ ((subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact hasDerivAtGtAeval hJ0Aux (hz m).1 (hA2 m).1 he1
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact arrEq NNReal.coe_one hJ0Aux ((hu j j.2).1 f).2.2.2 hHQQ_5
    · by_cases hji : j ≤ i
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [hvAux]; exact hasDerivAtGtAeval hJ0Aux (hz m).1 (hA2 m).1 he1
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hvAux]; exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
    · exact mulLeAck (logBound_44 k (hgp gp m)) hL (hA2 m).1 (inl57 m) he2Impl hIdealEqPosOfNeZero hRLeJ
    · exact a4A NNReal.coe_one (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPos
        (hgp gp) (hρ c).1) hConstantSizeCEq hHQQ_5 hL hOneDivEq hRLeJ
    · exact a4A NNReal.coe_one (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPos
        (hgp gp) ((hu j j.2).1 f).1) hConstantSizeCEq hHQQ_5 hL hOneDivEq hRLeJ
    · by_cases hji : j ≤ i
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hvAux]; exact mulLeAck (logBound_44 k (hgp gp m)) hL (hA2 m).1 (inl57 m) he2Impl hIdealEqPosOfNeZero hRLeJ
      · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hvAux]; exact aevalEqCoeff hJ0Aux (htT _)
    · exact aevalEqCoeff hJ0Aux (htT _)
  · intro v hvAux l
    change (Q : ℝ) * intHt (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact submodAux_50 hJ0Aux
    · exact absurd rfl (hvAux i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ'
      · exact valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPos
          (hgp gp) (hρ c).1) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ'
      · exact valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPos
          (hgp gp) ((hu j j.2).1 f).1) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ'
      · by_cases hji : j ≤ i
        · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [hvAux]; exact intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ'
        · have hvAux : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [hvAux]; exact submodAux_50 hJ0Aux
      · exact submodAux_50 hJ0Aux
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = subgroupAux_14 (κ := κ) x l ∨ (subgroupAux_25 κ x i l = 0 ∧ eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact if_neg hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have hinAux := hMvPEqK i f hfi
      rw [le_div_iff₀ hIdealEqBy] at hinAux
      change 0 < eval z (u i f) ∧ J / (constantSizeC k : ℝ) ≤ intHt (eval z (u i f)) ∧
        2 * intHt (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, mulBoundAux_16 NNReal.coe_one hJ0Aux hf'.2.2.2 hHQQ_5⟩
      have : J / (constantSizeC k : ℝ) = 1 / (constantSizeC k : ℝ) * J := by ring
      rw [this]; exact hinAux
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))
end Arithmetic.ConstTuple
end
end
/- P.M11137 -/
section
namespace Arithmetic.E.MonicCond
open Arithmetic Arithmetic.E.PosMatSubD
theorem computableAux_105 (b : ℕ) : Computable (mBImpl b) := by
  have hdivAux : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (coeffEq (coeffEq Computable.id (computableGtC b)) (computableGtC 1)) (computableGtC 2)
  exact (coeffEqPrimrec ℕ _ _ (computableGtPow (computableGtC 4) hdivAux) (computableGtC 1)).2.2.2.2
theorem computableAux_51 : Computable inlA2 := coeffMemW (coeffEq Computable.id (computableGtC 1)) Computable.id
theorem computableAux_14 : Computable inlAux_6 := computableAux_105 boundedDegreeMvPoly_6
theorem computableAux_11 : Computable inlAux_18 := by
  have hm := computableAux_14
  have h1 : Computable fun l => 2 * inlAux_6 l := coeffMemW (computableGtC 2) hm
  have h2 : Computable fun l => 2 * (8 * (inlAux_6 l + 1) ^ 2 * (l + (isAdicIdeal2 + 2))) :=
    coeffMemW (computableGtC 2) (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow (coeffEq hm (computableGtC 1)) (computableGtC 2))) (coeffEq Computable.id (computableGtC (isAdicIdeal2 + 2))))
  exact keyRec ℕ inlA2 _ _ computableAux_51 h1 h2
theorem nBound_21 (N : ℕ) : N ≤ inlA2 N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)
theorem nBound_35 (S N : ℕ) : N ≤ inlAux_14 S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [inlAux_14, Function.iterate_succ_apply]
    exact (nBound_21 N).trans (ih _)
theorem addEqMax_3 (S N : ℕ) : inlAux_14 (S + 1) N = max N (inlAux_14 S (inlA2 N)) := by
  rw [max_eq_right ((nBound_21 N).trans (nBound_35 _ _)), inlAux_14, inlAux_14, Function.iterate_succ_apply]
end Arithmetic.E.MonicCond
end
/- P.M63528 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section arith
theorem factorialBoundLe (k : ℕ) : 2 ≤ constantSizeC k := by
  unfold constantSizeC
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
theorem powBoundAux_271 (k : ℕ) : 36 * k ^ 3 ≤ constantSizeC k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have exp148 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h4 : 6 + 3 * k ≤ 2 ^ (k + 4) := by omega
  have h5 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := Nat.lt_two_pow_self.le
  unfold constantSizeC
  calc 36 * k ^ 3 ≤ 2 ^ 6 * (2 ^ k) ^ 3 := Nat.mul_le_mul (by norm_num) h3
    _ = 2 ^ (6 + 3 * k) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (h4.trans h5)
private theorem arithmeticConstantTupleLt (k : ℕ) : (0 : ℝ) < constantSizeC k := by
  have := factorialBoundLe k
  exact_mod_cast (show 0 < constantSizeC k by omega)
theorem mulBoundAux_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / constantSizeC k ≤ eCImpl k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ constantSizeC k := by exact_mod_cast powBoundAux_271 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := arithmeticConstantTupleLt k
  have hk2Aux : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [eCImpl, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Aux]
  nlinarith
theorem valuePos_58 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < intermediateFieldAux_2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have he : 0 < eCImpl k := by unfold eCImpl; positivity
  have hc : 0 < mvPolyBound k s 1 := by
    unfold mvPolyBound
    rw [if_neg one_ne_zero]
    positivity
  unfold intermediateFieldAux_2
  positivity
end arith
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
theorem oneBound_99 (x : CardZModCond ι φ s k) (l : ι) : (maxSubgroup x l : ℝ) ≤ 1 := by
  have h2 := factorialBoundLe k
  have hx : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ constantSizeC k := max_le h2 hx.le
  simp only [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (arithmeticConstantTupleLt k)]
  exact_mod_cast hle
private theorem subgroupLeOne (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (subgroupAux_14 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
  · simp [subgroupAux_14]
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
theorem inlEq_20 (x : CardZModCond ι φ s k) (i : Fin s) (l : ι) : (subgroupAux_25 κ x i (.inl l) : ℝ) = maxSubgroup x l := by
  have hT : (Sum.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by simp [subgroupAux_10]
  simp only [subgroupAux_25, hT, ↓reduceIte]
  rfl
theorem reduceIteLe (x : CardZModCond ι φ s k) (i : Fin s) (l : sgA ι κ φ s) :
    (subgroupAux_25 κ x i l : ℝ) ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  by_cases h : l ∈ subgroupAux_10 κ i
  · simp only [subgroupAux_25, valLtOne2, h, ↓reduceIte]
    exact subgroupLeOne x l
  · simp [subgroupAux_25, valLtOne2, h]
theorem addEq_154 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : ProjH dep) :
    idlEqP p (fun l => τ l + c) b = idlEqP p τ b + c * idlEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring
omit [Fact p.Prime] in
theorem injectiveAux_53 : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : inrE (subgroupAux_11 ι κ φ n s) => u.1) h
  simp only [elimInrSubgroup, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
theorem finsuppMapDomain_2 (ω : sgA ι κ φ s → ℝ) (b : ProjH (fun _ : ι => n)) :
    idlEqP p ω (Finsupp.mapDomain (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) b) = idlEqP p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [idlEqP, Finsupp.weight_single]
    rfl
theorem supEq_9 {ω : sgA ι κ φ s → ℝ} {γ : ℝ} {P : psIdl (ResGeo.PFC p) (fun _ : ι => n)}
    (h : P ∈ smDep p _ (ResGeo.PFC p) (fun l => ω (.inl l)) γ) :
    supId (κ := κ) (φ := φ) (s := s) p n P ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  change a ∈ (rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injectiveAux_53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppMapDomain_2]
  exact depIffSupp.1 h b hb
theorem prodMemDep {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → psIdl K dep), (∀ a, Q a ∈ smDep p dep K ω γ) → ∏ a, Q a ∈ smDep p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powDep (Submodule.zero_mem (smDep p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh
end
theorem ltOfLtOfLeUnfold : CardPrimeCond_2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfoldEq_8 : 0 ≤ subEvalEq x i := by unfold subEvalEq; positivity
  have hExpEq_2 := mulBoundAux_62 hk
  have he : 0 ≤ eCImpl k := by unfold eCImpl; positivity
  have hfac : ∀ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (subEvalEq x i) := by
    intro a
    apply supEq_9
    refine depIffSupp.2 fun b hb => ?_
    have h1 : idlEqP p 1 b ≤ k := depIffSupp.1 (hP a).1 b hb
    have h2 : idlEqP p τ b ≤ γ i := depIffSupp.1 (hP a).2 b hb
    have hc : 0 ≤ eCImpl k / k + 3 / constantSizeC k := by unfold eCImpl; positivity
    have h3 : (eCImpl k / k + 3 / constantSizeC k) * idlEqP p 1 b ≤ (eCImpl k / k + 3 / constantSizeC k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have lamAux_86 : eCImpl k / k * k = eCImpl k := by field_simp
    have lamAux_87 : 3 / (constantSizeC k : ℝ) * k = 3 * k / constantSizeC k := by ring
    have h4 : (eCImpl k / k + 3 / constantSizeC k) * k = eCImpl k + 3 * k / constantSizeC k := by rw [add_mul, lamAux_86, lamAux_87]
    have h5 := hAevalNeZero_6 i
    have key : idlEqP p (fun l => τ l + (eCImpl k / k + 3 / constantSizeC k)) b ≤ subEvalEq x i := by
      rw [addEq_154]
      linarith
    refine (suppLeSumLe (fun l => ?_) b).trans key
    show (subgroupAux_25 κ x i (.inl l) : ℝ) ≤ _
    rw [inlEq_20]
    linarith [(hfτ l).2]
  have hprodA := prodMemDep m (fun a => supId (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SuppWt.qMemDep2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulDep hprodA hR'
  have hθ := valuePos_58 s hk
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLt k) hN
  have hmgAux := mul_le_mul_of_nonneg_right hm hUnfoldEq_8
  have hNBound_7 := mul_pos hθ hNpos
  refine depIffSupp4.2 fun a ha => ?_
  have hd := depIffSupp.1 hmul a ha
  unfold intermediateFieldAux_14
  nlinarith
end Arithmetic.ConstTuple
end
end
/- P.M56307 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
section hsAux_3
open WVD MvPolynomial
open scoped Polynomial
theorem constantCoeffEqZero_8 (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSm2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolyH w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolyH w (arTuple4 l M) H ∧
        ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [arTuple4] using PolyH.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polyH12, hQl, hQ⟩ := evalEqZero13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastAux_6, commuteAux_56, hs'', latticeCondM, castAux_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polyH12 hs' hM'
    obtain ⟨H', hHAux, hMulVecMulVecEq, hHHHs⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR lastAux_6 commuteAux_56 hs'' latticeCondM
    refine ⟨H * H', mul_ne_zero hH hHAux, ?_, fun τ ht hc h => ?_⟩
    · show PolyH w (2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact hAevalEqAlgebraMap_4.mul hMulVecMulVecEq
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (castAux_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]
end hsAux_3
section hsAux_4
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
theorem qEqZero_4 (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0 := by
  intro p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω
  have hMulEq_149 : arTuple4 (n * d) M < p := hAdjoinMembership
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := constantCoeffEqZero_8 (n * d) M (WVD.dep37 (p := p) (n := d) (k := K)) (rename ArFm.polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective ArFm.polyMvP3 ArFm.injInr3 (by simpa using h)))
    (ArFm.renameMemSupp Q) (ArFm.renameA hQ) (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hMulEq_149 hAevalEqAlgebraMap_4
  refine hH ?_
  rw [ArFm.gEqZero3 hMulEq_149 hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [ArFm.rename4]
    exact ArFm.rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
theorem coeffEq_3 : C2Impl := by
  unfold C2Impl
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I hI => ?_
  have hdegAux : D p K I Q ∈ smDep p dep K 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) →
      D p K I Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => depIffSupp5.2 fun a ha => by
    have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
    have h2 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a := suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith
  have h0 := qEqZero_4 d n M p hp K _ θ _ hθ hN (ArFm.depMemMul hn powerSeriesCoeff_13 hdegAux)
    fun ω h => ArFm.depMem17 hn ω (hind ω h)
  rw [← ArFm.evalE45 hn z, h0, map_zero]
end hsAux_4
end Arithmetic.ConstTuple
end
end
/- P.M35059 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open MvPolynomial
theorem valueNonneg_303 (c : ℤ) : 0 ≤ intHt c := Real.log_nonneg (le_max_left _ _)
theorem expHQ {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q) (h : (Q : ℝ) * intHt c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : intHt c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (intHt c)]
  have h2 : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (intHt c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1
theorem supportLePow_7 {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ k)
    (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) : F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι
theorem leTransMulNonneg : MvPolyCardCond_23 := by
  intro ι _ k Q B J F x hι hQ hx hS
  obtain ⟨hdegAux, hc⟩ := hS
  have hJA : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (valueNonneg_303 _)) (hc 0)
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ F.support, ∏ i, ((x i : ℝ)) ^ (d i) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h := hx i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := supportLePow_7 F hι hsum
  have hvAux : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, ((x i : ℝ)) ^ d i)]
          exact mul_le_mul (expHQ hQ (hc d)) (hmono d hd) (by positivity) (Real.exp_pos _).le
      _ = (F.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJA (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have diffExp : intHt (eval (fun m => (x m : ℤ)) F) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold intHt
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hvAux)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2A : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hNe7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2A
  have toNNRealSubm : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hNe7 toNNRealSubm, Real.log_mul n1 n2A, Real.log_pow, Real.log_pow, Real.log_exp] at diffExp
  have powBdA3 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have addLePow : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul powBdA3 addLePow]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0Aux (sub_nonneg.2 lc), la, lb, lc]
end Arithmetic.ConstTuple
end
end
/- P.M70011 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MatIsSymmCases
variable [Arithmetic.AbsCast.srA]
open RMA ExpectConst
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
theorem Arithmetic.AbsCast.dLeArith (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : c + 2 ≤ Arithmetic.AbsCast.srA.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, GaloisConjugateShifts d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', hAr2, box⟩ := Arithmetic.AbsCast.isRatBd hA h₀ 16 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    Arithmetic.AbsCast.evalEqDep 5 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 2 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 2 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s box ht hl boxAnti hJA hJ₁ anti y G R D hy hG hR hD
  clear hAddLeAr hAr2
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := arithmeticLeLam (zero_le_one.trans l₁) (by linarith)
  have scale : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have smMvP : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN s.srMem s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have expE : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN s.srMem s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, opTgt, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN s.srMem s.lam)) (hR.trans (scale (by norm_num)))
    (range.trans (expE.trans (scale (by norm_num)))) (hD.trans smMvP) (height.trans (hJA.trans smMvP))
  have pos : 0 < s.tiA 16 := anti.2.2.1 16
  have one : s.tiA 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.rNonneg hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.tiA 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.tiA 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.tiA 16 ≤ R + 3 * s.lam * s.t + s.tiA 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, cellA, ht', totalDegreeEqElim, mean⟩ := hw.inlBd hA pos (R' := r * s.tiA 16) (by nlinarith)
  rw [← lamEq_5 (zero_le_one.trans l₁)] at low cellA
  refine ⟨r, z₀, low, (lamEq_5 (zero_le_one.trans l₁) 16).symm ▸ high, fin, cellA, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [scale (show c + 1 ≤ c + C' + 1 by omega), scale (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w ((APF.RMA.box (y) (hiN s.srMem s.lam • G)))]
  · rw [AGG.resE] at hp
    linarith [dist_triangle (A.reduceFil p.1 z₀) (A.reduceFil p.1 w) ((APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G))),
      distBd3 p.1 z₀ w]
theorem Arithmetic.AbsCast.injectiveBound (hA : NumMap d C) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.boxSubmodZMod C₀ + 1) → MixRen) (σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)), A.IsFinGenerated z₀ →
    StepStep z₀ (s.polyMvP 16) (r * s.polyMvP 16) → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (boxMod2 ℚ ∘ σ) →
    A.IsFinGenerated (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    EvalGtNcard (s.tiA 21) fun p : sm12 C₀ s.J => Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : AlgClosZMod p.1) ≠ boxMod2 _ (σ v)) →
      dist (A.reduceFil p.1 (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ x))
        (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => g i • A.reduceFil p.1 z₀) σ x) ≤ s.tiA 21 := by
  filter_upwards [Arithmetic.AbsCast.sumLeD hA h₀ 21 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulLeLam_4 h₀,
    Arithmetic.AbsCast.cLeLam 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam (4 * C) (Arithmetic.AbsCast.mulLeSubring_5 C),
    Arithmetic.AbsCast.lamBd 1 16 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s fib sizes hl hC hJA hJ₁ anti r z₀ g σ fin cellA hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have one : (s.polyMvP 16 : ℝ) ≤ 1 := by rw [lamEq_5 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨powLeAck, ht⟩ := injectiveDataLeLog g hA pos fin cellA h
  refine ⟨powLeAck, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.polyMvP 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := labEq_3 g (σ := σ) hA pos fin cellA
  obtain ⟨E, hE, hH, hg⟩ := dataEq h h₁
  have sumR : E.sumR = 2 * r := by simp [hE, BinFm.Data.sumR, dataAux_2]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.polyMvP 16 : ℝ) * s.lam ^ 16 = 1 := by rw [lamEq_5 l₀.le]; exact lamEq_8 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (distLeMul_18 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [sumR, pow_succ']
    push_cast
    gcongr
  · rw [sumR, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end
end
end
