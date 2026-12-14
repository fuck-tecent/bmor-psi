import Conjectures.Goldbach.F2tChar2StrongGoldbach.BridgeBranchHelpers
import Conjectures.Goldbach.F2tChar2StrongGoldbach.ClearedBasisAndSpaces
import Conjectures.Goldbach.F2tChar2StrongGoldbach.F3MomentsEngine
import Conjectures.Goldbach.F2tChar2StrongGoldbach.HenselAndNormDiag
import Conjectures.Goldbach.F2tChar2StrongGoldbach.IntegralNormPoly
import Conjectures.Goldbach.F2tChar2StrongGoldbach.LaurentTowerDomain
import Conjectures.Goldbach.F2tChar2StrongGoldbach.ProductTowerPointEquiv
import Conjectures.Goldbach.F2tChar2StrongGoldbach.TowerHenselAndClearing

-- Adapted for this bundle from HayesCharacters.MovedTowerPointBoundBridge. See entry for licenses and changes.
-- Copyright (c) 2026 Ruiyi Zhang. Apache 2.0. Port by Changlong Du.
open Module Polynomial HayesCharacters HayesCharacters.LaurentTower HayesCharacters.PointBound
  HayesCharacters.TowerPointBound HayesCharacters.TowerPoints HayesCharacters.LangFiberCorrespondence
  HayesCharacters.MomentBounds
open scoped BigOperators

namespace HayesCharacters.MovedPointBound

noncomputable section
open Classical

set_option maxHeartbeats 4000000 in
theorem isUnit_det_of_eq {ι E : Type*} [Fintype ι] [DecidableEq ι] [Field E]
    {M₁ M₂ : Matrix ι ι E} (h : M₁ = M₂) (h2 : IsUnit M₂.det) : IsUnit M₁.det :=
  h ▸ h2

set_option maxHeartbeats 4000000 in
theorem iterWildAlgebra_map_baseMap_bridge {B : Type*} [CommRing B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B) :
    ∀ (s : ℕ) (c : B),
      (iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c) =
        (iterWildStage q hq u α β st0 s).baseMap c
  | 0, _ => rfl
  | s + 1, c => by
      let prev := iterWildStage q hq u α β st0 s
      let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
      change AdjoinRoot.of P ((iterWildAlgebra q hq u α β st0 s).algebraMap (st0.baseMap c)) =
        AdjoinRoot.of P (prev.baseMap c)
      congr 1
      exact iterWildAlgebra_map_baseMap_bridge q hq u α β st0 s c

set_option maxHeartbeats 4000000 in
theorem iterWildBasis_zero_apply' {B : Type*} [CommRing B] (q : ℕ) (hq : 2 ≤ q)
    (u : B) (α β : ℕ → B) (st0 : WildChainStage B) (b : Fin 0 → Fin q) :
    iterWildBasis q hq u α β st0 0 b = 1 := by
  let e : Unit ≃ (Fin 0 → Fin q) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => Fin.elim0 j }
  have h : ((Basis.singleton Unit st0.Ring).reindex e) b = 1 :=
    (Basis.reindex_apply (Basis.singleton Unit st0.Ring) e b).trans (Basis.singleton_apply Unit st0.Ring ())
  exact h

set_option maxHeartbeats 4000000 in
theorem iterWildBasis_succ_apply' {B : Type*} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u : B) (α β : ℕ → B) (st0 : WildChainStage B)
    (s : ℕ) (b : Fin (s + 1) → Fin q) :
    iterWildBasis q hq u α β st0 (s + 1) b =
      (AdjoinRoot.of (stepPoly q 1
        (-(iterWildStage q hq u α β st0 s).baseMap u * (iterWildStage q hq u α β st0 s).w s +
          wildPerturb u α β s (iterWildStage q hq u α β st0 s))) :
          (iterWildStage q hq u α β st0 s).Ring →+* (iterWildStage q hq u α β st0 (s + 1)).Ring)
        (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
        ((AdjoinRoot.root (stepPoly q 1
          (-(iterWildStage q hq u α β st0 s).baseMap u * (iterWildStage q hq u α β st0 s).w s +
            wildPerturb u α β s (iterWildStage q hq u α β st0 s))) :
            (iterWildStage q hq u α β st0 (s + 1)).Ring)) ^ (b 0).val := by
  let prev := iterWildStage q hq u α β st0 s
  let P : prev.Ring[X] := stepPoly q 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev)
  letI : Algebra st0.Ring prev.Ring := iterWildAlgebra q hq u α β st0 s
  letI : Algebra st0.Ring (AdjoinRoot P) := iterWildAlgebra q hq u α β st0 (s + 1)
  letI : SMul st0.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : SMul prev.Ring (AdjoinRoot P) := Algebra.toSMul
  letI : IsScalarTower st0.Ring prev.Ring (AdjoinRoot P) :=
    IsScalarTower.of_algebraMap_eq (R := st0.Ring) (S := prev.Ring) (A := AdjoinRoot P) (fun _ => rfl)
  let bStep : Basis (Fin q) prev.Ring (AdjoinRoot P) :=
    stepBasis (d := q) (by omega) 1 (-prev.baseMap u * prev.w s + wildPerturb u α β s prev) (Or.inr hq)
  have h1 : (((iterWildBasis q hq u α β st0 s).smulTower bStep).reindex (wildDigitSucc q s)) b =
      ((iterWildBasis q hq u α β st0 s).smulTower bStep) ((wildDigitSucc q s).symm b) :=
    Basis.reindex_apply _ _ b
  have h2 : ((iterWildBasis q hq u α β st0 s).smulTower bStep) (fun j => b j.succ, b 0) =
      (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) :=
    Basis.smulTower_apply (iterWildBasis q hq u α β st0 s) bStep (fun j => b j.succ, b 0)
  have h3 : (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) • bStep (b 0) =
      AdjoinRoot.of P (iterWildBasis q hq u α β st0 s (fun j => b j.succ)) *
        AdjoinRoot.root P ^ (b 0).val := by
    dsimp only [bStep]
    rw [Algebra.smul_def, stepBasis_apply]
    rfl
  exact (h1.trans h2).trans h3

set_option maxHeartbeats 4000000 in
theorem twistedLangBasis_apply' {B : Type*} [CommRing B] [Nontrivial B]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : B) (α β : ℕ → B) (m : ℕ) (d : TowerDigit q m) :
    twistedLangBasis B q hq u c₀ α β m d =
      ((iterWildAlgebra q hq u α β (initKummerStage B q hq u c₀) m).algebraMap
        (AdjoinRoot.root (stepPoly (q - 1) 0 (-c₀ * u)) : (initKummerStage B q hq u c₀).Ring)) ^ d.1.val *
        iterWildBasis q hq u α β (initKummerStage B q hq u c₀) m d.2 := by
  let st0 := initKummerStage B q hq u c₀
  let P0 : B[X] := stepPoly (q - 1) 0 (-c₀ * u)
  letI : Algebra B st0.Ring := show Algebra B (AdjoinRoot P0) from AdjoinRoot.instAlgebra P0
  letI : Algebra st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    iterWildAlgebra q hq u α β st0 m
  let b0 : Basis (Fin (q - 1)) B st0.Ring :=
    stepBasis (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl)
  letI : IsScalarTower B st0.Ring (TwistedLangTower B q hq u c₀ α β m) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := st0.Ring) (A := TwistedLangTower B q hq u c₀ α β m) (fun _ => rfl)
  have hsm : (b0.smulTower (iterWildBasis q hq u α β st0 m)) d =
      b0 d.1 • iterWildBasis q hq u α β st0 m d.2 :=
    Basis.smulTower_apply b0 (iterWildBasis q hq u α β st0 m) d
  have hstep : b0 d.1 = @id st0.Ring (AdjoinRoot.root P0) ^ d.1.val :=
    stepBasis_apply (d := q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl) d.1
  rw [Algebra.smul_def, hstep, map_pow] at hsm
  exact hsm

set_option maxHeartbeats 4000000 in
theorem affineTowerBasis_succ_apply' {E A : Type*} [Field E] [CommRing A] [Nontrivial A]
    (q : ℕ) (hq : 2 ≤ q) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (n : ℕ) (iPrev : AffineTowerIdx q ell places n) (dNew : TowerDigit q (places n).depth) :
    affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew) =
      (iterWildStage q hq ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (uA n))
        (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).α k)))
        (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).β k)))
        (initKummerStage (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).Ring q hq
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (uA n))
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA (places n).c₀)))
        (places n).depth).baseMap
          (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev) *
        twistedLangBasis (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).Ring q hq
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (uA n))
          ((affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA (places n).c₀))
          (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).α k)))
          (fun k => (affineTowerStage q hq xA cA uA ell α_inf β_inf places n).baseMap (cA ((places n).β k)))
          (places n).depth dNew := by
  let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
  let pl := places n
  letI : Algebra A prev.Ring :=
    affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n
  letI : Algebra prev.Ring
      (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
    twistedLangAlgebra prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
  letI : Algebra A
      (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
    affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places (n + 1)
  haveI : IsScalarTower A prev.Ring
      (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let bPrev := affineTowerBasis q hq xA cA uA ell α_inf β_inf places n
  let bStep : Module.Basis (TowerDigit q pl.depth) prev.Ring
      (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring :=
    twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
  have hsm : (bPrev.smulTower bStep) (iPrev, dNew) = bPrev iPrev • bStep dNew :=
    Basis.smulTower_apply bPrev bStep (iPrev, dNew)
  rw [Algebra.smul_def] at hsm
  have halg : algebraMap prev.Ring
      (affineTowerStage q hq xA cA uA ell α_inf β_inf places (n + 1)).Ring (bPrev iPrev) =
      (iterWildStage q hq (prev.baseMap (uA n))
        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
        (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth).baseMap
          (bPrev iPrev) :=
    iterWildAlgebra_map_baseMap_bridge q hq (prev.baseMap (uA n))
      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
      (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth (bPrev iPrev)
  rw [halg] at hsm
  exact hsm

set_option maxHeartbeats 4000000 in
theorem card_roots_stepPoly_le {E : Type*} [Field E] [Fintype E]
    (d : ℕ) (hd : 1 ≤ d) (c a : E) (hc : c = 0 ∨ 2 ≤ d) :
    Fintype.card { y : E // (stepPoly d c a).eval y = 0 } ≤ d := by
  let P : E[X] := stepPoly d c a
  have hPmon : P.Monic := stepPoly_monic hd hc
  have hPdeg : P.natDegree = d := stepPoly_natDegree hd hc
  let S : Finset E := Finset.univ.filter (fun y : E => P.eval y = 0)
  have hcard : Fintype.card { y : E // P.eval y = 0 } = S.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  calc
    S.card ≤ P.roots.toFinset.card := Finset.card_le_card fun y hy =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPmon.ne_zero).mpr
        (Polynomial.IsRoot.def.mpr (Finset.mem_filter.mp hy).2))
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = d := hPdeg

set_option maxHeartbeats 4000000 in
def validWildRHS {E : Type*} [Field E] (u : E) (α β : ℕ → E) (t : ℕ) (y : Fin t → E) : E :=
  let w : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ t then y ⟨k - 1, by omega⟩ else 1
  (-u) * w t + (∑ k ∈ Finset.Icc 1 t, α k * (w (t + 1 - k) - u * w (t - k))) + β t

set_option maxHeartbeats 4000000 in
def validWildStepEquiv {E : Type*} [Field E] (q : ℕ) (u : E) (α β : ℕ → E) (t : ℕ) :
    { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } ≃
      Σ y : { y : Fin t → E // ValidWildSeq q u α β t y },
        { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val } := by
  let toSeq : (Fin t → E) → E → (Fin (t + 1) → E) := fun y ynew i =>
    if hi : i.val < t then y ⟨i.val, hi⟩ else ynew
  have hiff : ∀ (y : Fin t → E) (ynew : E),
      ValidWildSeq q u α β (t + 1) (toSeq y ynew) ↔
        (ValidWildSeq q u α β t y ∧ ynew ^ q - ynew = validWildRHS u α β t y) := by
    intro y ynew
    let wT : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ t then y ⟨k - 1, by omega⟩ else 1
    let wT1 : ℕ → E := fun k => if hk : 1 ≤ k ∧ k ≤ t + 1 then toSeq y ynew ⟨k - 1, by omega⟩ else 1
    have hagree : ∀ k ≤ t, wT1 k = wT k := fun k hk => by
      dsimp only [wT1, wT, toSeq]
      by_cases h1 : 1 ≤ k
      · rw [dite_eq_left ⟨h1, by omega⟩, dite_eq_left (by omega : k - 1 < t), dite_eq_left ⟨h1, hk⟩]
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    have htop : wT1 (t + 1) = ynew := by
      dsimp only [wT1, toSeq]
      rw [dite_eq_left ⟨by omega, le_rfl⟩, dite_eq_right (by omega)]
    constructor
    · intro hall
      refine ⟨fun j => ?_, ?_⟩
      · have h1 := hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        change wT1 (j.val + 1) ^ q - wT1 (j.val + 1) =
          -u * wT1 j.val +
            (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) +
            β j.val at h1
        change wT (j.val + 1) ^ q - wT (j.val + 1) =
          -u * wT j.val +
            (∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k))) +
            β j.val
        have hjlt : j.val < t := j.isLt
        rw [hagree (j.val + 1) (by omega), hagree j.val (by omega)] at h1
        have hsum : (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) =
            ∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (j.val + 1 - k) (by omega), hagree (j.val - k) (by omega)]
        rw [hsum] at h1; exact h1
      · have h1 := hall ⟨t, Nat.lt_succ_self t⟩
        change wT1 (t + 1) ^ q - wT1 (t + 1) =
          -u * wT1 t +
            (∑ k ∈ Finset.Icc 1 t, α k * (wT1 (t + 1 - k) - u * wT1 (t - k))) +
            β t at h1
        rw [htop, hagree t le_rfl] at h1
        have hsum : (∑ k ∈ Finset.Icc 1 t, α k * (wT1 (t + 1 - k) - u * wT1 (t - k))) =
            ∑ k ∈ Finset.Icc 1 t, α k * (wT (t + 1 - k) - u * wT (t - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (t + 1 - k) (by omega), hagree (t - k) (by omega)]
        rw [hsum] at h1; exact h1
    · rintro ⟨hy, hnew⟩ j
      change wT1 (j.val + 1) ^ q - wT1 (j.val + 1) =
        -u * wT1 j.val +
          (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) +
          β j.val
      by_cases hj : j.val < t
      · have h1 := hy ⟨j.val, hj⟩
        change wT (j.val + 1) ^ q - wT (j.val + 1) =
          -u * wT j.val +
            (∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k))) +
            β j.val at h1
        rw [hagree (j.val + 1) (by omega), hagree j.val (by omega)]
        have hsum : (∑ k ∈ Finset.Icc 1 j.val, α k * (wT1 (j.val + 1 - k) - u * wT1 (j.val - k))) =
            ∑ k ∈ Finset.Icc 1 j.val, α k * (wT (j.val + 1 - k) - u * wT (j.val - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (j.val + 1 - k) (by omega), hagree (j.val - k) (by omega)]
        rw [hsum]; exact h1
      · have hjeq : j.val = t := by have := j.isLt; omega
        rw [hjeq, htop, hagree t le_rfl]
        have hsum : (∑ k ∈ Finset.Icc 1 t, α k * (wT1 (t + 1 - k) - u * wT1 (t - k))) =
            ∑ k ∈ Finset.Icc 1 t, α k * (wT (t + 1 - k) - u * wT (t - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hagree (t + 1 - k) (by omega), hagree (t - k) (by omega)]
        rw [hsum]; exact hnew
  have hseq_of : ∀ yAll : Fin (t + 1) → E,
      toSeq (fun i : Fin t => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (yAll ⟨t, Nat.lt_succ_self t⟩) = yAll :=
    fun yAll => by
      funext i; dsimp only [toSeq]
      by_cases hi : i.val < t
      · rw [dite_eq_left hi]
      · rw [dite_eq_right hi]
        change yAll ⟨t, Nat.lt_succ_self t⟩ = yAll i
        have hi_eq : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) = i :=
          Fin.ext (show t = i.val by have := i.isLt; omega)
        rw [hi_eq]
  exact
    { toFun := fun ⟨yAll, hyAll⟩ =>
        let yPrev : Fin t → E := fun i => yAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let ynew : E := yAll ⟨t, Nat.lt_succ_self t⟩
        ⟨⟨yPrev, ((hiff yPrev ynew).mp ((hseq_of yAll).symm ▸ hyAll)).1⟩,
         ⟨ynew, ((hiff yPrev ynew).mp ((hseq_of yAll).symm ▸ hyAll)).2⟩⟩
      invFun := fun ⟨⟨yPrev, hyPrev⟩, ⟨ynew, hynew⟩⟩ =>
        ⟨toSeq yPrev ynew, (hiff yPrev ynew).mpr ⟨hyPrev, hynew⟩⟩
      left_inv := fun ⟨yAll, _⟩ => Subtype.ext (hseq_of yAll)
      right_inv := fun ⟨⟨yPrev, hyPrev⟩, ⟨ynew, hynew⟩⟩ => by
        have h1 : (fun i : Fin t => toSeq yPrev ynew ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = yPrev := by
          funext i; dsimp only [toSeq]; rw [dite_eq_left i.isLt]
        have h2 : toSeq yPrev ynew ⟨t, Nat.lt_succ_self t⟩ = ynew := by
          dsimp only [toSeq]; rw [dite_eq_right (lt_irrefl t)]
        have hsigma : ∀ (p : { y : Fin t → E // ValidWildSeq q u α β t y })
            (hp : p = ⟨yPrev, hyPrev⟩)
            (r : { ynew' : E // ynew' ^ q - ynew' = validWildRHS u α β t p.val }),
            r.val = ynew →
            (⟨p, r⟩ : Σ y : { y : Fin t → E // ValidWildSeq q u α β t y },
              { ynew' : E // ynew' ^ q - ynew' = validWildRHS u α β t y.val }) =
              ⟨⟨yPrev, hyPrev⟩, ⟨ynew, hynew⟩⟩ := by
          intro p hp r hr; subst hp
          exact congrArg (Sigma.mk (⟨yPrev, hyPrev⟩ : { y : Fin t → E // ValidWildSeq q u α β t y })) (Subtype.ext hr)
        exact hsigma _ (Subtype.ext h1) _ h2 }

set_option maxHeartbeats 4000000 in
theorem card_as_roots_le {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (r : E) :
    Fintype.card { y : E // y ^ q - y = r } ≤ q := by
  have heq : { y : E // y ^ q - y = r } ≃ { y : E // (stepPoly q 1 r).eval y = 0 } :=
    { toFun := fun ⟨y, hy⟩ => ⟨y, by
        simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_mul]
        exact sub_eq_zero.mpr hy⟩
      invFun := fun ⟨y, hy⟩ => ⟨y, by
        simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_mul] at hy
        exact sub_eq_zero.mp hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq]
  exact card_roots_stepPoly_le q (by omega) 1 r (Or.inr hq)

set_option maxHeartbeats 4000000 in
theorem card_validWildSeq_succ_le {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) (t : ℕ) :
    Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } ≤
      q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := by
  rw [Fintype.card_congr (validWildStepEquiv q u α β t), Fintype.card_sigma]
  calc
    (∑ y : { y : Fin t → E // ValidWildSeq q u α β t y },
        Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val })
      ≤ ∑ _y : { y : Fin t → E // ValidWildSeq q u α β t y }, q :=
        Finset.sum_le_sum fun y _ => card_as_roots_le q hq (validWildRHS u α β t y.val)
    _ = Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by simp
    _ = q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := mul_comm _ _

set_option maxHeartbeats 4000000 in
theorem card_validWildSeq_le {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) :
    ∀ s : ℕ, Fintype.card { y : Fin s → E // ValidWildSeq q u α β s y } ≤ q ^ s
  | 0 => by
      have h1 : Fintype.card { y : Fin 0 → E // ValidWildSeq q u α β 0 y } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨Fin.elim0, fun j => Fin.elim0 j⟩, fun ⟨y, _⟩ => Subtype.ext (funext fun j => Fin.elim0 j)⟩
      rw [h1, pow_zero]
  | s + 1 => by
      calc
        Fintype.card { y : Fin (s + 1) → E // ValidWildSeq q u α β (s + 1) y }
          ≤ q * Fintype.card { y : Fin s → E // ValidWildSeq q u α β s y } :=
            card_validWildSeq_succ_le q hq u α β s
        _ ≤ q * q ^ s := Nat.mul_le_mul_left q (card_validWildSeq_le q hq u α β s)
        _ = q ^ (s + 1) := (pow_succ' q s).symm

set_option maxHeartbeats 4000000 in
theorem card_validWildSeq_le_pow_mul {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) (t : ℕ) :
    ∀ k : ℕ,
      Fintype.card { y : Fin (t + k) → E // ValidWildSeq q u α β (t + k) y } ≤
        q ^ k * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y }
  | 0 => by simp
  | k + 1 => by
      have h1 := card_validWildSeq_succ_le q hq u α β (t + k)
      have ih := card_validWildSeq_le_pow_mul q hq u α β t k
      calc
        Fintype.card { y : Fin (t + (k + 1)) → E // ValidWildSeq q u α β (t + (k + 1)) y }
          ≤ q * Fintype.card { y : Fin (t + k) → E // ValidWildSeq q u α β (t + k) y } := h1
        _ ≤ q * (q ^ k * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y }) :=
            Nat.mul_le_mul_left q ih
        _ = q ^ (k + 1) * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := by
            rw [← mul_assoc, pow_succ']

set_option maxHeartbeats 4000000 in
theorem validWildSeq_extends_of_card_eq {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u : E) (α β : ℕ → E) (s : ℕ)
    (hfull : Fintype.card { y : Fin s → E // ValidWildSeq q u α β s y } = q ^ s)
    (t : ℕ) (ht : t < s) (y₀ : Fin t → E) (hy₀ : ValidWildSeq q u α β t y₀) :
    ∃ ynew : E, ynew ^ q - ynew = validWildRHS u α β t y₀ := by
  by_contra hnone
  have hzero : Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y₀ } = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨ynew, hy⟩ => hnone ⟨ynew, hy⟩⟩
  let ySub : { y : Fin t → E // ValidWildSeq q u α β t y } := ⟨y₀, hy₀⟩
  have hlt_succ :
      Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } <
        q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := by
    rw [Fintype.card_congr (validWildStepEquiv q u α β t), Fintype.card_sigma,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ySub), hzero, zero_add]
    have hrest :
        (∑ y ∈ Finset.univ.erase ySub,
            Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val }) ≤
          (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q := by
      calc
        (∑ y ∈ Finset.univ.erase ySub,
            Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val })
          ≤ ∑ _y ∈ Finset.univ.erase ySub, q :=
            Finset.sum_le_sum fun y _ => card_as_roots_le q hq (validWildRHS u α β t y.val)
        _ = (Finset.univ.erase ySub).card * q := by simp
        _ = (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ ySub), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } :=
      Fintype.card_pos_iff.mpr ⟨ySub⟩
    calc
      (∑ y ∈ Finset.univ.erase ySub,
          Fintype.card { ynew : E // ynew ^ q - ynew = validWildRHS u α β t y.val })
        ≤ (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q := hrest
      _ < Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by
          have hc : Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1 + 1 =
              Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } :=
            Nat.sub_add_cancel hpos
          have : (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q + q =
              Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by
            calc
              (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1) * q + q
                = (Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } - 1 + 1) * q := by ring
              _ = Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } * q := by rw [hc]
          omega
      _ = q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } := mul_comm _ _
  let k := s - (t + 1)
  have hsk : t + 1 + k = s := by omega
  have hle_s := card_validWildSeq_le_pow_mul q hq u α β (t + 1) k
  rw [hsk, hfull] at hle_s
  have hqt : Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y } ≤ q ^ t :=
    card_validWildSeq_le q hq u α β t
  have hpow_pos : 0 < q ^ k := pow_pos (by omega) k
  have hstrict :
      q ^ k * Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y } < q ^ s := by
    calc
      q ^ k * Fintype.card { y : Fin (t + 1) → E // ValidWildSeq q u α β (t + 1) y }
        < q ^ k * (q * Fintype.card { y : Fin t → E // ValidWildSeq q u α β t y }) :=
          Nat.mul_lt_mul_of_pos_left hlt_succ hpow_pos
      _ ≤ q ^ k * (q * q ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q hqt)
      _ = q ^ (t + 1 + k) := by rw [← pow_succ', ← pow_add, add_comm k (t + 1)]
      _ = q ^ s := by rw [hsk]
  omega

set_option maxHeartbeats 4000000 in
theorem kummer_and_wild_split_of_card_eq {E : Type*} [Field E] [Fintype E]
    (q : ℕ) (hq : 2 ≤ q) (u c₀ : E) (α β : ℕ → E) (m : ℕ)
    (hcard : @Fintype.card (TwistedLangTower E q hq u c₀ α β m →ₐ[E] E)
      (instFintypeTwistedLangAlgHom q hq u c₀ α β m) = (q - 1) * q ^ m) :
    (∃ ζ₀ : E, ζ₀ ^ (q - 1) = -c₀ * u) ∧
      Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } = q ^ m := by
  letI := instFintypeTwistedLangAlgHom q hq u c₀ α β m
  rw [Fintype.card_congr (twistedLangAlgHomEquiv q hq u c₀ α β m), Fintype.card_prod] at hcard
  have hkum_le : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } ≤ q - 1 := by
    have heq : { ζ : E // ζ ^ (q - 1) = -c₀ * u } ≃
        { ζ : E // (stepPoly (q - 1) 0 (-c₀ * u)).eval ζ = 0 } :=
      { toFun := fun ⟨ζ, hζ⟩ => ⟨ζ, by
          simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, zero_mul, sub_zero]
          exact sub_eq_zero.mpr hζ⟩
        invFun := fun ⟨ζ, hζ⟩ => ⟨ζ, by
          simp only [stepPoly, eval_sub, eval_pow, eval_X, eval_mul, eval_C, zero_mul, sub_zero] at hζ
          exact sub_eq_zero.mp hζ⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq]
    exact card_roots_stepPoly_le (q - 1) (by omega) 0 (-c₀ * u) (Or.inl rfl)
  have hwild_le : Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } ≤ q ^ m :=
    card_validWildSeq_le q hq u α β m
  have hq1_pos : 0 < q - 1 := by omega
  have hqm_pos : 0 < q ^ m := pow_pos (by omega) m
  have hkum_eq : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } = q - 1 := by
    by_contra hne
    have hlt : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } < q - 1 := by omega
    have hprod_lt : Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } *
        Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } < (q - 1) * q ^ m := by
      calc
        Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } *
            Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y }
          ≤ Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } * q ^ m :=
            Nat.mul_le_mul_left _ hwild_le
        _ < (q - 1) * q ^ m := Nat.mul_lt_mul_of_pos_right hlt hqm_pos
    omega
  have hwild_eq : Fintype.card { y : Fin m → E // ValidWildSeq q u α β m y } = q ^ m := by
    rw [hkum_eq] at hcard
    exact Nat.eq_of_mul_eq_mul_left hq1_pos hcard
  have hkum_pos : 0 < Fintype.card { ζ : E // ζ ^ (q - 1) = -c₀ * u } := by omega
  obtain ⟨⟨ζ₀, hζ₀⟩⟩ := Fintype.card_pos_iff.mp hkum_pos
  exact ⟨⟨ζ₀, hζ₀⟩, hwild_eq⟩

set_option maxHeartbeats 4000000 in
theorem iterWildStage_split_branches {A F E : Type*}
    [CommRing A] [Nontrivial A] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    (Φ : A →+* PowerSeries E) (u : A) (α β : ℕ → A)
    (st0 : WildChainStage A) (h0 : st0.w 0 = 1)
    {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Algebra A st0.Ring] (halg0 : ∀ a : A, algebraMap A st0.Ring a = st0.baseMap a)
    (b₀ : Module.Basis ι₀ A st0.Ring)
    (σ₀ : ι₀ → (st0.Ring →+* E)) (τ₀ : ι₀ → (st0.Ring →+* PowerSeries E))
    (hτ₀_base : ∀ i a, τ₀ i (st0.baseMap a) = Φ a)
    (hτ₀_const : ∀ i z, PowerSeries.constantCoeff (τ₀ i z) = σ₀ i z)
    (hσ₀_all : ∀ ψ : st0.Ring →+* E, ψ.comp st0.baseMap = PowerSeries.constantCoeff.comp Φ →
      ∃! i : ι₀, σ₀ i = ψ)
    (hdet₀ : IsUnit (Matrix.of fun i j => σ₀ i (b₀ j)).det)
    (s : ℕ)
    (hfull : Fintype.card { y : Fin s → E //
      ValidWildSeq (p ^ f) (PowerSeries.constantCoeff (Φ u))
        (fun k => PowerSeries.constantCoeff (Φ (α k)))
        (fun k => PowerSeries.constantCoeff (Φ (β k))) s y } = (p ^ f) ^ s) :
    ∀ t : ℕ, t ≤ s →
      let st := iterWildStage (p ^ f) hq u α β st0 t
      ∃ (σ : ι₀ × (Fin t → Fin (p ^ f)) → (st.Ring →+* E))
        (τ : ι₀ × (Fin t → Fin (p ^ f)) → (st.Ring →+* PowerSeries E)),
        (∀ idx a, τ idx (st.baseMap a) = Φ a) ∧
        (∀ idx z, PowerSeries.constantCoeff (τ idx z) = σ idx z) ∧
        (∀ ψ : st.Ring →+* E, ψ.comp st.baseMap = PowerSeries.constantCoeff.comp Φ →
          ∃! idx, σ idx = ψ) ∧
        IsUnit (Matrix.of fun idx₁ idx₂ =>
          σ idx₁ ((iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (b₀ idx₂.1) *
            iterWildBasis (p ^ f) hq u α β st0 t idx₂.2)).det := by
  intro t
  induction t with
  | zero =>
      intro _ st
      let e0 : ι₀ × (Fin 0 → Fin (p ^ f)) ≃ ι₀ :=
        { toFun := Prod.fst
          invFun := fun i => (i, Fin.elim0)
          left_inv := fun ⟨i, v⟩ => Prod.ext rfl (funext fun j => Fin.elim0 j)
          right_inv := fun _ => rfl }
      refine ⟨fun idx => σ₀ idx.1, fun idx => τ₀ idx.1,
        fun idx a => hτ₀_base idx.1 a,
        fun idx z => hτ₀_const idx.1 z,
        fun ψ hψ => ?_, ?_⟩
      · obtain ⟨i, hi, huniq⟩ := hσ₀_all ψ hψ
        refine ⟨(i, Fin.elim0), hi, fun ⟨i', v'⟩ hi' => ?_⟩
        exact Prod.ext (huniq i' hi') (funext fun j => Fin.elim0 j)
      · exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            dsimp only [Matrix.of_apply, e0, Equiv.symm_symm, Equiv.coe_fn_mk]
            rw [iterWildBasis_zero_apply', mul_one]
            rfl)
          (reindex_det_isUnit e0.symm e0.symm (Matrix.of fun i j => σ₀ i (b₀ j)) hdet₀)
  | succ t ih =>
      intro ht st
      have ht_lt : t < s := by omega
      obtain ⟨σPrev, τPrev, hτPrev_base, hτPrev_const, hσPrev_all, hdetPrev⟩ := ih (by omega)
      let prev := iterWildStage (p ^ f) hq u α β st0 t
      let rhs : prev.Ring := -prev.baseMap u * prev.w t + wildPerturb u α β t prev
      let P : prev.Ring[X] := stepPoly (p ^ f) 1 rhs
      let φ₀ : A →+* E := PowerSeries.constantCoeff.comp Φ
      letI : Algebra st0.Ring prev.Ring := iterWildAlgebra (p ^ f) hq u α β st0 t
      letI : Algebra A prev.Ring := RingHom.toAlgebra ((algebraMap st0.Ring prev.Ring).comp (algebraMap A st0.Ring))
      letI : IsScalarTower A st0.Ring prev.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let bPrev : Module.Basis (ι₀ × (Fin t → Fin (p ^ f))) A prev.Ring :=
        b₀.smulTower (iterWildBasis (p ^ f) hq u α β st0 t)
      have halgPrev : ∀ a : A, algebraMap A prev.Ring a = prev.baseMap a := fun a => by
        change (iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (algebraMap A st0.Ring a) = prev.baseMap a
        rw [halg0 a]

        have haux : ∀ (k : ℕ) (c : A),
            (iterWildAlgebra (p ^ f) hq u α β st0 k).algebraMap (st0.baseMap c) =
              (iterWildStage (p ^ f) hq u α β st0 k).baseMap c := by
          intro k
          induction k with
          | zero => intro c; rfl
          | succ k ih =>
              intro c
              change AdjoinRoot.of _ ((iterWildAlgebra (p ^ f) hq u α β st0 k).algebraMap (st0.baseMap c)) =
                AdjoinRoot.of _ ((iterWildStage (p ^ f) hq u α β st0 k).baseMap c)
              congr 1; exact ih c
        exact haux t a
      have hτPrev_alg : ∀ idx a, τPrev idx (algebraMap A prev.Ring a) = Φ a := fun idx a => by
        rw [halgPrev a]; exact hτPrev_base idx a

      obtain ⟨eOver, heOver⟩ := iterWildStageOverEquiv φ₀ (p ^ f) hq u α β st0 h0 t
      have hroot_ex : ∀ idx : ι₀ × (Fin t → Fin (p ^ f)),
          ∃ y₀ : E, y₀ ^ (p ^ f) - y₀ = σPrev idx rhs := fun idx => by
        have hcomp : (σPrev idx).comp prev.baseMap = φ₀ := by
          apply RingHom.ext; intro a
          change σPrev idx (prev.baseMap a) = PowerSeries.constantCoeff (Φ a)
          rw [← hτPrev_const idx (prev.baseMap a), hτPrev_base idx a]
        let sec : StageOver φ₀ prev := ⟨σPrev idx, hcomp⟩
        let yPair := (eOver sec).2
        obtain ⟨ynew, hynew⟩ := validWildSeq_extends_of_card_eq (p ^ f) hq
          (φ₀ u) (fun k => φ₀ (α k)) (fun k => φ₀ (β k)) s hfull t ht_lt yPair.val yPair.property
        refine ⟨ynew, hynew.trans ?_⟩
        have hbase : ∀ a : A, σPrev idx (prev.baseMap a) = φ₀ a := fun a => DFunLike.congr_fun hcomp a
        have hw : ∀ k ≤ t, σPrev idx (prev.w k) =
            if hk : 1 ≤ k ∧ k ≤ t then yPair.val ⟨k - 1, by omega⟩ else 1 :=
          fun k hk => heOver sec k hk
        dsimp only [validWildRHS, rhs, wildPerturb]
        simp only [map_add, map_mul, map_neg, map_sub, map_sum, hbase]
        rw [hw t le_rfl, add_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [hw (t + 1 - k) (by omega), hw (t - k) (by omega)]
      have hsplit_step : ∀ idx : ι₀ × (Fin t → Fin (p ^ f)),
          ∃ r : Fin (p ^ f) → E,
            Function.Injective r ∧
            (∀ j, (P.map (σPrev idx)).eval (r j) = 0) ∧
            (∀ j, (Polynomial.derivative (P.map (σPrev idx))).eval (r j) ≠ 0) ∧
            (∀ y, (P.map (σPrev idx)).eval y = 0 → ∃ j, r j = y) := fun idx => by
        obtain ⟨y₀, hy₀⟩ := hroot_ex idx
        obtain ⟨hr_inj', hr_eq', hr_all'⟩ :=
          artinSchreier_split_roots p f ιF hcardF (σPrev idx rhs) y₀ hy₀
        let eF : Fin (p ^ f) ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
        let r : Fin (p ^ f) → E := fun j => y₀ + ιF (eF j)
        have hr_inj : Function.Injective r := hr_inj'.comp eF.injective
        have hr_eq : ∀ j, (r j) ^ (p ^ f) - r j = σPrev idx rhs := fun j => hr_eq' (eF j)
        have hr_all : ∀ y, y ^ (p ^ f) - y = σPrev idx rhs → ∃ j, r j = y := fun y hy => by
          obtain ⟨c, hc⟩ := hr_all' y hy
          exact ⟨eF.symm c, by dsimp only [r]; rw [eF.apply_symm_apply]; exact hc.symm⟩
        have hPmap : P.map (σPrev idx) = X ^ (p ^ f) - X - C (σPrev idx rhs) := by
          dsimp only [P, stepPoly]
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
            Polynomial.map_C, map_one, one_mul]
        have hderiv : Polynomial.derivative (P.map (σPrev idx)) = -1 := by
          rw [hPmap, Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
          have hpf0 : ((p ^ f : ℕ) : E) = 0 := by
            have hfpos : 1 ≤ f := by
              by_contra h0
              have hf0 : f = 0 := by omega
              rw [hf0, pow_zero] at hq; omega
            rw [Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega)]
          rw [hpf0, map_zero, zero_mul, zero_sub]
        refine ⟨r, hr_inj, fun j => ?_, fun j => ?_, fun y hy => ?_⟩
        · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C]
          exact sub_eq_zero.mpr (hr_eq j)
        · rw [hderiv, eval_neg, eval_one]
          exact neg_ne_zero.mpr one_ne_zero
        · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C] at hy
          exact hr_all y (sub_eq_zero.mp hy)
      let r : (ι₀ × (Fin t → Fin (p ^ f))) → Fin (p ^ f) → E := fun idx => Classical.choose (hsplit_step idx)
      have hr_spec : ∀ idx, Function.Injective (r idx) ∧
          (∀ j, (P.map (σPrev idx)).eval (r idx j) = 0) ∧
          (∀ j, (Polynomial.derivative (P.map (σPrev idx))).eval (r idx j) ≠ 0) ∧
          (∀ y, (P.map (σPrev idx)).eval y = 0 → ∃ j, r idx j = y) :=
        fun idx => Classical.choose_spec (hsplit_step idx)
      have hdetPrev' : IsUnit (Matrix.of fun idx₁ idx₂ => σPrev idx₁ (bPrev idx₂)).det := by
        convert hdetPrev using 2
        apply Matrix.ext; intro idx₁ idx₂
        simp only [Matrix.of_apply, bPrev, Basis.smulTower_apply, Algebra.smul_def]; rfl
      obtain ⟨σNext, τNext, hτNext_base, hτNext_const, hσNext_of, _, _, hσNext_all, hdetNext⟩ :=
        adjoinRoot_step_split_branches (b := bPrev) (Φ := Φ) (σ := σPrev) (τ := τPrev)
          hτPrev_alg hτPrev_const hdetPrev' (p ^ f) (by omega) 1 rhs (Or.inr hq) r
          (fun idx => (hr_spec idx).1) (fun idx => (hr_spec idx).2.1)
          (fun idx => (hr_spec idx).2.2.1) (fun idx => (hr_spec idx).2.2.2)

      let eIdx : (ι₀ × (Fin t → Fin (p ^ f))) × Fin (p ^ f) ≃ ι₀ × (Fin (t + 1) → Fin (p ^ f)) :=
        { toFun := fun ⟨⟨i₀, tail⟩, head⟩ => (i₀, Fin.cons head tail)
          invFun := fun ⟨i₀, b⟩ => ((i₀, fun j => b j.succ), b 0)
          left_inv := fun ⟨⟨i₀, tail⟩, head⟩ => by
            dsimp only
            apply Prod.ext
            · apply Prod.ext
              · rfl
              · funext j; simp only [Fin.cons_succ]
            · simp only [Fin.cons_zero]
          right_inv := fun ⟨i₀, b⟩ => by
            dsimp only
            apply Prod.ext
            · rfl
            · funext j
              refine Fin.cases ?_ ?_ j
              · simp only [Fin.cons_zero]
              · intro k; simp only [Fin.cons_succ] }
      refine ⟨fun idx => σNext (eIdx.symm idx), fun idx => τNext (eIdx.symm idx), ?_, ?_, ?_, ?_⟩
      · intro idx a
        have h1 := hτNext_base (eIdx.symm idx) a
        change τNext (eIdx.symm idx) (AdjoinRoot.of P (algebraMap A prev.Ring a)) = Φ a at h1
        rw [halgPrev a] at h1
        exact h1
      · intro idx z; exact hτNext_const (eIdx.symm idx) z
      · intro ψ hψ
        let ψPrev : prev.Ring →+* E := ψ.comp (AdjoinRoot.of P)
        have hψPrev : ψPrev.comp prev.baseMap = φ₀ :=
          RingHom.ext fun a => DFunLike.congr_fun hψ a
        obtain ⟨β, hβ, hβ_uniq⟩ := hσPrev_all ψPrev hψPrev
        obtain ⟨j, hj, hj_uniq⟩ := hσNext_all β ψ hβ.symm
        refine ⟨eIdx (β, j), by dsimp only; rw [eIdx.symm_apply_apply]; exact hj, fun idx' hidx' => ?_⟩
        let p' := eIdx.symm idx'
        have hp' : σNext p' = ψ := hidx'
        have hβ' : σPrev p'.1 = ψPrev := by
          apply RingHom.ext; intro z
          rw [← hσNext_of p' z, hp']; rfl
        have hp1 : p'.1 = β := hβ_uniq p'.1 hβ'
        have hp2 : p'.2 = j := by
          apply hj_uniq p'.2
          have hpair : (β, p'.2) = p' := Prod.ext hp1.symm rfl
          rw [hpair]; exact hp'
        have hpeq : p' = (β, j) := Prod.ext hp1 hp2
        rw [← eIdx.apply_symm_apply idx']; exact congrArg eIdx hpeq
      ·
        have hbasis_eq : ∀ qIdx : (ι₀ × (Fin t → Fin (p ^ f))) × Fin (p ^ f),
            (iterWildAlgebra (p ^ f) hq u α β st0 (t + 1)).algebraMap (b₀ (eIdx qIdx).1) *
              iterWildBasis (p ^ f) hq u α β st0 (t + 1) (eIdx qIdx).2 =
            AdjoinRoot.of P (bPrev qIdx.1) * (AdjoinRoot.root P) ^ qIdx.2.val := by
          rintro ⟨⟨i₀, tail⟩, head⟩
          dsimp only [bPrev, eIdx, Equiv.coe_fn_mk]
          rw [Basis.smulTower_apply]
          have hiter : iterWildBasis (p ^ f) hq u α β st0 (t + 1) (Fin.cons head tail) =
              AdjoinRoot.of P (iterWildBasis (p ^ f) hq u α β st0 t tail) *
                (AdjoinRoot.root P) ^ head.val := by
            let v : Fin (t + 1) → Fin (p ^ f) := Fin.cons head tail
            have h1 := iterWildBasis_succ_apply' (p ^ f) hq u α β st0 t v
            have htail : (fun j : Fin t => v j.succ) = tail :=
              funext fun j => by dsimp only [v]; simp only [Fin.cons_succ]
            have hhead : v 0 = head := by dsimp only [v]; simp only [Fin.cons_zero]
            rw [htail, hhead] at h1
            exact h1
          rw [hiter, Algebra.smul_def]
          change AdjoinRoot.of P ((iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (b₀ i₀)) *
              (AdjoinRoot.of P (iterWildBasis (p ^ f) hq u α β st0 t tail) *
                (AdjoinRoot.root P) ^ head.val) =
            AdjoinRoot.of P ((iterWildAlgebra (p ^ f) hq u α β st0 t).algebraMap (b₀ i₀) *
              iterWildBasis (p ^ f) hq u α β st0 t tail) *
              (AdjoinRoot.root P) ^ head.val
          rw [map_mul, mul_assoc]
        exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            change σNext (eIdx.symm idx₁) ((iterWildAlgebra (p ^ f) hq u α β st0 (t + 1)).algebraMap (b₀ idx₂.1) *
                iterWildBasis (p ^ f) hq u α β st0 (t + 1) idx₂.2) =
              σNext (eIdx.symm idx₁) (AdjoinRoot.of P (bPrev (eIdx.symm idx₂).1) *
                (AdjoinRoot.root P) ^ (eIdx.symm idx₂).2.val)
            rw [← hbasis_eq (eIdx.symm idx₂), eIdx.apply_symm_apply])
          (reindex_det_isUnit eIdx eIdx _ hdetNext)

set_option maxHeartbeats 4000000 in
theorem affineTower_split_branches {A F E : Type*}
    [CommRing A] [Nontrivial A] [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    (Φ : A →+* PowerSeries E) (xA : A) (cA : E →+* A) (uA : ℕ → A)
    (hΦc : ∀ e : E, Φ (cA e) = PowerSeries.C e)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (hInf_full : @Fintype.card
      (PureWildTower E (p ^ f) hq (PowerSeries.constantCoeff (Φ xA)) α_inf β_inf ell →ₐ[E] E)
      (instFintypePureWildAlgHom (p ^ f) hq _ α_inf β_inf ell) = (p ^ f) ^ ell) :
    ∀ n : ℕ,
      (∀ i : Fin n, PowerSeries.constantCoeff (Φ (uA i.val)) ≠ 0) →
      (∀ i : Fin n, @Fintype.card
        (TwistedLangTower E (p ^ f) hq (PowerSeries.constantCoeff (Φ (uA i.val)))
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
        (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
          (p ^ f - 1) * (p ^ f) ^ (places i.val).depth) →
      let st := affineTowerStage (p ^ f) hq xA cA uA ell α_inf β_inf places n
      let b := affineTowerBasis (p ^ f) hq xA cA uA ell α_inf β_inf places n
      ∃ (σ : AffineTowerIdx (p ^ f) ell places n → (st.Ring →+* E))
        (τ : AffineTowerIdx (p ^ f) ell places n → (st.Ring →+* PowerSeries E)),
        (∀ idx a, τ idx (st.baseMap a) = Φ a) ∧
        (∀ idx z, PowerSeries.constantCoeff (τ idx z) = σ idx z) ∧
        (∀ ψ : st.Ring →+* E, ψ.comp st.baseMap = PowerSeries.constantCoeff.comp Φ →
          ∃! idx, σ idx = ψ) ∧
        IsUnit (Matrix.of fun idx₁ idx₂ => σ idx₁ (b idx₂)).det := by
  intro n
  induction n with
  | zero =>
      intro _ _ st b
      let φ₀ : A →+* E := PowerSeries.constantCoeff.comp Φ
      have hφ₀c : ∀ e : E, φ₀ (cA e) = e := fun e => by
        change PowerSeries.constantCoeff (Φ (cA e)) = e
        rw [hΦc e, PowerSeries.constantCoeff_C]
      have hwild_full : Fintype.card { y : Fin ell → E //
          ValidWildSeq (p ^ f) (φ₀ xA) (fun k => φ₀ (cA (α_inf k)))
            (fun k => φ₀ (cA (β_inf k))) ell y } = (p ^ f) ^ ell := by
        have hα : (fun k => φ₀ (cA (α_inf k))) = α_inf := funext fun k => hφ₀c (α_inf k)
        have hβ : (fun k => φ₀ (cA (β_inf k))) = β_inf := funext fun k => hφ₀c (β_inf k)
        rw [hα, hβ]
        letI := instFintypePureWildAlgHom (p ^ f) hq (φ₀ xA) α_inf β_inf ell
        rw [← Fintype.card_congr (pureWildAlgHomEquiv (p ^ f) hq (φ₀ xA) α_inf β_inf ell)]
        exact hInf_full
      letI : Algebra A (initPureWildStage A).Ring := Algebra.id A
      let b0 : Module.Basis Unit A (initPureWildStage A).Ring := Module.Basis.singleton Unit A
      obtain ⟨σ0, τ0, hτ0_base, hτ0_const, hσ0_all, hdet0'⟩ :=
        iterWildStage_split_branches p f hq ιF hcardF hfix Φ xA
          (fun k => cA (α_inf k)) (fun k => cA (β_inf k)) (initPureWildStage A) rfl
          (fun _ => rfl) b0 (fun _ : Unit => (φ₀ : (initPureWildStage A).Ring →+* E))
          (fun _ : Unit => (Φ : (initPureWildStage A).Ring →+* PowerSeries E))
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun ψ hψ => ⟨(), hψ.symm.trans (RingHom.comp_id ψ), fun _ _ => rfl⟩)
          (HayesCharacters.BridgeHelpers.unitSingleton_branchMatrix_det_isUnit
            (φ₀ : (initPureWildStage A).Ring →+* E) b0
            (show b0 default = 1 from Module.Basis.singleton_apply Unit A ()))
          ell hwild_full ell le_rfl
      let e0 : Unit × (Fin ell → Fin (p ^ f)) ≃ (Fin ell → Fin (p ^ f)) := Equiv.punitProd _
      refine ⟨fun idx => σ0 (e0.symm idx), fun idx => τ0 (e0.symm idx),
        fun idx a => hτ0_base (e0.symm idx) a,
        fun idx z => hτ0_const (e0.symm idx) z,
        fun ψ hψ => ?_, ?_⟩
      · obtain ⟨p0, hp0, huniq⟩ := hσ0_all ψ hψ
        exact ⟨e0 p0, by dsimp only; rw [e0.symm_apply_apply]; exact hp0, fun idx' hidx' => by
          have := huniq (e0.symm idx') hidx'
          rw [← e0.apply_symm_apply idx', this]⟩
      · exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            change σ0 (e0.symm idx₁) (b idx₂) =
              σ0 (e0.symm idx₁) ((iterWildAlgebra (p ^ f) hq xA (fun k => cA (α_inf k))
                (fun k => cA (β_inf k)) (initPureWildStage A) ell).algebraMap (b0 ()) *
                iterWildBasis (p ^ f) hq xA (fun k => cA (α_inf k))
                  (fun k => cA (β_inf k)) (initPureWildStage A) ell idx₂)
            rw [show b0 () = 1 from Module.Basis.singleton_apply Unit A (), map_one, one_mul]
            rfl)
          (reindex_det_isUnit e0 e0 _ hdet0')
  | succ n ih =>
      intro hu_ne hFin_full st b
      let φ₀ : A →+* E := PowerSeries.constantCoeff.comp Φ
      have hφ₀c : ∀ e : E, φ₀ (cA e) = e := fun e => by
        change PowerSeries.constantCoeff (Φ (cA e)) = e
        rw [hΦc e, PowerSeries.constantCoeff_C]
      obtain ⟨σPrev, τPrev, hτPrev_base, hτPrev_const, hσPrev_all, hdetPrev⟩ :=
        ih (fun i => hu_ne i.castSucc) (fun i => hFin_full i.castSucc)
      let prev := affineTowerStage (p ^ f) hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      letI : Algebra A prev.Ring := affineTowerAlgebra (p ^ f) hq xA cA uA ell α_inf β_inf places n
      let bPrev := affineTowerBasis (p ^ f) hq xA cA uA ell α_inf β_inf places n
      have halgPrevA : ∀ a : A, algebraMap A prev.Ring a = prev.baseMap a := fun a =>
        affineTowerAlgebra_map_eq_baseMap (p ^ f) hq xA cA uA ell α_inf β_inf places n a
      have hτPrev_alg : ∀ idx a, τPrev idx (algebraMap A prev.Ring a) = Φ a := fun idx a => by
        rw [halgPrevA a]; exact hτPrev_base idx a
      have hLast := hFin_full (Fin.last n)
      obtain ⟨⟨ζ₀, hζ₀⟩, hwild_full⟩ := kummer_and_wild_split_of_card_eq (p ^ f) hq
        (φ₀ (uA n)) pl.c₀ pl.α pl.β pl.depth hLast
      have hkum_ne : -pl.c₀ * φ₀ (uA n) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr pl.hc₀) (hu_ne (Fin.last n))

      let stKum := initKummerStage prev.Ring (p ^ f) hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
      let P0 : prev.Ring[X] := stepPoly (p ^ f - 1) 0 (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n))
      obtain ⟨_, hrKum_inj', hrKum_eq', hrKum_all'⟩ :=
        kummer_split_roots (p ^ f) hq ιF hcardF hkum_ne ζ₀ hζ₀
      let eFU : Fin (p ^ f - 1) ≃ Fˣ :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_units, hcardF])).symm
      let rKum : Fin (p ^ f - 1) → E := fun j => ζ₀ * ιF (eFU j).val
      have hrKum_inj : Function.Injective rKum := hrKum_inj'.comp eFU.injective
      have hrKum_eq : ∀ j, (rKum j) ^ (p ^ f - 1) = -pl.c₀ * φ₀ (uA n) := fun j => hrKum_eq' (eFU j)
      have hrKum_all : ∀ y, y ^ (p ^ f - 1) = -pl.c₀ * φ₀ (uA n) → ∃ j, rKum j = y := fun y hy => by
        obtain ⟨u, hu⟩ := hrKum_all' y hy
        exact ⟨eFU.symm u, by dsimp only [rKum]; rw [eFU.apply_symm_apply]; exact hu.symm⟩
      have hσPrev_base : ∀ idx a, σPrev idx (prev.baseMap a) = φ₀ a := fun idx a => by
        rw [← hτPrev_const idx (prev.baseMap a), hτPrev_base idx a]
        rfl
      have hP0_map : ∀ idx, P0.map (σPrev idx) = X ^ (p ^ f - 1) - C (-pl.c₀ * φ₀ (uA n)) := fun idx => by
        dsimp only [P0, stepPoly]
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, map_zero, zero_mul, sub_zero]
        rw [map_mul, map_neg, hσPrev_base, hσPrev_base, hφ₀c]
      have hkum_deriv_ne : ∀ idx (j : Fin (p ^ f - 1)),
          (Polynomial.derivative (P0.map (σPrev idx))).eval (rKum j) ≠ 0 := fun idx j => by
        rw [hP0_map idx, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
          Polynomial.derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X]
        have hc_ne : ((p ^ f - 1 : ℕ) : E) ≠ 0 := by
          have hfpos : 1 ≤ f := by
            by_contra h0
            have hf0 : f = 0 := by omega
            rw [hf0, pow_zero] at hq
            omega
          have h1 : ((p ^ f - 1 : ℕ) : E) + 1 = ((p ^ f : ℕ) : E) := by
            have hnat : (p ^ f - 1) + 1 = p ^ f := Nat.sub_add_cancel (by omega)
            have hcast := congrArg (fun k : ℕ => (k : E)) hnat
            simpa only [Nat.cast_add, Nat.cast_one] using hcast
          have hpf0 : ((p ^ f : ℕ) : E) = 0 := by
            rw [Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega)]
          rw [hpf0] at h1
          intro h0; rw [h0, zero_add] at h1; exact one_ne_zero h1
        have hr_ne : rKum j ≠ 0 := fun h0 => by
          have hpow := hrKum_eq j
          rw [h0, zero_pow (by omega)] at hpow
          exact hkum_ne hpow.symm
        exact mul_ne_zero hc_ne (pow_ne_zero _ hr_ne)
      obtain ⟨σKum, τKum, hτKum_base, hτKum_const, hσKum_of, _, _, hσKum_all, hdetKum⟩ :=
        adjoinRoot_step_split_branches (b := bPrev) (Φ := Φ) (σ := σPrev) (τ := τPrev)
          hτPrev_alg hτPrev_const hdetPrev (p ^ f - 1) (by omega) 0
          (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n)) (Or.inl rfl) (fun _ => rKum)
          (fun _ => hrKum_inj)
          (fun idx j => by rw [hP0_map idx, eval_sub, eval_pow, eval_X, eval_C]; exact sub_eq_zero.mpr (hrKum_eq j))
          hkum_deriv_ne
          (fun idx y hy => by
            rw [hP0_map idx, eval_sub, eval_pow, eval_X, eval_C] at hy
            exact hrKum_all y (sub_eq_zero.mp hy))

      letI : Algebra prev.Ring stKum.Ring :=
        show Algebra prev.Ring (AdjoinRoot P0) from AdjoinRoot.instAlgebra P0
      letI : Algebra A stKum.Ring :=
        RingHom.toAlgebra ((AdjoinRoot.of P0).comp (algebraMap A prev.Ring))
      letI : SMul A stKum.Ring := Algebra.toSMul
      letI : SMul prev.Ring stKum.Ring := Algebra.toSMul
      letI : IsScalarTower A prev.Ring stKum.Ring :=
        IsScalarTower.of_algebraMap_eq (R := A) (S := prev.Ring) (A := stKum.Ring) (fun _ => rfl)
      let bKumStep : Module.Basis (Fin (p ^ f - 1)) prev.Ring stKum.Ring :=
        stepBasis (d := p ^ f - 1) (by omega) 0
          (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n)) (Or.inl rfl)
      let bKum : Module.Basis (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) A stKum.Ring :=
        bPrev.smulTower bKumStep
      have hbKum_apply : ∀ (i : AffineTowerIdx (p ^ f) ell places n) (j : Fin (p ^ f - 1)),
          bKum (i, j) = stKum.baseMap (bPrev i) * (@id stKum.Ring (AdjoinRoot.root P0)) ^ j.val := fun i j => by
        have hsm : (bPrev.smulTower bKumStep) (i, j) = bPrev i • bKumStep j :=
          Basis.smulTower_apply bPrev bKumStep (i, j)
        have hstep : bKumStep j = @id stKum.Ring (AdjoinRoot.root P0) ^ j.val :=
          stepBasis_apply (d := p ^ f - 1) (by omega) 0
            (-prev.baseMap (cA pl.c₀) * prev.baseMap (uA n)) (Or.inl rfl) j
        rw [Algebra.smul_def, hstep] at hsm
        exact hsm
      have hKum_all_over : ∀ ψ : stKum.Ring →+* E,
          ψ.comp (stKum.baseMap.comp prev.baseMap) = φ₀ →
          ∃! idx : AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1), σKum idx = ψ := by
        intro ψ hψ
        let ψPrev : prev.Ring →+* E := ψ.comp (AdjoinRoot.of P0)
        have hψPrev : ψPrev.comp prev.baseMap = φ₀ :=
          RingHom.ext fun a => DFunLike.congr_fun hψ a
        obtain ⟨β, hβ, hβ_uniq⟩ := hσPrev_all ψPrev hψPrev
        obtain ⟨j, hj, hj_uniq⟩ := hσKum_all β ψ hβ.symm
        refine ⟨(β, j), hj, fun ⟨β', j'⟩ h' => ?_⟩
        have hβ' : σPrev β' = ψPrev := by
          apply RingHom.ext; intro z; rw [← hσKum_of (β', j') z, h']; rfl
        have h1 : β' = β := hβ_uniq β' hβ'
        subst h1
        exact Prod.ext rfl (hj_uniq j' h')

      have hwild_on_stKum : ∀ t : ℕ, t ≤ pl.depth →
          let stW := iterWildStage (p ^ f) hq (prev.baseMap (uA n))
            (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
          ∃ (σW : (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin t → Fin (p ^ f)) →
              (stW.Ring →+* E))
            (τW : (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin t → Fin (p ^ f)) →
              (stW.Ring →+* PowerSeries E)),
            (∀ idx a, τW idx (stW.baseMap (prev.baseMap a)) = Φ a) ∧
            (∀ idx z, PowerSeries.constantCoeff (τW idx z) = σW idx z) ∧
            (∀ ψ : stW.Ring →+* E, ψ.comp (stW.baseMap.comp prev.baseMap) = φ₀ →
              ∃! idx, σW idx = ψ) ∧
            IsUnit (Matrix.of fun idx₁ idx₂ =>
              σW idx₁ ((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t).algebraMap
                  (bKum idx₂.1) *
                iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                  (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t idx₂.2)).det := by
        intro t
        induction t with
        | zero =>
            intro _ stW
            let e0 : (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin 0 → Fin (p ^ f)) ≃
                AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1) :=
              { toFun := Prod.fst
                invFun := fun i => (i, Fin.elim0)
                left_inv := fun ⟨i, v⟩ => Prod.ext rfl (funext fun j => Fin.elim0 j)
                right_inv := fun _ => rfl }
            refine ⟨fun idx => σKum idx.1, fun idx => τKum idx.1, ?_, ?_, ?_, ?_⟩
            · intro idx a
              have h1 := hτKum_base idx.1 a
              change τKum idx.1 (AdjoinRoot.of P0 (algebraMap A prev.Ring a)) = Φ a at h1
              rwa [halgPrevA a] at h1
            · intro idx z; exact hτKum_const idx.1 z
            · intro ψ hψ
              obtain ⟨i, hi, huniq⟩ := hKum_all_over ψ hψ
              exact ⟨(i, Fin.elim0), hi, fun ⟨i', v'⟩ h' =>
                Prod.ext (huniq i' h') (funext fun j => Fin.elim0 j)⟩
            · exact isUnit_det_of_eq (by
                  apply Matrix.ext; intro idx₁ idx₂
                  dsimp only [Matrix.of_apply, e0, Equiv.symm_symm, Equiv.coe_fn_mk]
                  rw [iterWildBasis_zero_apply', mul_one]
                  change σKum idx₁.1 (bKum (idx₂.1.1, idx₂.1.2)) =
                    σKum idx₁.1 (stKum.baseMap (bPrev idx₂.1.1) * (@id stKum.Ring (AdjoinRoot.root P0)) ^ idx₂.1.2.val)
                  rw [hbKum_apply])
                (reindex_det_isUnit e0.symm e0.symm _ hdetKum)
        | succ t ih =>
            intro ht stW
            obtain ⟨σP, τP, hτP_base, hτP_const, hσP_all, hdetP⟩ := ih (by omega)
            let prevW := iterWildStage (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
            let rhsW : prevW.Ring := -prevW.baseMap (prev.baseMap (uA n)) * prevW.w t +
              wildPerturb (prev.baseMap (uA n)) (fun k => prev.baseMap (cA (pl.α k)))
                (fun k => prev.baseMap (cA (pl.β k))) t prevW
            let PW : prevW.Ring[X] := stepPoly (p ^ f) 1 rhsW
            letI : Algebra stKum.Ring prevW.Ring :=
              iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
            letI : Algebra A prevW.Ring :=
              RingHom.toAlgebra ((algebraMap stKum.Ring prevW.Ring).comp (algebraMap A stKum.Ring))
            letI : IsScalarTower A stKum.Ring prevW.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
            let bP : Module.Basis ((AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) ×
                (Fin t → Fin (p ^ f))) A prevW.Ring :=
              bKum.smulTower (iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t)
            have halgP : ∀ a : A, algebraMap A prevW.Ring a = prevW.baseMap (prev.baseMap a) := fun a => by
              have haux : ∀ (k : ℕ) (c : prev.Ring),
                  (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                    (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum k).algebraMap
                      (stKum.baseMap c) =
                    (iterWildStage (p ^ f) hq (prev.baseMap (uA n))
                      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum k).baseMap c := by
                intro k
                induction k with
                | zero => intro c; rfl
                | succ k ihk =>
                    intro c
                    change AdjoinRoot.of _ _ = AdjoinRoot.of _ _
                    congr 1; exact ihk c
              change (iterWildAlgebra (p ^ f) hq _ _ _ stKum t).algebraMap
                (stKum.baseMap (algebraMap A prev.Ring a)) = prevW.baseMap (prev.baseMap a)
              rw [halgPrevA a, haux t (prev.baseMap a)]
            have hτP_alg : ∀ idx a, τP idx (algebraMap A prevW.Ring a) = Φ a := fun idx a => by
              rw [halgP a]; exact hτP_base idx a
            have hrootW_ex : ∀ idx, ∃ y₀ : E, y₀ ^ (p ^ f) - y₀ = σP idx rhsW := fun idx => by
              let φP : prev.Ring →+* E := (σP idx).comp prevW.baseMap
              have hφP_base : φP.comp prev.baseMap = φ₀ := by
                apply RingHom.ext; intro a
                change σP idx (prevW.baseMap (prev.baseMap a)) = PowerSeries.constantCoeff (Φ a)
                rw [← hτP_const idx _, hτP_base idx a]
              obtain ⟨eOverP, heOverP⟩ := iterWildStageOverEquiv φP (p ^ f) hq
                (prev.baseMap (uA n)) (fun k => prev.baseMap (cA (pl.α k)))
                (fun k => prev.baseMap (cA (pl.β k))) stKum rfl t
              have huP : φP (prev.baseMap (uA n)) = φ₀ (uA n) := DFunLike.congr_fun hφP_base (uA n)
              have hαP : (fun k => φP (prev.baseMap (cA (pl.α k)))) = pl.α :=
                funext fun k => (DFunLike.congr_fun hφP_base (cA (pl.α k))).trans (hφ₀c (pl.α k))
              have hβP : (fun k => φP (prev.baseMap (cA (pl.β k)))) = pl.β :=
                funext fun k => (DFunLike.congr_fun hφP_base (cA (pl.β k))).trans (hφ₀c (pl.β k))
              let yPair := (eOverP ⟨σP idx, rfl⟩).2
              let yVal : Fin t → E := yPair.val
              have hyPair_valid : ValidWildSeq (p ^ f) (φ₀ (uA n)) pl.α pl.β t yVal := by
                have hprop : ValidWildSeq (p ^ f) (φP (prev.baseMap (uA n)))
                    (fun k => φP (prev.baseMap (cA (pl.α k))))
                    (fun k => φP (prev.baseMap (cA (pl.β k)))) t yVal := yPair.property
                rwa [huP, hαP, hβP] at hprop
              obtain ⟨ynew, hynew⟩ := validWildSeq_extends_of_card_eq (p ^ f) hq
                (φ₀ (uA n)) pl.α pl.β pl.depth hwild_full t (by omega) yVal hyPair_valid
              refine ⟨ynew, hynew.trans ?_⟩
              have hw : ∀ k ≤ t, σP idx (prevW.w k) =
                  if hk : 1 ≤ k ∧ k ≤ t then yPair.val ⟨k - 1, by omega⟩ else 1 :=
                fun k hk => heOverP ⟨σP idx, rfl⟩ k hk
              have hbase : ∀ a : A, σP idx (prevW.baseMap (prev.baseMap a)) = φ₀ a := fun a =>
                DFunLike.congr_fun hφP_base a
              dsimp only [validWildRHS, rhsW, wildPerturb]
              simp only [map_add, map_mul, map_neg, map_sub, map_sum, hbase, hφ₀c]
              rw [hw t le_rfl, add_assoc]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk1 := (Finset.mem_Icc.mp hk).1
              rw [hw (t + 1 - k) (by omega), hw (t - k) (by omega)]
            have hsplitW : ∀ idx, ∃ r : Fin (p ^ f) → E,
                Function.Injective r ∧
                (∀ j, (PW.map (σP idx)).eval (r j) = 0) ∧
                (∀ j, (Polynomial.derivative (PW.map (σP idx))).eval (r j) ≠ 0) ∧
                (∀ y, (PW.map (σP idx)).eval y = 0 → ∃ j, r j = y) := fun idx => by
              obtain ⟨y₀, hy₀⟩ := hrootW_ex idx
              obtain ⟨hr_inj', hr_eq', hr_all'⟩ :=
                artinSchreier_split_roots p f ιF hcardF (σP idx rhsW) y₀ hy₀
              let eF : Fin (p ^ f) ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
              let r : Fin (p ^ f) → E := fun j => y₀ + ιF (eF j)
              have hr_inj : Function.Injective r := hr_inj'.comp eF.injective
              have hr_eq : ∀ j, (r j) ^ (p ^ f) - r j = σP idx rhsW := fun j => hr_eq' (eF j)
              have hr_all : ∀ y, y ^ (p ^ f) - y = σP idx rhsW → ∃ j, r j = y := fun y hy => by
                obtain ⟨c, hc⟩ := hr_all' y hy
                exact ⟨eF.symm c, by dsimp only [r]; rw [eF.apply_symm_apply]; exact hc.symm⟩
              have hPmap : PW.map (σP idx) = X ^ (p ^ f) - X - C (σP idx rhsW) := by
                dsimp only [PW, stepPoly]
                simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
                  Polynomial.map_C, map_one, one_mul]
              have hderiv : Polynomial.derivative (PW.map (σP idx)) = -1 := by
                rw [hPmap, Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
                  Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
                have hfpos : 1 ≤ f := by
                  by_contra h0
                  have hf0 : f = 0 := by omega
                  rw [hf0, pow_zero] at hq
                  omega
                have hpf0 : ((p ^ f : ℕ) : E) = 0 := by
                  rw [Nat.cast_pow, CharP.cast_eq_zero E p, zero_pow (by omega)]
                rw [hpf0, map_zero, zero_mul, zero_sub]
              refine ⟨r, hr_inj, fun j => ?_, fun j => ?_, fun y hy => ?_⟩
              · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C]; exact sub_eq_zero.mpr (hr_eq j)
              · rw [hderiv, eval_neg, eval_one]; exact neg_ne_zero.mpr one_ne_zero
              · rw [hPmap, eval_sub, eval_sub, eval_pow, eval_X, eval_C] at hy
                exact hr_all y (sub_eq_zero.mp hy)
            let rW := fun idx => Classical.choose (hsplitW idx)
            have hrW_spec := fun idx => Classical.choose_spec (hsplitW idx)
            have hdetP' : IsUnit (Matrix.of fun idx₁ idx₂ => σP idx₁ (bP idx₂)).det := by
              convert hdetP using 2
              apply Matrix.ext; intro idx₁ idx₂
              simp only [Matrix.of_apply, bP, Basis.smulTower_apply, Algebra.smul_def]; rfl
            obtain ⟨σN, τN, hτN_base, hτN_const, hσN_of, _, _, hσN_all, hdetN⟩ :=
              adjoinRoot_step_split_branches (b := bP) (Φ := Φ) (σ := σP) (τ := τP)
                hτP_alg hτP_const hdetP' (p ^ f) (by omega) 1 rhsW (Or.inr hq) rW
                (fun idx => (hrW_spec idx).1) (fun idx => (hrW_spec idx).2.1)
                (fun idx => (hrW_spec idx).2.2.1) (fun idx => (hrW_spec idx).2.2.2)
            let eW : ((AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin t → Fin (p ^ f))) ×
                Fin (p ^ f) ≃
                (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin (t + 1) → Fin (p ^ f)) :=
              { toFun := fun ⟨⟨i0, tail⟩, head⟩ => (i0, Fin.cons head tail)
                invFun := fun ⟨i0, bv⟩ => ((i0, fun j => bv j.succ), bv 0)
                left_inv := fun ⟨⟨i0, tail⟩, head⟩ => by
                  dsimp only
                  apply Prod.ext
                  · apply Prod.ext
                    · rfl
                    · funext j; simp only [Fin.cons_succ]
                  · simp only [Fin.cons_zero]
                right_inv := fun ⟨i0, bv⟩ => by
                  dsimp only
                  apply Prod.ext
                  · rfl
                  · funext j
                    refine Fin.cases ?_ ?_ j
                    · simp only [Fin.cons_zero]
                    · intro k; simp only [Fin.cons_succ] }
            refine ⟨fun idx => σN (eW.symm idx), fun idx => τN (eW.symm idx), ?_, ?_, ?_, ?_⟩
            · intro idx a
              have h1 := hτN_base (eW.symm idx) a
              change τN (eW.symm idx) (AdjoinRoot.of PW (algebraMap A prevW.Ring a)) = Φ a at h1
              rwa [halgP a] at h1
            · intro idx z; exact hτN_const (eW.symm idx) z
            · intro ψ hψ
              let ψP : prevW.Ring →+* E := ψ.comp (AdjoinRoot.of PW)
              have hψP : ψP.comp (prevW.baseMap.comp prev.baseMap) = φ₀ :=
                RingHom.ext fun a => DFunLike.congr_fun hψ a
              obtain ⟨β, hβ, hβ_uniq⟩ := hσP_all ψP hψP
              obtain ⟨j, hj, hj_uniq⟩ := hσN_all β ψ hβ.symm
              refine ⟨eW (β, j), by dsimp only; rw [eW.symm_apply_apply]; exact hj, fun idx' hidx' => ?_⟩
              let p' := eW.symm idx'
              have hp' : σN p' = ψ := hidx'
              have hβ' : σP p'.1 = ψP := by
                apply RingHom.ext; intro z
                rw [← hσN_of p' z, hp']; rfl
              have hp1 : p'.1 = β := hβ_uniq p'.1 hβ'
              have hp2 : p'.2 = j := by
                apply hj_uniq p'.2
                have hpair : (β, p'.2) = p' := Prod.ext hp1.symm rfl
                rw [hpair]; exact hp'
              have hpeq : p' = (β, j) := Prod.ext hp1 hp2
              rw [← eW.apply_symm_apply idx']; exact congrArg eW hpeq
            · have hbasis_eq : ∀ qIdx : ((AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) ×
                    (Fin t → Fin (p ^ f))) × Fin (p ^ f),
                  (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                    (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1)).algebraMap
                      (bKum (eW qIdx).1) *
                    iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1) (eW qIdx).2 =
                  AdjoinRoot.of PW (bP qIdx.1) * (AdjoinRoot.root PW) ^ qIdx.2.val := by
                rintro ⟨⟨i0, tail⟩, head⟩
                dsimp only [bP, eW, Equiv.coe_fn_mk]
                let bW : Module.Basis (Fin t → Fin (p ^ f)) stKum.Ring prevW.Ring :=
                  iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                    (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum t
                apply Eq.trans (HayesCharacters.BridgeHelpers.iterWild_smulTower_step_eq
                  (p ^ f) hq (prev.baseMap (uA n)) (fun k => prev.baseMap (cA (pl.α k)))
                  (fun k => prev.baseMap (cA (pl.β k))) stKum t (bKum i0) tail head)
                apply congrArg (fun x : prevW.Ring => AdjoinRoot.of PW x * (AdjoinRoot.root PW) ^ head.val)
                exact ((Algebra.smul_def (bKum i0) (bW tail)).symm).trans
                  (Basis.smulTower_apply bKum bW (i0, tail)).symm
              exact isUnit_det_of_eq (by
                  apply Matrix.ext; intro idx₁ idx₂
                  change σN (eW.symm idx₁) ((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                      (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1)).algebraMap
                        (bKum idx₂.1) *
                      iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum (t + 1) idx₂.2) =
                    σN (eW.symm idx₁) (AdjoinRoot.of PW (bP (eW.symm idx₂).1) *
                      (AdjoinRoot.root PW) ^ (eW.symm idx₂).2.val)
                  rw [← hbasis_eq (eW.symm idx₂), eW.apply_symm_apply])
                (reindex_det_isUnit eW eW _ hdetN)

      obtain ⟨σW, τW, hτW_base, hτW_const, hσW_all, hdetW⟩ := hwild_on_stKum pl.depth le_rfl
      let eAssoc : AffineTowerIdx (p ^ f) ell places (n + 1) ≃
          (AffineTowerIdx (p ^ f) ell places n × Fin (p ^ f - 1)) × (Fin pl.depth → Fin (p ^ f)) :=
        { toFun := fun ⟨iPrev, ⟨jKum, wDig⟩⟩ => ((iPrev, jKum), wDig)
          invFun := fun ⟨⟨iPrev, jKum⟩, wDig⟩ => (iPrev, (jKum, wDig))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      refine ⟨fun idx => σW (eAssoc idx), fun idx => τW (eAssoc idx),
        fun idx a => hτW_base (eAssoc idx) a,
        fun idx z => hτW_const (eAssoc idx) z,
        fun ψ hψ => ?_, ?_⟩
      · obtain ⟨p0, hp0, huniq⟩ := hσW_all ψ hψ
        exact ⟨eAssoc.symm p0, by dsimp only; rw [eAssoc.apply_symm_apply]; exact hp0, fun idx' hidx' => by
          rw [← eAssoc.symm_apply_apply idx']; exact congrArg eAssoc.symm (huniq (eAssoc idx') hidx')⟩
      · have hbasis_eq : ∀ idx : AffineTowerIdx (p ^ f) ell places (n + 1),
            b idx = (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth).algebraMap
                  (bKum (eAssoc idx).1) *
              iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth (eAssoc idx).2 := by
          rintro ⟨iPrev, ⟨jKum, wDig⟩⟩
          dsimp only [b, eAssoc, Equiv.coe_fn_mk]
          rw [affineTowerBasis_succ_apply', twistedLangBasis_apply', hbKum_apply, map_mul, map_pow, mul_assoc]
          have hbase_kum :
              (iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
                stKum pl.depth).algebraMap (algebraMap prev.Ring stKum.Ring (bPrev iPrev)) =
              (iterWildStage (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
                stKum pl.depth).baseMap (bPrev iPrev) :=
            iterWildAlgebra_map_baseMap_bridge (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
              stKum pl.depth (bPrev iPrev)
          exact congrArg (· * (((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
              stKum pl.depth).algebraMap (@id stKum.Ring (AdjoinRoot.root P0))) ^ jKum.val *
            iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
              (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
              stKum pl.depth wDig)) hbase_kum.symm
        exact isUnit_det_of_eq (by
            apply Matrix.ext; intro idx₁ idx₂
            change σW (eAssoc idx₁) (b idx₂) =
              σW (eAssoc idx₁) ((iterWildAlgebra (p ^ f) hq (prev.baseMap (uA n))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth).algebraMap
                  (bKum (eAssoc idx₂).1) *
                iterWildBasis (p ^ f) hq (prev.baseMap (uA n))
                  (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) stKum pl.depth (eAssoc idx₂).2)
            exact congrArg (σW (eAssoc idx₁)) (hbasis_eq idx₂))
          (reindex_det_isUnit eAssoc.symm eAssoc.symm _ hdetW)


end
end HayesCharacters.MovedPointBound
