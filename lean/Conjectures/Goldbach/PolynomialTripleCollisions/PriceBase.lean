import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationGauge
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationHeight
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationMinkowski
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPlaces
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationTransference
import Conjectures.Goldbach.PolynomialTripleCollisions.HeightCube
import Conjectures.Goldbach.PolynomialTripleCollisions.HeightLabels
import Conjectures.Goldbach.PolynomialTripleCollisions.HeightPower
import Conjectures.Goldbach.PolynomialTripleCollisions.PriceView
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorBase
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorDisk
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorFlat
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorGrammarEnd
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorHost
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorPatch
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorPhaseA
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorPhaseB
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorRobust
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSeparator
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSoup
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorTropical
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorWire
import Mathlib.Topology.Order.WithTop

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1.
The original files are identified below. Modified for version 4.36.0 by
combining sections, updating proof steps, and using explicit expressions
and standard instances. See the distributed license for details.
-/

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T

structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial

structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))

namespace FlexPrice

variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])

lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl

lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)

lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)

lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]

lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx

lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]

lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))

end

lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

end FlexPrice

lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩

lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)

namespace FlexPrice

variable (P : FlexPrice S v)

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))

end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean
section
noncomputable section

variable {X Y I S K : Type} [CommRing K] {R : Subring K}
  [Finite X] [Fintype I]

open OAI.NumberTheory.Transcendence.Tensor

variable {s : Finset S} {L : Layout S X} {M : Layout S Y}

lemma OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.sum_shared
    {T : X → K} {U : I → Y → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    (h : ∀ i, L.IRes R T M (U i)) :
    (L.prod (Layout.shared (Subtype.val : s → S) I)).IRes R
      (tmul T (OAI.NumberTheory.Transcendence.Tensor.shared s I K)) M (∑ i, U i) := by
  classical
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun i =>
    (hf i).1.factor_nonempty s hs
      ((L.supp_prod M).trans (Set.union_subset hL hM))

  let k (a : s) (p : (X × (s → I)) × Y) :=
    g (p.1.2 a) a (p.1.1, p.2)
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q e
    dsimp only [k]
    rw [e.1.2 a rfl]
    exact (hg _).1 _ _ _ ⟨e.1.1, e.2⟩
  intro y
  simp only [Finset.sum_apply, Fintype.sum_prod_type, tmul_apply,
    fun i => (hf i).2, mul_assoc, ← Finset.mul_sum, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hg i).2, ← Finset.prod_attach]
  rfl

lemma OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock.extract
    {T : I → X → K} {U : Y → K} (ht : OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e)
    (h : ∀ j, L.IRes R (T (e j)) M U) :
    L.IRes R (∑ i, T i) (M.prod (Layout.shared (Subtype.val : s → S) J))
      (tmul U (shared s J K)) := by
  classical
  let := Fintype.ofFinite X
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))

  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ T (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_

  have zero (i) (a : s) (hi : i ≠ e (f a)) :
      T i x * (↑(∏ c, k c (x, y, f)) : K) = 0 := by
    by_cases hx : T i x = 0
    · rw [hx, zero_mul]
    have : k a (x, y, f) = 0 := by
      refine ite_eq_right ?_
      rintro ⟨z, r, hz⟩
      exact hi (ht _ a.property _ _ _ _ r hx hz)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) this, Subring.coe_zero, mul_zero]
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : T (e (f b)) x = 0
    · simp [hx]
    rw [hprod, ← Finset.prod_attach]
    congr 2
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [ite_eq_left (show P a x (f a) from heq.symm ▸
      (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a :=
      not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField

variable {K : Type} [Field K] [NumberField K]

namespace Price

def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)

def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)

end Price

variable {A : Type} [Field A]

namespace ColdPrice

structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T

def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T

def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i

end ColdPrice

def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective : Injective expBot := expBot_strictMono.injective

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt

@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]

@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]

variable {a b : ℝ}

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp

lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]

lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab

lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]

lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]

@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl

@[local simp] lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl

@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]

@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp

@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0

lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]

lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]

lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le

variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl

lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp

@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp

lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))

lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]

lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]

lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)

lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h

variable {K : I → Type*} [∀ i, Fintype (K i)]

lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _

lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl

lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  ·
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _

lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)

private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous

scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) := by
      exact continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h

lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Cost.lean
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]

def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)

def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Arithmetic.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge

variable {K X : Type} [Field K] [NumberField K] [Finite X]

def cost (K : Type) [Field K] [NumberField K] : ℝ :=
  |log (discr K)| / Module.finrank ℚ K + 1

theorem rescale {U : X → K} (hU : U ≠ 0)
    {r : Place K → ℝ} {μ : ℝ} (hr : HasMean r μ) (hμ : μ < -cost K)
    (hu : ∀ (v : FinPlace K) (x : X), v.abv (U x) ≤ exp (r (.fin v))) :
    ∃ c : K, c ≠ 0 ∧ (∀ x, IsIntegral ℤ ((c • U) x)) ∧
      ∀ w : InfinitePlace K, w c ≤ exp (-r (.inf w)) := by
  classical

  let R (v : Place K) := if v.IsInf then r v else log (v.abvMax U)
  have hR : Light R := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [Place.eventually_iff_fin.mp
      (Place.eventually_abvMax (Set.finite_range _) hU)] with v hv
    simp [R, hv]
  have pos (v : Place K) := v.abvMax_pos (Set.finite_range _) hU
  have hRle : mean R ≤ μ := hR.hasMean.le hr (by
    rintro (w | v)
    · simp [R]
    · simp only [R, Place.not_isInf_fin, ↓reduceIte]
      exact (log_le_iff_le_exp (pos _)).mpr (Place.abvMax_le _ (exp_pos _).le (hu v)))
  have hm : cost K < mean (fun v => -R v) := by rw [mean_neg hR]; linarith
  have hexp (v : Place K) (hv : ¬ v.IsInf) :
      exp (-R v) = (v.abvMax U)⁻¹ := by rw [exp_neg]; simp [R, hv, exp_log (pos v)]
  have hexact (v : Place K) (hv : ¬ v.IsInf) : ∃ a, v.abv a = exp (-R v) := by
    have : Nonempty X := (Function.ne_iff.mp hU).nonempty
    obtain ⟨x, hx⟩ := v.exists_eq_abvMax (Set.finite_range U)
    exact ⟨(U x)⁻¹, by rw [map_inv₀, hx, hexp v hv]⟩
  obtain ⟨c, hc, h⟩ := exists_small_scalar hR.neg hexact hm
  refine ⟨c, hc, fun x => ?_, fun w => by
    simpa [R, InfinitePlace.coe_apply] using h (.inf w)⟩
  rw [FinPlace.isIntegral_iff]
  intro v
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  have hv := h (.fin v)
  rw [hexp _ (by simp)] at hv
  exact (mul_le_mul hv (Place.le_abvMax _ (Set.finite_range U) x)
    (v.abv.nonneg _) (inv_nonneg.mpr (pos _).le)).trans (inv_mul_cancel₀ (pos _).ne').le

lemma abv_sum_le (v : FinPlace K) {ι : Type} {s : Finset ι} {f : ι → K} {r : ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp r) : v.abv (∑ i ∈ s, f i) ≤ exp r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (exp_pos r).le
  · obtain ⟨i, hi, h'⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f hs
    exact h'.trans (h i hi)

open scoped Classical in
private lemma cutoff {r : FinPlace K → ℝ} (hr : ∀ᶠ v in cofinite, r v = 0)
    (w : FinPlace K) (z : X → K) :
    ∃ d : K, ∀ v x, v.abv (((if v = w then 1 else 0) - d) * z x) ≤ exp (r v) := by

  let M (v : FinPlace K) := max 1 (v.place.abvMax z)
  let R v := exp (r v) / M v
  have hM v : 0 < M v := zero_lt_one.trans_le (le_max_left ..)
  have hR v : 0 < R v := div_pos (exp_pos _) (hM v)
  have event : ∀ᶠ v in cofinite, 1 ≤ R v := by
    filter_upwards [hr, Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range z))] with v hv hv'
    simp [R, M, hv, hv']
  obtain ⟨d, hone, hoff⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun v _ => hR v) hR event
  refine ⟨d, fun v x => ?_⟩
  rw [map_mul]
  have hx : v.abv (z x) ≤ M v :=
    (v.place.le_abvMax (Set.finite_range z) x).trans (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left hx (v.abv.nonneg _)).trans ((le_div_iff₀ (hM v)).mp ?_)
  by_cases hv : v = w
  · rw [ite_eq_left hv, ← neg_sub, map_neg_eq_map]
    exact (hone v hv).le
  · rw [ite_eq_right hv, zero_sub, map_neg_eq_map]
    exact hoff v hv

lemma glue {s : Finset (FinPlace K)} {r : FinPlace K → ℝ} (hr : ∀ v ∉ s, r v = 0)
    {T : X → K} (hi : ∀ x, IsIntegral ℤ (T x)) {Z : s → X → K}
    (h : ∀ (w : s) x, w.val.abv ((T - Z w) x) ≤ exp (r w)) :
    ∃ d : s → K, ∀ v x, v.abv ((T - ∑ w, d w • Z w) x) ≤ exp (r v) := by
  classical
  have he := s.eventually_cofinite_notMem.mono hr
  choose d hd using fun w : s => cutoff he w (Z w)
  refine ⟨d, fun v x => ?_⟩
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  let y := ∑ w : s, (if v = w then (1 : K) else 0) * Z w x
  rw [← sub_add_sub_cancel (T x) y]
  refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
  · by_cases hv : v ∈ s
    · have hy : y = Z ⟨v, hv⟩ x := by
        unfold y
        rw [Finset.sum_eq_single (⟨v, hv⟩ : s)]
        · simp
        · intro w _ hw
          rw [ite_eq_right (fun e => hw (Subtype.ext e.symm)), zero_mul]
        · simp
      rw [hy]
      exact h ⟨v, hv⟩ x
    · have hy : y = 0 := Finset.sum_eq_zero (fun w _ => by
        rw [ite_eq_right (show v ≠ w from fun e => hv (e ▸ w.property)), zero_mul])
      rw [hy, sub_zero, hr v hv, exp_zero]
      exact (FinPlace.isIntegral_iff _).mp (hi x) v
  · unfold y
    rw [← Finset.sum_sub_distrib]
    exact abv_sum_le v fun w _ => by rw [← sub_mul]; exact hd w v x

lemma hasMean_of_support (s : Finset (FinPlace K))
    {r : Place K → ℝ} (hr : ∀ v ∉ s, r (.fin v) = 0) :
    HasMean r ((∑ v : s, v.val.place.weight * r (.fin v)) +
      ∑ w : InfinitePlace K, (Place.inf w).weight * r (.inf w)) := by
  have h : Light r := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    exact s.eventually_cofinite_notMem.mono hr
  refine ⟨h, ?_⟩
  have hs : Function.HasFiniteSupport fun v => v.weight * r v :=
    h.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs, add_comm,
    finsum_eq_sum_of_support_subset _ (s := s), ← Finset.sum_attach]
  · rfl
  · intro v hv
    by_contra hv'
    exact hv (by simp only [hr v hv', mul_zero])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Restrict.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)

def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx), trivAV_eq_one hx])
  hom L T _ ha := P.hom L (i ∘ T) ha

variable [Finite X]

lemma Price.restrict_val (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).val L T = P.val L (i ∘ T) := rfl

lemma Price.restrict_real (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).real L T = P.real L (i ∘ T) := rfl

lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl

lemma ColdPrice.restrict_real (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).real L T = P.real L (i ∘ T) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Arch.lean
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor
open NumberField

variable {K X Y I : Type} [Field K]

section

variable (v : InfinitePlace K)

lemma archEu_nonneg (T : X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _

@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]

@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]

lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]

lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl

lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩

lemma archEu_sum_le [Finite X] (s : Finset I) (T : I → X → K) :
    archEu v (∑ i ∈ s, T i) ≤ ∑ i ∈ s, archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq : v.embedding ∘ (∑ i ∈ s, T i) = ∑ i ∈ s, (v.embedding ∘ T i) := by
    ext; simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk, eq, WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma archEu_smul [Finite X] (c : K) (T : X → K) :
    archEu v (c • T) = v c * archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact v.val.nonneg _

lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]

lemma archEu_tpi [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (T : ∀ i, A i → K) :
    archEu v (tpi T) = ∏ i, archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Fintype.prod_sum]
  simp only [Finset.prod_pow]

lemma archEu_tpow [Finite X] (T : X → K) (n : ℕ) :
    archEu v (tpow T n) = archEu v T ^ n := by simp [tpow, archEu_tpi]

end

variable [NumberField K]

lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]

lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/ArchOnly.lean
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor

variable {K : Type} [Field K] [NumberField K]

def ArchOnly (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ¬ ∀ n : ℕ, ∃ E Z, tpow T n = E + Z ∧
        (∀ w, archEu w E ≤ Real.exp (-n)) ∧
        H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - 1))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Spec.lean
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter

def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T

def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)

def Price.HeightInput : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ H : ColdPrice K, H.height ∧ H.tpUpper

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sampling.lean
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence Tensor Arith

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]

lemma ProductFormulaAt.sample_nonempty {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) {t : ℝ} (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  classical
  obtain ⟨P, _⟩ := h (Layout.atom 0 Unit) (T := fun _ => 1)
    (fun e => one_ne_zero (congrFun e ())) (fun _ => isIntegral_one) {v} ht
  exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩

lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_, hx⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}

lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2

lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp

lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => ite_eq_right (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl

lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)

lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩

lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)

lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean
section
section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace FlexPrice

theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he

theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)

end FlexPrice

namespace Price

open View

variable (p : Price W v)

section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}

theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h

theorem cost_le_of_res (p : Price W (trivAV K)) {T : X → K} {U : Y → K}
    (h : V.Res T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires (fun _ _ => trivAV_le_one _) h

theorem cost_mono {V' : View S X} (h : V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_le_equiv (e : X ≃ Y) (h : V'.comap e ≤ V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_equiv _ e h hT)

theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])

theorem cost_comap_equiv (V : View S Y) (e : X ≃ Y) (T : Y → K) :
    p.cost (V.comap e) (T ∘ e) = p.cost V T :=
  p.cost_equiv e rfl (fun _ => rfl)

theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)

end

section
variable [Finite X] [Finite Y]

theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))

theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]

theorem cost_map {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = p.val (V.layout.map q) (V.expand T) :=
  p.cost_realize _ V.encode (by rw [Layout.view_map, comap_map, comap_encode]) T

theorem cost_map_eq_bot {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = ⊥ ↔ V.expand T = 0 := by
  rw [cost_map, p.val_eq_bot]

end

theorem cost_mul [Finite X] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {m : X → R} (hm : V.Pure m) :
    p.cost V (fun x => T x * m x) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_mul T hm)

theorem cost_append [Finite X] [Finite Y] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    p.cost (V.prod L.view) (fun a => T a.1 * k a) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_append T hk)

theorem cost_kernel_image [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : V'.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    p.cost (V'.prod L.view) U ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_kernel_image hf hk h)

theorem cost_kernel [Finite X] [Fintype Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (V'.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    p.cost (V.prod L.view) U ≤ p.cost (V.prod V') T :=
  p.cost_le_of_ires hR (ires_kernel hk h)

section
variable [Finite X] {V : View S X}

theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot

theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)

@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero

theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T := by
  rw [cost, expand_smul, p.val_smul]
  rfl

theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T := by
  rw [← h.expand_encode T x]
  exact p.entry_le_val ..

theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x)) := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_atom s T x hx

theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _

theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) :
    0 ≤ p.cost V T :=
  p.val_nonneg V.layout h

end

theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by apply View.ext; intro a b c; simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl

theorem cost_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) (T : ∀ i, A i → K) :
    p.cost (View.pi V) (tpi T) = ∑ i, p.cost (V i) (T i) := by
  have h : (Layout.pi fun i => (V i).layout).view.comap
      (fun x i => (V i).encode (x i)) = View.pi V := by apply View.ext; intro a b c; simp
  rw [cost_realize _ _ _ h, push_tpi, p.val_tpi]
  rfl

theorem cost_tpow [Finite X] (V : View S X) (T : X → K) (n : ℕ) :
    p.cost (V.pow n) (tpow T n) = n • p.cost V T := by
  simp [View.pow, tpow, cost_tpi]

theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1

theorem cost_pi_one {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) :
    p.cost (View.pi V) 1 = ∑ i, p.cost (V i) 1 := by
  rw [← p.cost_tpi]
  congr
  ext; simp

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- Source lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/TensorHeight.lean
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
