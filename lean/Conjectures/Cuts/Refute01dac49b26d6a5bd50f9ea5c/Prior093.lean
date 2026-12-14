import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior022
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior024
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior025
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior032
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior036
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior092

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
section
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]

structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}

namespace Model

variable (m : Model l φ)
include m

lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]

lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]

lemma eq_zero (x : A) : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] with i h h1
  rw [mul_inv_cancel₀ hx, h1] at h
  exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx

lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h

lemma pure [Finite X] {L : Layout S X} {T : X → A} (h : L.Pure T) :
    ∀ᶠ i in l, L.Pure (φ i ∘ T) := by
  obtain ⟨s, c, f, hf, h⟩ := h
  have eqn (x : X) : ∀ᶠ i in l, φ i (T x) = φ i c * ∏ a ∈ s, φ i (f a x) := by
    filter_upwards [m.mul c (∏ a ∈ s, f a x), m.prod s (fun a => f a x)] with i h₁ h₂
    rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  exact ⟨s, φ i c, fun a x => φ i (f a x),
    fun a x y e => congrArg (φ i) (hf a x y e), hi⟩

lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [m.sum Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]

end Model

def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)

namespace Model

lemma tracks_triv (m : Model l φ) :
    Tracks l φ (fun _ => trivAV _) (trivAV A) := by
  intro x
  filter_upwards [m.eq_zero x] with i h
  rw [trivAV_apply, trivAV_apply]
  classical
  exact if_congr h rfl rfl

lemma track_of_stable [l.NeBot] (m : Model l φ)
    (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩, hf⟩
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
    rw [← hxy, ← hx, ← hy, e, map_mul]
  · intro x
    obtain ⟨i, hi⟩ := (hf x).exists
    change 0 ≤ f x
    rw [← hi]
    exact (w i).nonneg _
  · intro x
    obtain ⟨i, hi, e⟩ := ((hf x).and (m.eq_zero x)).exists
    change f x = 0 ↔ _
    rw [← hi, (w i).eq_zero, e]
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
    change f (x + y) ≤ f x + f y
    rw [← hxy, ← hx, ← hy, e]
    exact (w i).add_le _ _

def flexPrice [l.NeBot] (m : Model l φ) (tr : Tracks l φ w v)
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    obtain ⟨i, hx, hy, hxy, e⟩ := ((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
    rw [← hxy, ← hx, ← hy, e]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        refine ge_of_tendsto (hp L T) ?_
        filter_upwards [tr (T x)] with i hi
        rw [← hi]
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
    filter_upwards [tr c, eventually_all.mpr fun x => m.mul c (T x)] with i hi h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, hi]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
    filter_upwards [m.pure hf, tr.all f, m.transfer h] with i hi htr h'
    exact (P i).mono_kernel hi (fun z => (htr z).le.trans (hv z)) h'

end Model

def Converges (l : Filter I) (φ : ∀ i, A → F i)
    (P : ∀ i, FlexPrice S (w i)) (Q : FlexPrice S v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
    Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (Q.val L T))

lemma Converges.real {P : ∀ i, FlexPrice S (w i)} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ)
    [Finite X] (L : Layout S X) (T : X → A) :
    Tendsto (fun i => (P i).real L (φ i ∘ T)) l (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · refine tendsto_const_nhds.congr' ((m.comp_zero (X := X)).mono fun i hi => ?_)
    simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h L T).congr' ((m.eq_zero (T x)).mono fun i hi => (P i).val_eq_real _ ?_)
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩

namespace Model

theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W (w i)) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [tr.all T] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        hb ⟨x, congrArg logBot (hi x).symm⟩)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨{
    toFlexPrice := m.flexPrice tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))

theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  refine ⟨⟨Q, ?_⟩, hQ⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
    (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
    (.of_forall fun i => (P i).hom _ _ ha)

end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}

def pointwise (P : FlexPrice S v) (T : Raw K S) : WithBot ℝ := P.val T.lay T.val

instance : TopologicalSpace (FlexPrice S v) :=
  .induced pointwise inferInstance

lemma isEmbedding_pointwise : IsEmbedding (pointwise (S := S) (v := v)) :=
  ⟨⟨rfl⟩, by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    suffices @f = @g by cases this; rfl
    funext X _ L T
    exact congrFun h (.of L T)⟩

instance : T2Space (FlexPrice S v) :=
  isEmbedding_pointwise.t2Space


lemma continuous_val [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.val L T) :=
  (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous

lemma continuous_of_val {Y : Type*} [TopologicalSpace Y] {p : Y → FlexPrice S v}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) T, Continuous fun y => (p y).val L T) :
    Continuous p :=
  isEmbedding_pointwise.continuous_iff.2 (continuous_pi fun _ => h _ _)


lemma continuous_real [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.real L T) := by
  by_cases h : T = 0
  · exact continuous_const.congr (f := fun _ => (⊥ : WithBot ℝ).unbotD 0)
      (fun P => congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val L T) fun P => mt P.val_eq_bot.1 h

open Filter

lemma isClosedEmbedding_pointwise :
    IsClosedEmbedding (pointwise (S := S) (v := v)) where
  toIsEmbedding := isEmbedding_pointwise
  isClosed_range := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩

lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Cost
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K S X Y : Type} [Field K] (v : AbsoluteValue K ℝ)

def logSup (T : X → K) : WithBot ℝ := ⨆ x, logBot (v (T x))

variable [Finite X] [Finite Y]

lemma entry_le_logSup (T : X → K) (x : X) :
    logBot (v (T x)) ≤ logSup v T :=
  Finite.le_ciSup (fun x => logBot (v (T x))) x

omit [Finite X] in
lemma logSup_le {T : X → K} {a : WithBot ℝ}
    (h : ∀ x, logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
  ciSup_le' h

omit [Finite X] in
lemma logSup_nonpos {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    logSup v T ≤ 0 :=
  logSup_le v fun x => (logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one

lemma logSup_eq_bot (T : X → K) : logSup v T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have := entry_le_logSup v T x
    rwa [h, le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  · rintro rfl
    exact le_bot_iff.mp <| logSup_le v (by simp)

lemma add_logSup_le {a b : WithBot ℝ} {T : X → K}
    (h : ∀ x, a + logBot (v (T x)) ≤ b) : a + logSup v T ≤ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
    simp
  obtain ⟨x, hx⟩ := Finite.exists_max (fun x => logBot (v (T x)))
  exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)

lemma logSup_tmul (T : X → K) (U : Y → K) :
    logSup v (tmul T U) = logSup v T + logSup v U := by
  apply le_antisymm
  · refine logSup_le v fun i => ?_
    rw [tmul_apply, map_mul, logBot_mul]
    exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
  · refine add_logSup_le v fun y => ?_
    rw [add_comm]
    refine add_logSup_le v fun x => ?_
    rw [add_comm, ← logBot_mul, ← map_mul]
    exact entry_le_logSup v (tmul T U) (x, y)

lemma logSup_smul (c : K) (T : X → K) :
    logSup v (c • T) = logBot (v c) + logSup v T := by
  apply le_antisymm
  · refine logSup_le v fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, logBot_mul]
    exact add_le_add le_rfl (entry_le_logSup ..)
  · refine add_logSup_le v fun x => ?_
    rw [← logBot_mul, ← map_mul]
    exact entry_le_logSup v (c • T) x

variable {v} (hv : IsNonarchimedean v)
include hv

lemma logBot_sum_le {I : Type*} [Fintype I] {t : I → K} {a : WithBot ℝ}
    (h : ∀ i, logBot (v (t i)) ≤ a) : logBot (v (∑ i, t i)) ≤ a := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact (logBot_mono (v.nonneg _) hi).trans (h i)

lemma logSup_sum_le {I : Type*} [Fintype I] {T : I → X → K} {a : WithBot ℝ}
    (h : ∀ i, logSup v (T i) ≤ a) : logSup v (∑ i, T i) ≤ a := by
  refine logSup_le v fun x => ?_
  rw [Finset.sum_apply]
  exact logBot_sum_le hv fun i => (entry_le_logSup ..).trans (h i)

def cost (H : FlexPrice S (trivAV K)) : FlexPrice S v where
  ultra := hv
  val L T := H.val L T + logSup v T
  val_eq_bot := by simp [H.val_eq_bot, logSup_eq_bot]
  val_tmul L M T U := by
    rw [H.val_tmul, logSup_tmul, add_add_add_comm]
  val_smul L c T := by
    rw [H.val_smul, logSup_smul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [trivAV_eq_one hc, logBot_one, zero_add, add_left_comm]
  mono_kernel hk hi h := by
    refine add_le_add (H.mono_kernel hk (fun _ => trivAV_le_one _) h) ?_
    refine logSup_le v fun y => ?_
    rw [h]
    refine logBot_sum_le hv fun x => ?_
    rw [map_mul]
    exact (logBot_mono (mul_nonneg (v.nonneg _) (v.nonneg _))
      (mul_le_of_le_one_right (v.nonneg _) (hi _))).trans (entry_le_logSup ..)

lemma cost_val (H : FlexPrice S (trivAV K)) (L : Layout S X) (T : X → K) :
    (cost hv H).val L T = H.val L T + logSup v T := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Hull
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

def offers (f : A → ℝ) (x : A) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧
    r = ∑ i, f (y i)}

def hull (f : A → ℝ) (x : A) := sInf (offers f x)

lemma single_mem_offers (f : A → ℝ) (x : A) : f x ∈ offers f x :=
  ⟨Unit, inferInstance, fun _ => x, by rw [Fintype.sum_unique], by rw [Fintype.sum_unique]⟩

lemma offers_nonempty (f : A → ℝ) (x : A) : (offers f x).Nonempty :=
  ⟨_, single_mem_offers ..⟩

variable {f : A → ℝ} {g : B → ℝ} (hf : ∀ x, 0 ≤ f x)
include hf

lemma offers_lower (x : A) : 0 ∈ lowerBounds (offers f x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf _

lemma hull_glb (x : A) : IsGLB (offers f x) (hull f x) :=
  isGLB_csInf (offers_nonempty ..) ⟨_, offers_lower hf _⟩

lemma hull_nonneg (x : A) : 0 ≤ hull f x := (hull_glb hf _).2 (offers_lower hf _)

lemma hull_le (x : A) : hull f x ≤ f x := (hull_glb hf _).1 (single_mem_offers ..)

lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
  exact ⟨Empty, inferInstance, 0, by simp, by simp⟩

lemma hull_add_le (x y : A) :
    hull f (x + y) ≤ hull f x + hull f y := by
  apply ((hull_glb hf _).add (hull_glb hf _)).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact (hull_glb hf _).1 ⟨I ⊕ J, inferInstance, Sum.elim z u, by simp, by simp⟩

lemma hull_sum_le {I : Type*} (s : Finset I) (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f (x i) :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A) (f := fun i => .ofAdd (x i)) s
    (fun x => hull f x.toAdd) (hull_zero hf).le (fun _ _ => hull_add_le hf ..)

lemma hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, g (e x) ≤ r * f x) (x : A) :
    hull g (e x) ≤ r * hull f x := by
  apply ((hull_glb hf _).mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp only
  rw [map_sum, Finset.mul_sum]
  exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
    (hull_le hg _).trans (h _)

lemma hull_map_le (hg : ∀ y, 0 ≤ g y) (e : A →+ B)
    (h : ∀ x, g (e x) ≤ f x) (x : A) :
    hull g (e x) ≤ hull f x := by
  rw [← one_mul (hull f x)]
  exact hull_map_le_mul hf hg e zero_le_one (by simpa) x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Eigenvector
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1

  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring

  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le

  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩

  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim

theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable {M : Type*} [CommMonoid M] {p q : M → ℝ}

def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone

lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)

lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh

lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let E : Extract M := {
    ok := OrbitCone p
    e := 1
    act := (· * ·)
    nonneg h := h.nonneg hn
    smul h c hc I _ a b x y hh := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
    add h h' I _ a b x y hh := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h a b x y hh) (h' a b x y hh)
    shift h z I _ a b x y hh :=
      h a b (z * x) (fun i => z * y i) fun t => by
        simpa only [mul_assoc, mul_left_comm z] using hh (z * t)
    unit _ _ := congrArg _ (mul_one _)
    commute _ _ _ _ := congrArg _ (mul_left_comm ..)
    bound z := by
      obtain ⟨C, h⟩ := hb z
      exact ⟨C, fun q hq => hq.le_mul (by simpa using h)⟩
    closed := by
      simp only [OrbitCone, Set.ofPred_forall]
      repeat' refine isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  }
  obtain ⟨q, ⟨hq, h1⟩, hm, hg⟩ := E.find (p := p) ⟨refl p, hu⟩ x
  refine ⟨⟨⟨q, h1⟩, hm⟩, hq, fun b h => ?_⟩
  simpa [E] using hg b h

end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter

private def expW (w : ℝ) (x : WithBot ℝ) := expBot (scaleBot w⁻¹ x)

private lemma expW_add (w x y) :
    expW w (x + y) = expW w x * expW w y := by
  simp only [expW, scaleBot_add, expBot_add]

private lemma expW_zero (w) : expW w 0 = 1 := by simp [expW]

private lemma expW_bot (w) : expW w ⊥ = 0 := by simp [expW]

private lemma expW_nsmul (w) (n : ℕ) (x) : expW w (n • x) = expW w x ^ n := by
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]

private lemma expW_soft {w} (hw : 0 < w) {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW w (soft w f) = ∑ i, expW w (f i) :=
  expBot_soft hw.ne' _

private lemma expW_nonneg (w x) : 0 ≤ expW w x := expBot_nonneg _

private lemma expW_strictMono {w : ℝ} (hw : 0 < w) : StrictMono (expW w) :=
  expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))

variable {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
  (p : FlexPrice S v)

private abbrev chip [Finite X] (L : Layout S X) (T : X → K) :=
  (Raw.of L T).obj

private lemma mul_chip [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    (T : X → K) (U : Y → K) :
    chip L T * chip M U = chip (L.prod M) (tmul T U) := rfl

private def rate (w : ℝ) [Finite X] (L : Layout S X) : (X → K) → ℝ :=
  hull (fun T => expW w (p.val L T))

private lemma rate_nonneg (w) [Finite X] (L : Layout S X) (T) :
    0 ≤ rate p w L T :=
  hull_nonneg (fun _ => expW_nonneg ..) _

private lemma rate_zero (w) [Finite X] (L : Layout S X) :
    rate p w L 0 = 0 :=
  hull_zero (fun _ => expW_nonneg ..)

variable {w : ℝ} (hw : 0 < w)
include hw

section

variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}

private lemma rate_map (e : (X → K) →+ (Y → K))
    (h : ∀ T, p.val M (e T) ≤ p.val L T) (T : X → K) :
    rate p w M (e T) ≤ rate p w L T :=
  hull_map_le (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e
    (fun _ => (expW_strictMono hw).monotone (h _)) T

private lemma rate_map_mul (e : (X → K) →+ (Y → K)) {a : WithBot ℝ}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) (T : X → K) :
    rate p w M (e T) ≤ expW w a * rate p w L T :=
  hull_map_le_mul (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e (expW_nonneg ..)
    (fun _ => ((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T

private lemma rate_pull {f : Y → X} (hf : M.Local L f) (T : X → K) :
    rate p w M (T ∘ f) ≤ rate p w L T :=
  rate_map p hw ⟨⟨fun T => T ∘ f, rfl⟩, fun _ _ => rfl⟩
    (fun T => p.val_pull_le T hf) T

private lemma rate_tmul (L : Layout S X) (M : Layout S Y) (T U) :
    rate p w (L.prod M) (tmul T U) ≤ expW w (p.val L T) * rate p w M U :=
  rate_map_mul p hw
    ⟨⟨tmul T, funext fun _ => mul_zero _⟩, fun _ _ => funext fun _ => mul_add ..⟩
    (fun U => (p.val_tmul L M T U).le) U

private lemma rate_smul (L : Layout S X) (c : K) (T : X → K) :
    rate p w L (c • T) = expW w (logBot (v c)) * rate p w L T := by
  have h (d : K) (U : X → K) :
      rate p w L (d • U) ≤ expW w (logBot (v d)) * rate p w L U :=
    rate_map_mul p hw ⟨⟨(d • ·), smul_zero _⟩, smul_add _⟩
      (fun U => (p.val_smul L d U).le) U
  by_cases hc : c = 0
  · simp [hc, rate_zero, expW_bot]
  apply le_antisymm (h ..)
  have hh := mul_le_mul_of_nonneg_left (h c⁻¹ (c • T)) (expW_nonneg w (logBot (v c)))
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at hh

end

private lemma rate_le_rel {r s : Raw K S} (h : r.Rel s) :
    rate p w r.lay r.val ≤ rate p w s.lay s.val := by
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  · rw [funext h]
    exact rate_pull p hw he _
  · rw [hr, rate_zero]
    exact rate_nonneg ..

private def envelope : Obj K S → ℝ :=
  Quotient.lift (fun r => rate p w r.lay r.val) fun _ _ h =>
    le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))

private lemma envelope_chip [Finite X] (L : Layout S X) (T) :
    envelope p hw (chip L T) = rate p w L T := rfl

private lemma envelope_nonneg (x) : 0 ≤ envelope p hw x := by
  induction x using Obj.induct
  exact rate_nonneg ..

private lemma envelope_one : envelope p hw 1 = 1 := by
  let L := Layout.subsingle S Unit
  let T : Unit → K := fun _ => 1
  change hull (fun U => expW w (p.val L U)) T = 1
  apply le_antisymm
  · exact (hull_le (fun _ => expW_nonneg ..) _).trans_eq (by rw [p.val_one, expW_zero])

  apply (hull_glb (fun _ => expW_nonneg ..) _).2
  rintro _ ⟨I, _, U, h, rfl⟩
  have he := congrFun h ()
  rw [Finset.sum_apply] at he
  rcases isEmpty_or_nonempty I with he' | hn
  · simp [T] at he
  obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty
    (fun i => U i ()) Finset.univ_nonempty
  rw [he, show T () = 1 from rfl, map_one] at hi
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => expW_nonneg ..) (Finset.mem_univ i))
  rw [← expW_zero w]
  exact (expW_strictMono hw).monotone
    ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))

private lemma envelope_bound [Finite X] (L : Layout S X) (T) (t : Obj K S) :
    envelope p hw (chip L T * t) ≤ expW w (p.val L T) * envelope p hw t := by
  induction t using Obj.induct
  exact rate_tmul p hw ..

section

variable {p} {hw} {q : Obj K S →* ℝ} (hq : OrbitCone (envelope p hw) q)
include hq

private lemma q_nonneg (x) : 0 ≤ q x :=
  hq.nonneg (envelope_nonneg p hw) _

private lemma q_upper [Finite X] (L : Layout S X) (T) :
    q (chip L T) ≤ expW w (p.val L T) :=
  hq.bound (map_one q) (envelope_bound p hw L T)

private lemma q_eq_zero [Finite X] (L : Layout S X) (T) :
    q (chip L T) = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have lower : expW w (logBot (v (T x))) * q 1 ≤ 1 * q (chip L T) := by
      apply hq.coeff_le
      rintro t
      obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
      rw [one_mul, one_mul]
      change _ * rate p w M U ≤ rate p w (L.prod M) (tmul T U)
      rw [← rate_smul p hw]
      exact rate_pull p hw ((M.local_const L x).prod M.local_id) (tmul T U)
    rw [map_one, mul_one, h, one_mul, ← expW_bot w, (expW_strictMono hw).le_iff_le,
      le_bot_iff, logBot_eq_bot, v.eq_zero] at lower
    exact lower
  · rintro rfl
    exact le_antisymm (by simpa [expW_bot] using q_upper hq L 0) (q_nonneg hq _)

private lemma q_smul [Finite X] (L : Layout S X) (c : K) (T) :
    q (chip L (c • T)) = expW w (logBot (v c)) * q (chip L T) := by
  have he (t) : envelope p hw (chip L (c • T) * t) =
      expW w (logBot (v c)) * envelope p hw (chip L T * t) := by
    obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
    change rate p w (L.prod M) (tmul (c • T) U) = _ * rate p w (L.prod M) (tmul T U)
    rw [show tmul (c • T) U = c • tmul T U from funext fun _ => mul_assoc .., rate_smul p hw]
  apply le_antisymm (hq.le_mul fun t => (he t).le)
  rw [← one_mul (q (chip L (c • T)))]
  exact hq.coeff_le fun t => by rw [one_mul, he]

private lemma q_sum [Finite X] (L : Layout S X) {I : Type} [Fintype I] (T : I → X → K) :
    q (chip L (∑ i, T i)) ≤ ∑ i, q (chip L (T i)) := by
  apply hq.le_sum
  intro t
  obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
  change rate p w (L.prod M) (tmul (∑ i, T i) U) ≤ ∑ i, rate p w (L.prod M) (tmul (T i) U)
  rw [show tmul (∑ i, T i) U = ∑ i, tmul (T i) U by ext; simp [Finset.sum_mul]]
  exact hull_sum_le (fun _ => expW_nonneg ..) ..

private lemma q_mono [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y} {T U}
    {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    q (chip M U) ≤ q (chip L T) := by
  apply hq.le
  intro t
  obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
  change rate p w (M.prod N) (tmul U V) ≤ rate p w (L.prod N) (tmul T V)

  let e : (X × Z → K) →+ (Y × Z → K) := {
    toFun A yz := ∑ x, A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U V = e (tmul T V) from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..]
  apply rate_map p hw e
  intro A
  have hl : ((M.prod N).prod L).Local (L.prod M) (fun t => (t.2, t.1.1)) :=
    fun _ _ _ h => ⟨h.2, h.1.1⟩
  exact p.val_le_of_pull_contract L (fun t => (t.2, t.1.2)) _
    (fun _ _ _ h => ⟨h.2, h.1.2⟩) (hf.pull hl) (fun _ => hi _) (fun _ => rfl)

private def minorant : FlexPrice S v where
  val L T := scaleBot w (logBot (q (chip L T)))
  ultra := p.ultra
  val_eq_bot := by intros; rw [scaleBot_eq_bot, logBot_eq_bot, q_eq_zero hq]
  val_tmul L M T U := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
  val_smul L c T := by
    rw [q_smul hq, logBot_mul, scaleBot_add, expW, logBot_expBot,
      scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
  mono_kernel hf hi h := scaleBot_mono hw.le (logBot_mono (q_nonneg hq _) (q_mono hq hf hi h))

private lemma expW_minorant [Finite X] (L : Layout S X) (T) :
    expW w ((minorant hq).val L T) = q (chip L T) := by
  simp only [minorant, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
    scaleBot_one, expBot_logBot (q_nonneg hq _)]

end

theorem exists_minorant [Finite X] (L : Layout S X) (T : X → K) :
    ∃ m : FlexPrice S v,
      (∀ {Y : Type} [Finite Y] (M : Layout S Y) (U), m.val M U ≤ p.val M U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K),
        m.val M (∑ i, U i) ≤ soft w (fun i => m.val M (U i))) ∧
      ∀ b : WithBot ℝ, m.val L T < b → ∀ᶠ n : ℕ in atTop,
        ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → K),
          ∑ i, U i = tpow T n ∧ soft w (fun i => p.val (L.pow n) (U i)) < n • b := by
  have hbound : ∀ x, ∃ C, ∀ t, envelope p hw (x * t) ≤ C * envelope p hw t := by
    intro x
    induction x using Obj.induct with
    | mk r => exact ⟨_, envelope_bound p hw r.lay r.val⟩
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract (envelope_nonneg p hw) (envelope_one ..)
    hbound (chip L T)
  refine ⟨minorant hq, fun M U => ?_, fun M U => ?_, fun b hb => ?_⟩
  · rw [← (expW_strictMono hw).le_iff_le, expW_minorant]
    exact q_upper hq ..
  · rw [← (expW_strictMono hw).le_iff_le, expW_soft hw]
    simp only [expW_minorant]
    exact q_sum hq ..
  rw [← (expW_strictMono hw).lt_iff_lt, expW_minorant] at hb
  filter_upwards [hg _ hb] with n hn
  have he : chip (L.pow n) (tpow T n) = chip L T ^ n := (Raw.of L T).power_obj n
  rw [← expW_nsmul, ← he, envelope_chip, rate, hull] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt (offers_nonempty ..) hn
  refine ⟨I, inferInstance, U, hU, ?_⟩
  rwa [← (expW_strictMono hw).lt_iff_lt, expW_soft hw]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Admissible
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Filter

variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}

def BelowCost (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
    p.val L T ≤ H.val L T + logSup v T

def Admissible (p : FlexPrice Plane v) : Prop :=
  BelowCost H p ∧ ∀ s : Finset Plane, s.Nonempty → p.Fold s (width s)

abbrev Points (v : AbsoluteValue K ℝ) := {p : FlexPrice Plane v // Admissible H p}

instance : CompactSpace (Points H v) := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove (C := {p : FlexPrice Plane v | Admissible H p}) ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))

variable {p : FlexPrice Plane v} {s : Finset Plane} {w : ℝ}
  {X : Type} [Finite X]

lemma upper {H : ColdPrice K} (hp : BelowCost H p)
    (L : Layout Plane X) {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    p.val L T ≤ H.val L T :=
  (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))

lemma cold_shared (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    H.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) =
      ↑(width s * Real.log (Fintype.card I)) := by
  have := hs.to_subtype
  rw [H.val_shared, Nat.card_eq_fintype_card]
  simp

lemma admissible_of_crude {H : ColdPrice K} (hp : BelowCost H p)
    (hc : ∀ s : Finset Plane, s.Nonempty → p.Crude s) :
    Admissible H p := by
  refine ⟨hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) ?_⟩
  intro I _ _
  rw [← cold_shared H hs I]
  exact upper hp _ (fun _ => by unfold shared; split <;> simp)

private lemma cold_fold (hs : s.Nonempty) (hw : width s ≤ w) :
    H.Fold s w := by
  have h : H.Fold s (width s) := fun hL T => H.val_sum_le_soft hs hL T
  have hn := H.width_nonneg s hs
  apply (h.crude hn).fold_of_shared hs (hn.trans hw)
  intro I _ _
  rw [cold_shared H hs I]
  exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))

lemma split (hv : IsNonarchimedean v) (hs : s.Nonempty)
    {L : Layout Plane X} (hL : L.supp ⊆ s) (hw : width s ≤ w)
    {I : Type} [Fintype I] (U : I → X → K) {a b : ℝ}
    (h : soft w (fun i => H.val L (U i) + logSup v (U i)) ≤ ↑(a + b)) :
    ∃ Z, H.val L Z ≤ ↑a ∧ logSup v ((∑ i, U i) - Z) ≤ ↑b := by

  let C : I → X → K := fun i => if ↑b ≤ logSup v (U i) then U i else 0
  refine ⟨∑ i, C i, ?_, ?_⟩
  · rw [WithBot.coe_add] at h
    apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := b))
    refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
    rw [← soft_add_const]
    refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) ?_) h
    intro i
    dsimp only [C]
    split
    · exact add_le_add le_rfl ‹_›
    · simp
  · rw [← Finset.sum_sub_distrib]
    refine logSup_sum_le hv fun i => ?_
    dsimp only [C]
    split
    · rw [sub_self, (logSup_eq_bot ..).mpr rfl]; exact bot_le
    · rw [sub_zero]; exact le_of_not_ge ‹_›

theorem exists_approx (hv : IsNonarchimedean v) (L : Layout Plane X)
    {T : X → K} (hT : T ≠ 0) :
    ∃ p : Points H v, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
        logSup v (tpow T n - Z) ≤ ↑(n * (p.val.real L T - H.real L T + 2 * δ)) := by

  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨w, hw⟩ := exists_gt (width s)
  have hpos := (H.width_nonneg _ hs).trans_lt hw
  obtain ⟨p, hp, hf, hg⟩ := exists_minorant (cost hv H.toFlexPrice) hpos L T
  have hadm : Admissible H p := by
    refine admissible_of_crude hp fun s' _ => ?_
    have hfold : p.Fold s' w := fun _ U => hf _ U
    exact hfold.crude hpos.le
  refine ⟨⟨p, hadm⟩, fun δ hδ => ?_⟩
  have hb : p.val L T < ↑(p.real L T + δ) := by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hg _ hb] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv hs ((L.supp_pow n).trans hL) hw.le
  refine hU.le.trans_eq ?_
  rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Score
section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology

structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable (C : Setting K)

section
variable (v : C.s)

lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)

def av : AbsoluteValue K ℝ :=
  { add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)
    toFun x := v.val.abv x ^ C.t
    map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
    nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
    eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne'] }

lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl

lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v

private lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]

end

abbrev Space := (v : C.s) → Points C.H (C.av v)

variable {X Y : Type} [Finite X] [Finite Y]

def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T

def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p

def score (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  C.balance L T p + C.t * Price.arch T


lemma continuous_balance (L : Layout Plane X) (T) : Continuous (C.balance L T) := by
  unfold balance gap
  exact continuous_finsetSum _ fun v _ => continuous_const.mul
    (((FlexPrice.continuous_real L T (v := C.av v)).comp
      (continuous_subtype_val.comp (continuous_apply v))).sub continuous_const)


lemma continuous_score (L : Layout Plane X) (T) : Continuous (C.score L T) :=
  (C.continuous_balance ..).add continuous_const

lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

def scores : AddSubmonoid (C.Space → ℝ) :=
  { add_mem' := by
      rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
      exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
        fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
    carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
      T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}
    zero_mem' := by
      refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
      funext p
      rw [score, Price.arch_unit, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
        (p v).val.val_one, C.H.val_one, sub_self, mul_zero] }

lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩

theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)

  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end
