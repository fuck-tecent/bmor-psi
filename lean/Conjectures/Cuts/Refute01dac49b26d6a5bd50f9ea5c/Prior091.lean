import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior022
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior024
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior034
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior036
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior041
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior042
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior043
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior047
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior049
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior050
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior051
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior055
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior057
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior067
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior069
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior075
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior080
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior081
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior082
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior083
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior084
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior086
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior090

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

private theorem product_image_441 {I K L F : Type*} [CommMonoid K] [CommMonoid L]
    [FunLike F K L] [MonoidHomClass F K L] (f : F) (g : I → K) (s : Finset I) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := map_prod f g s

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology AffineMap

variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dist_move (x y z : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (lineMap x y t) z ^ 2 =
      (1-t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1-t) * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x z, dist_comm y z, dist_comm x y]
  simp only [dist_eq_norm]
  rw [show z - lineMap x y t = z - x - t • (y - x) by
        simp [lineMap_apply]; abel, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht, show z - y = z - x - (y - x) by abel]
  rw [norm_sub_sq_real (x := z - x)]
  ring

theorem min_flip (x y z : E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, dist x z ≤ dist (lineMap x y t) z)
    {t : ℝ} (ht : 0 ≤ t) : dist x y ≤ dist (lineMap x z t) y := by
  have he : dist x y ^ 2 ≤ dist y z ^ 2 - dist x z ^ 2 := by
    have ha : Continuous (fun t : ℝ => (1-t) * dist x y ^ 2) := by fun_prop
    simpa using le_of_tendsto (ha.continuousWithinAt (x := 0) (s := Ioi 0)) (b := dist y z ^ 2 - dist x z ^ 2) (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      apply le_of_mul_le_mul_left _ hs.1
      have := pow_le_pow_left₀ dist_nonneg (h s ⟨hs.1.le, hs.2⟩) 2
      rw [dist_move _ _ _ hs.1.le] at this
      linarith only [this])
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_move _ _ _ ht, dist_comm z y]
  linarith only [mul_le_mul_of_nonneg_left he ht, mul_nonneg (sq_nonneg t) (sq_nonneg (dist x z))]

section Insert

def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)

variable {C} {i : A → I} {d : Distance I} {p : I → E}

theorem feasible.compact [FiniteDimensional ℝ E] (z : E) (R : ℝ) :
    IsCompact {P : E × Distance (Option I) | dist P.1 z ≤ R ∧ feasible C i d p P.1 P.2} := by
  let b : Distance (Option I)
    | none, none => 0
    | some a, none => R + dist z (p a)
    | none, some a => R + dist z (p a)
    | some a, some b => d a b
  let := FiniteDimensional.proper_real E
  apply ((isCompact_closedBall z R).prod
    (isCompact_Icc (a := 0) (b := b))).of_isClosed_subset
  · refine (isClosed_le (by fun_prop) continuous_const).and
      (((C.closed _).preimage continuous_snd).and
      ((isClosed_eq ((Distance.continuous_pull _).comp continuous_snd) continuous_const).and
        ?_))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨x, e⟩ ⟨hx, he, hed, hr⟩
    change dist x z ≤ R at hx
    have hl : WireLaws e := F.laws (C.good he)
    refine ⟨hx, hl.nonneg, ?_⟩
    change e ≤ b
    have hub (a : I) : e none (some a) ≤ R + dist z (p a) :=
      (hr a).trans ((dist_triangle _ z _).trans (by gcongr))
    rintro (_|a) (_|c)
    · exact (hl.self _).le
    · exact hub _
    · rw [hl.comm]
      exact hub _
    · exact (Distance.of_pull_eq hed _ _).le

theorem feasible.move (hd : ∀ a b, d a b ≤ dist (p a) (p b))
    {x : E} {e : Distance (Option I)} (h : feasible C i d p x e)
    {a : I} (ha : e none (some a) = dist x (p a))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ e', feasible C i d p (lineMap x (p a) t) e' := by
  obtain ⟨e', he', he, hb⟩ := C.insert h.1 none (some a) _ ht
  let g : Option I → Option (Option I) := Option.map some
  refine ⟨e'.pull g, C.pull _ _ he', ?_, ?_⟩
  · change (e'.pull some).pull some = d
    rw [he, h.2.1]
  · intro b
    have hc := F.cat (C.good he') ht hb (some (some b))
    simp only [Distance.of_pull_eq he] at hc
    rw [ha] at hc
    apply le_of_sq_le_sq (hc.trans _) dist_nonneg
    rw [dist_move _ _ _ ht.1]
    have hpos := (F.laws (C.good h.1)).nonneg
    have ht' := sub_nonneg.mpr ht.2
    have ht0 := ht.1
    gcongr
    · exact hpos _ _
    · exact h.2.2 b
    · exact hpos _ _
    · rw [Distance.of_pull_eq h.2.1]
      exact hd _ _

theorem insert [FiniteDimensional ℝ E] (hc : C.holds i d)
    (hd : ∀ a b, d a b ≤ dist (p a) (p b)) (z : E) :
    ∃ e, feasible C i d p z e := by
  let a₀ : I := Classical.ofNonempty
  let g : Option I → I := (·.getD a₀)
  have hf : feasible C i d p (p a₀) (d.pull g) := ⟨C.pull _ _ hc, rfl, hd _⟩
  obtain ⟨⟨x,e⟩, ⟨hx, h⟩, hmin⟩ := (feasible.compact z (dist (p a₀) z)).exists_isMinOn
    ⟨(p a₀, _), le_rfl, hf⟩ (continuous_fst.dist (continuous_const (y := z))).continuousOn
  change feasible C i d p x e at h
  have hm {y e'} (hy : feasible C i d p y e') : dist x z ≤ dist y z := by
    rcases le_total (dist y z) (dist (p a₀) z) with hy' | hy'
    · exact @hmin (y,e') ⟨hy',hy⟩
    · exact hx.trans hy'
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a, e none (some a) ≤ dist (lineMap x z t) (p a) := by
    rw [eventually_all]
    intro a
    rcases (h.2.2 a).lt_or_eq with ha | ha
    · have ct : Continuous (fun t : ℝ => dist (lineMap x z t) (p a)) := by fun_prop
      exact ct.continuousWithinAt.eventually (le_mem_nhds (by simpa))
    · rw [ha]
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply min_flip x _ _ _ (le_of_lt ht)
      intro s hs
      obtain ⟨_, hf'⟩ := h.move hd ha hs
      exact hm hf'
  obtain ⟨t, hr, ht⟩ := (hr.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  have hle := hm ⟨h.1, h.2.1, hr⟩
  rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hle
  have he : x = z := by
    by_contra hne
    linarith only [hle, mul_pos ht.1 (dist_pos.mpr hne)]
  rw [← he]
  exact ⟨_, h⟩

end Insert

variable [FiniteDimensional ℝ E]
open Function

theorem extend (p : J → E) {I : Type} [Fintype I] [Nonempty I]
    {i : A → I} {d : Distance I} (hc : C.holds i d)
    (f : I → J) (hf : Injective f)
    (hd : ∀ a b, d a b ≤ dist (p (f a)) (p (f b))) :
    ∃ e : Distance J, C.holds (f ∘ i) e ∧ e.pull f = d ∧
      ∀ a b, e a b ≤ dist (p a) (p b) := by
  by_cases hs : Surjective f
  · obtain ⟨g, hg⟩ := hs.hasRightInverse
    have hl := hg.leftInverse_of_injective hf
    refine ⟨d.pull g, C.pull _ _ ?_, ?_, ?_⟩
    · simpa only [← comp_assoc, hl.id, id_comp]
    · funext a b; simp [Distance.pull, hl a, hl b]
    · intro a b; simpa only [Distance.pull, hg a, hg b] using hd (g a) (g b)
  simp only [Surjective, not_forall, not_exists] at hs
  obtain ⟨y, hy⟩ := hs
  let g : Option I → J := Option.elim' y f
  have hg : Injective g := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (hy _ h.symm).elim
    · exact (hy _ h).elim
    · exact congrArg some (hf h)
  obtain ⟨e, he, heq, hr⟩ := insert hc (p := p ∘ f) hd (p y)
  have hl := F.laws (C.good he)
  have hd' : ∀ a b, e a b ≤ dist (p (g a)) (p (g b)) := by
    rintro (_|a) (_|b)
    · rw [hl.self]; exact dist_nonneg
    · exact hr _
    · rw [hl.comm, dist_comm]; exact hr _
    · rw [Distance.of_pull_eq heq]; exact hd _ _
  obtain ⟨e', he', he'e, hr'⟩ := extend p he g hg hd'
  refine ⟨e', he', ?_, hr'⟩
  change (e'.pull g).pull some = _
  rw [he'e, heq]
termination_by Fintype.card J - Fintype.card I
decreasing_by
  have := Fintype.card_le_of_injective _ hg
  rw [Fintype.card_option] at this ⊢
  omega

theorem MetricResults.assemblyStep : MetricResults where
  plane := by intro F _ _ _ _ hd hnt _ _ _ p; exact F.plane hd hnt p
  extend := by
    intro F A C I J _ _ _ _ d i h f hf p s hs hd
    simpa only [dist_smul₀, Real.norm_of_nonneg hs] using
      WireGeometry.extend C (fun j => s • p j) h f hf (fun a b => by
        simpa only [dist_smul₀, Real.norm_of_nonneg hs] using hd a b)

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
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

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IRes
section
section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.BlockRestrictions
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

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

structure View (S X : Type) where

  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View

variable {S S' X Y : Type} {A : Type*}

theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl

def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}

theorem finite_supp (V : View S X) : V.supp.Finite := V.fin

theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩


theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x


theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h

theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k

def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y

def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y

instance : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩

theorem le_def {V W : View S X} :
    V ≤ W ↔ ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y := Iff.rfl

instance : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial

@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial

instance : Inhabited (View S X) := ⟨⊥⟩

instance : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩

@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)

@[simp]
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl

def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl

def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl

def atom (s : S) (X : Type) : View S X := copy s id

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

def center [Zero S] (V : View S X) : View S X := V ⊔ atom 0 X

@[simp]
theorem rel_center [Zero S] (V : View S X) (s : S) (x y : X) :
    V.center.rel s x y ↔ V.rel s x y ∧ (s = 0 → x = y) := Iff.rfl

def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)

@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl

def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)

@[simp]
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl

def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd

@[simp]
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl

def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) :
    View S (∀ i, B i) :=
  join fun i => (V i).comap (· i)

@[simp]
theorem rel_pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i, View S (B i)) (s : S)
    (x y : ∀ i, B i) :
    (pi V).rel s x y ↔ ∀ i, (V i).rel s (x i) (y i) := Iff.rfl

def pow (V : View S X) (n : ℕ) : View S (Fin n → X) :=
  pi fun _ => V

@[simp]
theorem rel_pow (V : View S X) (n : ℕ) (s : S) (x y : Fin n → X) :
    (V.pow n).rel s x y ↔ ∀ i, V.rel s (x i) (y i) := Iff.rfl

def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X : Type}

def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp

@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]

@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩

theorem le_join [Finite I] (V : I → View S X) (i : I) : V i ≤ join V :=
  fun _ _ _ h => h i

theorem join_le [Finite I] {V : I → View S X} {W : View S X}
    (h : ∀ i, V i ≤ W) : join V ≤ W :=
  join_le_iff.mpr h


theorem join_mono [Finite I] {V W : I → View S X} (h : ∀ i, V i ≤ W i) :
    join V ≤ join W :=
  join_le fun i => (h i).trans (le_join _ i)

theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    join V = Finset.univ.sup V := by
  apply View.ext; intro _ _ _; simp

@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  apply View.ext; intro _ _ _; simp

theorem join_surjective {J : Sort*} [Finite I] [Finite J] (V : I → View S X)
    (r : J → I) (hr : Function.Surjective r) :
    join (fun j => V (r j)) = join V := by
  apply View.ext; intro _ _ _
  simp only [rel_join, hr.forall]

theorem join_join_comm {J : Sort*} [Finite I] [Finite J] (V : I → J → View S X) :
    (join fun i => join (V i)) = join fun j => join fun i => V i j :=
  ext fun _ _ _ => forall_comm

theorem join_sup [Finite I] (V W : I → View S X) :
    (join fun i => V i ⊔ W i) = join V ⊔ join W :=
  ext fun _ _ _ => forall_and

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩

@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩

@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl

theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs

@[simp]
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)

@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl

theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h

theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)

theorem Has.sup_left (h : V.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_left

theorem Has.sup_right (h : W.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_right

theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)

theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)

theorem has_pi {I : Type*} {D : I → Type*} {f : X → ∀ i, D i}
    (h : ∀ i, V.Has s (fun x => f x i)) : V.Has s f :=
  fun _ _ k => funext fun i => h i k

theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k

theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)


theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)

theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  apply View.ext; intro s _ _
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩

@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  apply View.ext; intro _ _ _; simp

@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  apply View.ext; intro _ _ _; simp

theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by
  simp [copies_eq_sup, Finset.sup_union]

theorem copy_injective (s : S) (f : X → A) (hf : Function.Injective f) :
    copy s f = atom s X := by
  apply View.ext; intro _ _ _; simp [hf.eq_iff]

@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  apply View.ext; intro _ _ _; simp


theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k

@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl

theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl

@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl

theorem comap_sup (V W : View S X) (r : Y → X) :
    (V ⊔ W).comap r = V.comap r ⊔ W.comap r := rfl

theorem comap_join [Finite I] (V : I → View S X) (r : Y → X) :
    (join V).comap r = join fun i => (V i).comap r := rfl

theorem comap_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (r : Y → X) :
    (t.sup V).comap r = t.sup fun j => (V j).comap r := by
  apply View.ext; intro _ _ _; simp

theorem comap_copy (s : S) (f : X → A) (r : Y → X) :
    (copy s f).comap r = copy s (f ∘ r) := rfl

theorem comap_copies (t : Finset S) (f : X → A) (r : Y → X) :
    (copies t f).comap r = copies t (f ∘ r) := rfl

theorem comap_atom (s : S) (r : Y → X) : (atom s X).comap r = copy s r := rfl

theorem comap_map (V : View S X) (p : S → S') (r : Y → X) :
    (V.map p).comap r = (V.comap r).map p := rfl


theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)

@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  apply View.ext; intro _ _ _; simp

theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  apply View.ext; intro t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩

@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  apply View.ext; intro _ _ _; simp

theorem map_sup (V W : View S X) (p : S → S') :
    (V ⊔ W).map p = V.map p ⊔ W.map p := by
  apply View.ext; intro _ _ _; simp [forall_and]

theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩

theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  apply View.ext; intro _ _ _
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩

theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩

theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]

theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p


theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)

theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _

theorem comap_prod (V : View S X) (W : View S Y) (r : Z → X × Y) :
    (V.prod W).comap r = V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r) := rfl

section
variable {J : Type} [Finite J] {D : J → Type}


theorem pi_mono {V W : ∀ j, View S (D j)} (h : ∀ j, V j ≤ W j) :
    pi V ≤ pi W :=
  join_mono fun j => comap_mono (h j) _

theorem map_pi (V : ∀ j, View S (D j)) (p : S → S') :
    (pi V).map p = pi fun j => (V j).map p :=
  map_join _ _

theorem comap_pi (V : ∀ j, View S (D j)) (r : X → ∀ j, D j) :
    (pi V).comap r = join fun j => (V j).comap (fun x => r x j) := rfl

end


theorem pow_mono (h : V ≤ W) (n : ℕ) : V.pow n ≤ W.pow n :=
  pi_mono fun _ => h

theorem map_pow (V : View S X) (n : ℕ) (p : S → S') :
    (V.pow n).map p = (V.map p).pow n :=
  map_pi _ _

theorem comap_pow (V : View S X) (n : ℕ) (r : Y → Fin n → X) :
    (V.pow n).comap r = join fun i => V.comap (fun y => r y i) := rfl

section
variable [Zero S]

theorem le_center (V : View S X) : V ≤ V.center := le_sup_left

theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right

@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center

theorem Has.center (h : V.Has s f) : V.center.Has s f :=
  h.mono V.le_center


theorem center_mono (h : V ≤ W) : V.center ≤ W.center :=
  sup_le_sup_right h _

@[simp]
theorem center_bot : (⊥ : View S X).center = atom 0 X :=
  bot_sup_eq _

@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center

theorem center_sup (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W.center := by
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W, sup_idem]

theorem center_sup_left (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W :=
  sup_right_comm ..

theorem center_sup_right (V W : View S X) :
    (V ⊔ W).center = V ⊔ W.center :=
  sup_assoc ..

theorem comap_center_le (V : View S X) (r : Y → X) :
    V.center.comap r ≤ (V.comap r).center :=
  sup_le_sup le_rfl (has_atom 0 r).copy_le

theorem comap_center (V : View S X) (r : Y → X) (hr : Function.Injective r) :
    V.center.comap r = (V.comap r).center := by
  rw [center, comap_sup, comap_atom, copy_injective _ _ hr]; rfl

@[simp]
theorem center_comap_center (V : View S X) (r : Y → X) :
    (V.center.comap r).center = (V.comap r).center :=
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))

theorem map_center [Zero S'] (V : View S X) (p : S → S') (hp : p 0 = 0) :
    V.center.map p = (V.map p).center := by
  simp [center, map_sup, map_atom, hp]

theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩

theorem center_pi {J : Type} [Finite J] {D : J → Type}
    (V : ∀ j, View S (D j)) :
    (pi V).center = pi fun j => (V j).center :=
  ext fun _ _ _ =>
    ⟨fun h j => ⟨h.1 j, fun e => congrFun (h.2 e) j⟩,
     fun h => ⟨fun j => (h j).1, fun e => funext fun j => (h j).2 e⟩⟩

theorem center_pow (V : View S X) (n : ℕ) :
    (V.pow n).center = V.center.pow n :=
  center_pi _

end

theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)

@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl

@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center

@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩

theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h

theorem Separates.comap (h : V.Separates) (r : Y → X) (hr : Function.Injective r) :
    (V.comap r).Separates :=
  fun _ _ k => hr (h k)

theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)

theorem separates_pi {J : Type} [Finite J] {D : J → Type}
    {V : ∀ j, View S (D j)} (h : ∀ j, (V j).Separates) :
    (pi V).Separates :=
  fun _ _ k => funext fun j => h j fun s => k s j

theorem Separates.pow (h : V.Separates) (n : ℕ) : (V.pow n).Separates :=
  separates_pi fun _ => h

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y : Type} {A : Type*}

@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]


theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩

theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _

@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩

@[simp]
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩

theorem supp_center [Zero S] (V : View S X) :
    V.center.supp ⊆ V.supp ∪ {0} := by
  rw [center, supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)

theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩

@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩

theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)

theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..

theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)

theorem map_congr (V : View S X) {p q : S → S'} (h : Set.EqOn p q V.supp) :
    V.map p = V.map q := by
  apply View.ext; intro t x y
  constructor <;> intro k s e
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate

@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl

theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl

theorem view_subsingle (S X : Type) [Subsingleton X] :
    (subsingle S X).view = ⊥ := rfl

theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl

theorem view_pi {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) :
    (pi L).view = View.pi (fun i => (L i).view) := rfl

theorem view_pow (L : Layout S X) (n : ℕ) :
    (L.pow n).view = L.view.pow n := rfl

theorem view_comap (L : Layout S X) (e : Y ≃ X) :
    (L.comap e).view = L.view.comap e := rfl

theorem view_map (L : Layout S X) (p : S → S') :
    (L.map p).view = L.view.map p := rfl

theorem has_view_iff (L : Layout S X) (s : S) {A : Type} (f : X → A) :
    L.view.Has s f ↔ L.At s f := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion
section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X Y K : Type}

def push [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x

variable (V : View S X)

def setoid (s : S) : Setoid X := ⟨V.rel s, V.equivalence s⟩

def Space : Type := ∀ s, Quotient (V.setoid s)

instance [Finite X] : Finite V.Space := by
  let g : V.Space → (∀ s : V.supp, Quotient (V.setoid s)) :=
    fun x s => x s
  have := V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  · exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (V.rel_of_notMem hs _ _)

def encode (x : X) : V.Space := fun s => Quotient.mk (V.setoid s) x

def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩

@[simp]
theorem rel_layout_encode (s : S) (x y : X) :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩

def expand [AddCommMonoid K] (T : X → K) : V.Space → K :=
  push V.encode T

variable {V}

def IRes [CommRing K] (R : Subring K) (V : View S X) (T : X → K)
    (W : View S Y) (U : Y → K) : Prop :=
  V.layout.IRes R (V.expand T) W.layout (W.expand U)

abbrev Res [CommRing K] (V : View S X) (T : X → K) (W : View S Y) (U : Y → K) : Prop :=
  V.IRes ⊤ T W U

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
section
section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]

theorem push_add [Finite X] (f : X → Y) (T U : X → K) :
    push f (T + U) = push f T + push f U := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [Pi.add_apply, push_apply_filter, Finset.sum_add_distrib]

theorem push_sum {I : Type*} [Finite X] (f : X → Y) (s : Finset I) (T : I → X → K) :
    push f (∑ i ∈ s, T i) = ∑ i ∈ s, push f (T i) :=
  map_sum (⟨⟨_, push_zero f⟩, push_add f⟩ : _ →+ _) T s

theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]

theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem push_snd [Fintype X] [Finite Y] (T : X × Y → K) (y : Y) :
    push Prod.snd T y = ∑ x, T (x, y) := by
  classical
  let := Fintype.ofFinite Y
  rw [push_apply, Fintype.sum_prod_type]
  simp

theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]

end

section
variable [CommSemiring K]

theorem push_smul [Finite X] (f : X → Y) (c : K) (T : X → K) :
    push f (c • T) = c • push f T :=
  push_hom (AddMonoidHom.mulLeft c) f T

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]

theorem push_tpi {I : Type} [Fintype I] {A B : I → Type} [∀ i, Finite (A i)]
    (f : ∀ i, A i → B i) (T : ∀ i, A i → K) :
    push (fun x i => f i (x i)) (tpi T) = tpi (fun i => push (f i) (T i)) := by
  classical
  let (i : I) := Fintype.ofFinite (A i)
  funext y
  simp only [push_apply, tpi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, f i (x i) = y i
  · simp [h]
  · rw [ite_eq_right (fun e => h (congrFun e))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end

variable {S : Type}

theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)

@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  apply View.ext; intro _ _ _; simp

@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩

section
variable [AddCommMonoid K]

@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _

theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x

theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero

theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h

theorem expand_apply_ne_zero (V : View S X) {T : X → K} {y : V.Space}
    (h : V.expand T y ≠ 0) : ∃ x, V.encode x = y ∧ T x ≠ 0 :=
  push_apply_ne_zero h

variable [Finite X]

theorem expand_add (V : View S X) (T U : X → K) :
    V.expand (T + U) = V.expand T + V.expand U :=
  push_add ..

theorem expand_sum (V : View S X) {I : Type*} (s : Finset I) (T : I → X → K) :
    V.expand (∑ i ∈ s, T i) = ∑ i ∈ s, V.expand (T i) :=
  push_sum ..

theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..

end

theorem expand_smul [CommSemiring K] [Finite X] (V : View S X) (c : K) (T : X → K) :
    V.expand (c • T) = c • V.expand T :=
  push_smul ..

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
section
section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem Pure.congr (h : V.Pure T) (e : ∀ x, T x = U x) : V.Pure U :=
  funext e ▸ h

theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩

theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl

theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {I : Type*} {s : Finset I} {T : I → X → K}
    (h : ∀ i ∈ s, V.Pure (T i)) : V.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pow (h : V.Pure T) (n : ℕ) : V.Pure (fun x => T x ^ n) := by
  induction n with
  | zero => simpa using V.pure_const (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Pure.mono (h : V.Pure T) {V' : View S X} (he : V ≤ V') : V'.Pure T := by
  obtain ⟨s, c, f, hf, e⟩ := h
  exact ⟨s, c, f, fun i => (hf i).mono he, e⟩

theorem Pure.comap (h : V.Pure T) (f : Y → X) :
    (V.comap f).Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).comap f, fun y => e (f y)⟩

theorem Pure.pull (h : V.Pure T) {f : Y → X} (hf : V.comap f ≤ W) :
    W.Pure (fun y => T (f y)) :=
  (h.comap f).mono hf

theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]

theorem Pure.map (h : V.Pure T) (p : S → S') : (V.map p).Pure T := by
  obtain ⟨s, c, g, hg, e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map p).pure)

theorem Pure.tmul (h : V.Pure T) {U : Y → K} (k : W.Pure U) :
    (V.prod W).Pure (tmul T U) :=
  ((h.comap Prod.fst).mono le_sup_left).mul ((k.comap Prod.snd).mono le_sup_right)

theorem pure_tpi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (V i).Pure (T i)) : (pi V).Pure (tpi T) :=
  pure_prod (fun i _ => ((h i).comap (fun x : ∀ i, A i => x i)).mono (le_join _ i))

theorem Pure.hom {K' : Type} [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : V.Pure T) (f : F) : V.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).comp f,
    fun x => by simp only [e, map_mul, product_image_441]⟩

end Monoid

theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        rw [h]; exact fun i _ => W.refl _ _
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

theorem pure_view_iff {S X K : Type} [CommMonoid K] [Finite X] (L : Layout S X) (T : X → K) :
    L.view.Pure T ↔ L.Pure T := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IResAPI
section
section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}

theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]

theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem IRes.res (h : L.IRes R T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.hom R.subtype, e⟩

theorem ires_top : L.IRes ⊤ T M U ↔ L.Res T M U := by
  refine ⟨IRes.res, ?_⟩
  rintro ⟨_, hf, e⟩
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ⟨_, hf.hom i, e⟩

theorem IRes.map {S' : Type} (h : L.IRes R T M U) (p : S → S') :
    (L.map p).IRes R T (M.map p) U := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by rw [← map_prod]; exact hf.map p, e⟩

theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
