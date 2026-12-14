import Conjectures.Erdos.Ms19VojtaProductCount.ScaledValuations
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_AdelicMetric

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Loeb Measure

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

namespace Density

open Set MeasureTheory
open scoped ENNReal Classical

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable {L : Costs R A P} (D : Density L) {x y : A}

structure Spot where
  place : P
  pos : 0 < L.eval place D.d

lemma ctrl : Controlled D.d D.d := .self D.nonneg

lemma limited (hx : Controlled D.d x) : Limited (L.mean x) :=
  modest_one_iff.mp ((hx.modest _ L.mean_mono).trans D.finite.modest_one)

lemma eq_zero (hx : Controlled D.d x) {v : P} (hv : L.eval v D.d ≤ 0) : L.eval v x = 0 := by
  obtain ⟨n, hn⟩ := hx.modest _ (L.eval_mono v)
  rw [le_antisymm hv (L.eval_nonneg D.nonneg v), mul_zero, abs_nonpos_iff] at hn
  exact hn

lemma le (hx : Controlled D.d x) (hy : Controlled D.d y)
    (h : ∀ v : D.Spot, L.eval v.place x ≤ L.eval v.place y) : x ≤ y := by
  refine L.le.mpr fun v => ?_
  rcases lt_or_ge 0 (L.eval v D.d) with hv | hv
  · exact h ⟨v, hv⟩
  · rw [D.eq_zero hx hv, D.eq_zero hy hv]

structure Indicator (s : Set D.Spot) (x : A) : Prop where
  ctrl : Controlled D.d x
  eval : ∀ v : D.Spot, L.eval v.place x = if v ∈ s then L.eval v.place D.d else 0

lemma zero : D.Indicator ∅ 0 := ⟨.zero, by simp⟩

lemma one : D.Indicator univ D.d := ⟨D.ctrl, by simp⟩

def events : Set (Set D.Spot) := {s | ∃ x, D.Indicator s x}

variable {D} {s t : Set D.Spot}

lemma Indicator.mem (hx : D.Indicator s x) : s ∈ D.events := ⟨x, hx⟩

lemma Indicator.unique (hx : D.Indicator s x) (hy : D.Indicator s y) : x = y :=
  le_antisymm (D.le hx.ctrl hy.ctrl fun v => by rw [hx.eval, hy.eval])
    (D.le hy.ctrl hx.ctrl fun v => by rw [hx.eval, hy.eval])

lemma Indicator.nonneg (hx : D.Indicator s x) : 0 ≤ x := by
  refine D.le .zero hx.ctrl fun v => ?_
  rw [map_zero, hx.eval]
  split
  · exact v.pos.le
  · exact le_rfl

lemma Indicator.mem_iff (hx : D.Indicator s x) (v : D.Spot) :
    v ∈ s ↔ 0 < L.eval v.place x := by
  by_cases h : v ∈ s <;> simp [hx.eval v, h, v.pos]

lemma Indicator.add (hx : D.Indicator s x) (hy : D.Indicator t y) (h : Disjoint s t) :
    D.Indicator (s ∪ t) (x + y) := by
  refine ⟨hx.ctrl.add hy.ctrl, fun v => ?_⟩
  by_cases hs : v ∈ s
  · have ht : v ∉ t := disjoint_left.mp h hs
    simp [hx.eval, hy.eval, hs, ht]
  · simp [hx.eval, hy.eval, hs]

variable (D)

lemma pos_event (b : A) : {v : D.Spot | 0 < L.eval v.place b} ∈ D.events := by
  obtain ⟨x, hx⟩ := L.clip D.d b
  refine ⟨x, ?_, fun v => by simp [hx]⟩
  refine ⟨1, ?_⟩
  rw [one_smul, L.abs_le_iff]
  intro v
  have hd := L.eval_nonneg D.nonneg v
  rw [hx]
  split
  · exact (abs_of_nonneg hd).le
  · rwa [abs_zero]

lemma isSetRing : IsSetRing D.events where
  empty_mem := D.zero.mem
  union_mem := by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩
    have e : s ∪ t = {v : D.Spot | 0 < L.eval v.place (x + y)} := by
      ext v
      change v ∈ s ∪ t ↔ 0 < L.eval v.place (x + y)
      rw [mem_union, map_add, hx.eval, hy.eval]
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs, ht, v.pos]
    rw [e]
    exact D.pos_event _
  sdiff_mem := by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩
    have e : s \ t = {v : D.Spot | 0 < L.eval v.place (x - y)} := by
      ext v
      change v ∈ s \ t ↔ 0 < L.eval v.place (x - y)
      rw [mem_sdiff, map_sub, hx.eval, hy.eval, sub_pos]
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs, ht, v.pos, v.pos.le]
    rw [e]
    exact D.pos_event _

lemma compact {s : ℕ → Set D.Spot} (hs : ∀ n, s n ∈ D.events) (h : Antitone s)
    (hn : ∀ n, (s n).Nonempty) : (⋂ n, s n).Nonempty := by
  choose b hb using hs
  obtain ⟨v, hv⟩ := L.satPlace b fun n => by
    obtain ⟨w, hw⟩ := hn n
    exact ⟨w.place, fun i hi => ((hb i).mem_iff w).mp (h hi.le hw)⟩
  have hd : 0 < L.eval v D.d := lt_of_not_ge fun he => (hv 0).ne' (D.eq_zero (hb 0).ctrl he)
  exact ⟨⟨v, hd⟩, mem_iInter.mpr fun i => ((hb i).mem_iff _).mpr (hv i)⟩

def mass (s : Set D.Spot) : ℝ≥0∞ :=
  if h : ∃ x, D.Indicator s x then ENNReal.ofReal (st (L.mean h.choose)) else 0

lemma mass_eq (hx : D.Indicator s x) : D.mass s = ENNReal.ofReal (st (L.mean x)) := by
  have h : ∃ y, D.Indicator s y := ⟨x, hx⟩
  rw [mass, dite_eq_left h, h.choose_spec.unique hx]

def content : AddContent ℝ≥0∞ D.events :=
  D.isSetRing.addContent_of_union D.mass (by simp [D.mass_eq D.zero]) (by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩ h
    rw [D.mass_eq (hx.add hy h), D.mass_eq hx, D.mass_eq hy, map_add,
      (D.limited hx.ctrl).st_add (D.limited hy.ctrl),
      ENNReal.ofReal_add (st_nonneg (L.mean_nonneg hx.nonneg)) (st_nonneg (L.mean_nonneg hy.nonneg))])

open Filter in
lemma sigma : D.content.IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum D.isSetRing fun _ hf =>
    addContent_iUnion_eq_sum_of_tendsto_zero D.isSetRing D.content ?_ ?_ hf
  · rintro s ⟨x, hx⟩
    change D.mass s ≠ ∞
    rw [D.mass_eq hx]
    exact ENNReal.ofReal_ne_top
  · intro s hs h he
    obtain ⟨n, hn⟩ : ∃ n, s n = ∅ := by
      by_contra! hn
      exact (D.compact hs h hn).ne_empty he
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun i hi => ?_)
    have hi' : s i = ∅ := subset_empty_iff.mp (hn ▸ h hi)
    simp [hi']

instance : MeasurableSpace D.Spot := MeasurableSpace.generateFrom D.events

lemma measurableSet (hs : s ∈ D.events) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

def μ : Measure D.Spot :=
  D.content.measure D.isSetRing.isSetSemiring le_rfl D.sigma

lemma measure_eq (hx : D.Indicator s x) : D.μ s = ENNReal.ofReal (st (L.mean x)) :=
  (D.content.measure_eq D.isSetRing.isSetSemiring rfl D.sigma hx.mem).trans (D.mass_eq hx)

lemma real_eq (hx : D.Indicator s x) : D.μ.real s = st (L.mean x) := by
  rw [Measure.real, D.measure_eq hx, ENNReal.toReal_ofReal (st_nonneg (L.mean_nonneg hx.nonneg))]

instance : IsFiniteMeasure D.μ where
  measure_univ_lt_top := by rw [D.measure_eq D.one]; exact ENNReal.ofReal_lt_top

end Density

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

end
end
end

-- Loeb Integral

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

namespace Density

open Set MeasureTheory
open scoped ENNReal Classical

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable {L : Costs R A P} (D : Density L) {x y : A}

def ratio (x : A) (v : D.Spot) : R := L.eval v.place x / L.eval v.place D.d

def read (x : A) (v : D.Spot) : ℝ := st (D.ratio x v)

lemma limited_ratio (hx : Controlled D.d x) (v : D.Spot) : Limited (D.ratio x v) :=
  (hx.modest _ (L.eval_mono v.place)).limited_div

private lemma level (x : A) (t : R) : MeasurableSet {v : D.Spot | D.ratio x v < t} := by
  have e : {v : D.Spot | D.ratio x v < t} = {v | 0 < L.eval v.place (t • D.d - x)} := by
    ext v
    simp only [mem_ofPred_eq, ratio, div_lt_iff₀ v.pos, map_sub, map_smul, smul_eq_mul, sub_pos]
  rw [e]
  exact D.measurableSet (D.pos_event _)

lemma measurable (x : A) : Measurable (D.read x) := by
  have ge (y : A) (t : R) : Measurable fun v => t ≤ D.ratio y v := by
    simpa only [not_lt] using (measurableSet_setOfPred.mp (D.level y t)).not
  have lm : Measurable fun v => Limited (D.ratio x v) := by
    simp only [Limited, abs_le]
    refine Measurable.exists fun n => (ge x _).and ?_
    simpa only [ratio, map_neg, neg_div, neg_le_neg_iff] using ge (-x) (-(n : R))
  change @Measurable _ _ _ (borel ℝ) _
  rw [Real.borel_eq_generateFrom_Iio_rat, iUnion_singleton_eq_range]
  apply measurable_generateFrom
  rintro _ ⟨q, rfl⟩
  have key (a : R) : st a < q ↔
      (Limited a ∧ ∃ r : ℚ, r < q ∧ a < r) ∨ (¬ Limited a ∧ 0 < (q : ℝ)) := by
    by_cases ha : Limited a
    · simp only [ha.st_lt_rat_iff, ha, true_and, not_true_eq_false, false_and, or_false]
    · have hz : st a = 0 := by_contra fun hn => ha (limited_of_st_ne hn)
      simp [hz, ha]
  change MeasurableSet {v | st (D.ratio x v) < q}
  simp only [key, measurableSet_setOfPred]
  refine (lm.and ?_).or (lm.not.and measurable_const)
  exact Measurable.exists fun r => measurable_const.and (measurableSet_setOfPred.mp (D.level x r))

lemma integrable (hx : Controlled D.d x) : Integrable (D.read x) D.μ := by
  obtain ⟨n, hn⟩ := id hx
  refine Integrable.of_bound (D.measurable x).aestronglyMeasurable n
    (.of_forall fun v => ?_)
  have hr : |D.ratio x v| ≤ (n : R) := by
    rw [ratio, abs_div, abs_of_pos v.pos, div_le_iff₀ v.pos]
    simpa only [map_nsmul, nsmul_eq_mul] using L.abs_le_iff.mp hn v.place
  simpa only [Real.norm_eq_abs, read, st_abs, st_natCast] using
    ((D.limited_ratio hx v).abs.st_le (Limited.natCast n) hr)

private def err (x : A) : ℝ := (∫ v, D.read x v ∂D.μ) - st (L.mean x)

private lemma add (hx : Controlled D.d x) (hy : Controlled D.d y) :
    D.err (x + y) = D.err x + D.err y := by
  have e : D.read (x + y) = fun v => D.read x v + D.read y v := by
    ext v
    rw [read, read, read, ← (D.limited_ratio hx v).st_add (D.limited_ratio hy v)]
    simp [ratio, add_div]
  simp only [err, e, integral_add (D.integrable hx) (D.integrable hy), map_add,
    (D.limited hx).st_add (D.limited hy)]
  exact add_sub_add_comm _ _ _ _

private lemma indicator {s : Set D.Spot} (hx : D.Indicator s x) : D.err x = 0 := by
  have e : D.read x = s.indicator (fun _ => 1) := by
    ext v
    by_cases h : v ∈ s <;> simp [read, ratio, hx.eval, h, v.pos.ne']
  rw [err, e, integral_indicator (D.measurableSet hx.mem), setIntegral_const, D.real_eq hx,
    smul_eq_mul, mul_one, sub_self]

private lemma nsmul (hx : Controlled D.d x) (n : ℕ) : D.err (n • x) = n * D.err x := by
  induction n with
  | zero => simp [D.indicator D.zero]
  | succ n ih =>
    rw [succ_nsmul, D.add (hx.nsmul n) hx, ih, Nat.cast_succ, add_mul, one_mul]

private lemma bound_aux (n : ℕ) (hx : Controlled D.d x)
    (hl : -D.d ≤ x) (hu : x ≤ n • D.d) : D.err x ≤ st (L.mean D.d) := by
  induction n generalizing x with
  | zero =>
    rw [zero_smul] at hu
    have hint : (∫ v, D.read x v ∂D.μ) ≤ 0 := by
      apply integral_nonpos
      intro v
      have he := L.eval_mono v.place hu
      rw [map_zero] at he
      exact st_nonpos (div_nonpos_of_nonpos_of_nonneg he v.pos.le)
    have he := (D.limited D.ctrl.neg).st_le (D.limited hx) (L.mean_mono hl)
    rw [map_neg, st_neg] at he
    rw [err]
    linarith only [he, hint]
  | succ n ih =>
    obtain ⟨y, hy⟩ := D.pos_event x
    have hc := hx.sub hy.ctrl
    have e := D.add hc hy.ctrl
    rw [sub_add_cancel, D.indicator hy, add_zero] at e
    rw [e]
    apply ih hc
    · refine D.le D.ctrl.neg hc fun v => ?_
      rw [map_sub, hy.eval]
      split
      · rename_i h
        rw [mem_ofPred_eq] at h
        rw [map_neg, le_sub_iff_add_le, neg_add_cancel]
        exact h.le
      · rw [sub_zero]
        exact L.eval_mono _ hl
    · refine D.le hc (D.ctrl.nsmul n) fun v => ?_
      rw [map_sub, hy.eval]
      split
      · rw [sub_le_iff_le_add, ← map_add, ← succ_nsmul]
        exact L.eval_mono _ hu
      · rename_i h
        rw [mem_ofPred_eq, not_lt] at h
        rw [sub_zero]
        exact h.trans (L.eval_nonneg (nsmul_nonneg D.nonneg _) _)

private lemma bound (hx : Controlled D.d x) : D.err x ≤ st (L.mean D.d) := by
  obtain ⟨n, hn⟩ := id hx
  rw [abs_le'] at hn
  have e := D.add hx (D.ctrl.nsmul n)
  rw [D.nsmul D.ctrl, D.indicator D.one, mul_zero, add_zero] at e
  rw [← e]
  refine D.bound_aux (n + n) (hx.add (D.ctrl.nsmul _)) ?_ ?_
  · exact (neg_nonpos.mpr D.nonneg).trans (neg_le_iff_add_nonneg'.mp hn.2)
  · rw [add_nsmul]
    exact add_le_add hn.1 le_rfl

private lemma nonpos (hx : Controlled D.d x) : D.err x ≤ 0 := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_lt_nsmul h (st (L.mean D.d))
  rw [nsmul_eq_mul, ← D.nsmul hx] at hn
  exact hn.not_ge (D.bound (hx.nsmul n))

theorem integral (hx : Controlled D.d x) :
    ∫ v, D.read x v ∂D.μ = st (L.mean x) := by
  suffices D.err x = 0 from sub_eq_zero.mp this
  apply le_antisymm (D.nonpos hx)
  have e := D.add hx hx.neg
  rw [add_neg_cancel, D.indicator D.zero] at e
  exact e.le.trans (add_le_of_nonpos_right (D.nonpos hx.neg))

end Density

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

end
end
end

-- Limiting Globally Valued Field

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

open MeasureTheory

variable {E : Type} [Field E]

private lemma make_abs (f : E → ℝ) (h0 : f 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → f (x + y) ≤ f x ⊔ f y) :
    ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = f x := by
  classical
  let g (x : E) := if x = 0 then 0 else Real.exp (f x)
  have g0 : g 0 = 0 := ite_eq_left rfl
  have mul (x y : E) : g (x * y) = g x * g y := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g0]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [g0]
    simp [g, hx, hy, hm hx hy, Real.exp_add]
  have hn (x : E) : 0 ≤ g x := by unfold g; split <;> positivity
  have na : IsNonarchimedean g := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_add]; exact le_sup_right
    rcases eq_or_ne y 0 with rfl | hy
    · rw [add_zero]; exact le_sup_left
    rcases eq_or_ne (x + y) 0 with h | h
    · rw [h, g0]; exact (hn x).trans le_sup_left
    simpa [g, hx, hy, h, Real.exp_monotone.map_sup] using Real.exp_monotone (ha hx hy h)
  let a : AbsoluteValue E ℝ :=
    ⟨⟨g, mul⟩, hn, fun x => by simp [g], fun _ _ => na.add_le hn⟩
  refine ⟨a, na, fun x => ?_⟩
  change Real.log (g x) = _
  by_cases hx : x = 0 <;> simp [g, hx, h0]

variable {R A : Type*} {P : Type}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]

theorem Costs.exists_globallyValuedField (L : Costs R A P) [Countable E]
    {δ : R} (hδ : 0 < δ) (ht : Tiny δ)
    (c : E → A) (h0 : c 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → c (x * y) = c x + c y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → ∀ p, L.eval p (c (x + y)) ≤
      (L.eval p (c x) ⊔ L.eval p (c y)) + (L.eval p (c 2) ⊔ 0))
    (prod : ∀ x, L.mean (c x) = 0)
    (bound : ∀ x, Limited (L.mean |c x|))
    (two : Tiny (L.mean |c 2|)) :
    ∃ (D : Density L) (G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot), G.μ = D.μ ∧
      (∀ x, Controlled D.d (c x)) ∧
      (∀ v x, Real.log (G.abs v x) = D.read (c x) v) ∧
      (∀ x, Tiny (L.mean |c x|) → ∀ v, G.abs v x ≤ 1) := by
  obtain ⟨D, hD⟩ := L.exists_density c bound hδ ht
  have small (x : E) (hx : Tiny (L.mean |c x|)) (v : D.Spot) : D.read (c x) v = 0 :=
    ((hD x).2 hx v.place v.pos).st_eq_zero
  have local_abs (v : D.Spot) :
      ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = D.read (c x) v := by
    let l x := D.ratio (c x) v
    have hl (x) : Limited (l x) := D.limited_ratio (hD x).1 v
    have l0 : l 0 = 0 := by simp [l, Density.ratio, h0]
    have l2 : st (l 2) = 0 := small 2 two v
    refine make_abs (fun x => st (l x)) (by simp [l0]) ?_ ?_
    · intro x y hx hy
      rw [← (hl x).st_add (hl y)]
      simp [l, Density.ratio, hm hx hy, add_div]
    · intro x y hx hy h
      have hle : l (x + y) ≤ (l x ⊔ l y) + (l 2 ⊔ l 0) := by
        dsimp only [l, Density.ratio]
        rw [max_div_div_right v.pos.le, max_div_div_right v.pos.le, ← add_div, h0, map_zero]
        exact div_le_div_of_nonneg_right (ha hx hy h v.place) v.pos.le
      have hb := (hl x).max (hl y)
      have hc := (hl 2).max (hl 0)
      have hh := (hl _).st_le (hb.add hc) hle
      rwa [hb.st_add hc, (hl x).st_max (hl y), (hl 2).st_max (hl 0),
        l0, st_zero, l2, sup_idem, add_zero] at hh
  choose a hna he using local_abs
  let G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot :=
    { μ := D.μ
      abs := a
      nonarch := hna
      integrable x := by simp_rw [he]; exact D.integrable (hD x).1
      prod_eq x := by simp_rw [he]; rw [D.integral (hD x).1, prod x, st_zero]
      small := .inl inferInstance }
  refine ⟨D, G, rfl, fun x => (hD x).1, he, fun x hx v => le_of_not_gt fun h => ?_⟩
  exact (Real.log_pos h).ne' ((he v x).trans (small x hx v))

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

end
end
end
