import Conjectures.Erdos.P100.Part000

namespace Diameter100
namespace Sweep
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Edge := ℝ × ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rate (y : ℝ → ℝ) (e : Edge) : ℝ :=
  (y e.1 - y e.2) / (e.2 - e.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def height (y : ℝ → ℝ) (e : Edge) (x : ℝ) : ℝ :=
  y e.2 + (e.2 - x) * rate y e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem height_right (y : ℝ → ℝ) (e : Edge) : height y e e.2 = y e.2 := by
  simp [height]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem height_left (y : ℝ → ℝ) {e : Edge} (h : e.1 < e.2) : height y e e.1 = y e.1 := by
  unfold height rate
  rw [mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr h))]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Starts (V : Finset ℝ) (e : Edge) : Prop := e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 < e.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Crosses (y : ℝ → ℝ) (e f : Edge) : Prop :=
  ∃ x z : ℝ, e.1 ≤ x ∧ f.1 ≤ x ∧ x < z ∧ z ≤ e.2 ∧ z ≤ f.2 ∧
    height y e x < height y f x ∧ height y f z < height y e z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def DistinctRates (y : ℝ → ℝ) (E : Finset Edge) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → rate y e = rate y f → e = f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NoCrossing (y : ℝ → ℝ) (E : Finset Edge) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬Crosses y e f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Gap (y : ℝ → ℝ) (E : Finset Edge) (e f : Edge) : Prop where
  lower : e ∈ E
  upper : f ∈ E
  same : e.2 = f.2
  lt : rate y e < rate y f
  next : ∀ g ∈ E, g.2 = e.2 → rate y e < rate y g → rate y f ≤ rate y g
variable {V : Finset ℝ} {y : ℝ → ℝ} {E : Finset Edge} {e f g h : Edge}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Gap.lt_height (G : Gap y E e f) {x : ℝ} (hx : x < e.2) :
    height y e x < height y f x := by
  unfold height
  rw [← G.same]
  gcongr
  exact G.lt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Blocker (V : Finset ℝ) (y : ℝ → ℝ) (e f : Edge) (x : ℝ) : Prop where
  mem : x ∈ V
  left₁ : e.1 ≤ x
  left₂ : f.1 ≤ x
  right : x < e.2
  lo : height y e x ≤ y x
  hi : y x ≤ height y f x
  last : ∀ z ∈ V, x < z → z < e.2 → y z < height y e z ∨ height y f z < y z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Gap.blocker (G : Gap y E e f) (he : Starts V e) (hf : Starts V f) :
    ∃ x, Blocker V y e f x := by
  let T := V.filter fun x => e.1 ≤ x ∧ f.1 ≤ x ∧ x < e.2 ∧
    height y e x ≤ y x ∧ y x ≤ height y f x
  have hn : T.Nonempty := by
    rcases le_total f.1 e.1 with h | h
    · have hl := G.lt_height he.2.2
      rw [height_left y he.2.2] at hl
      exact ⟨e.1, Finset.mem_filter.mpr
        ⟨he.1, le_rfl, h, he.2.2, (height_left y he.2.2).le, hl.le⟩⟩
    · have hlt : f.1 < e.2 := hf.2.2.trans_eq G.same.symm
      have hl := G.lt_height hlt
      rw [height_left y hf.2.2] at hl
      exact ⟨f.1, Finset.mem_filter.mpr
        ⟨hf.1, h, le_rfl, hlt, hl.le, (height_left y hf.2.2).ge⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image T id hn
  obtain ⟨hx, h₁, h₂, h₃, h₄, h₅⟩ := Finset.mem_filter.mp hx
  refine ⟨x, hx, h₁, h₂, h₃, h₄, h₅, ?_⟩
  intro z hz hl hu
  by_contra! hh
  exact (not_le_of_gt hl) (hmax z
    (Finset.mem_filter.mpr ⟨hz, h₁.trans hl.le, h₂.trans hl.le, hu, hh.1, hh.2⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Gap.no_earlier (G : Gap y E e f) (K : Gap y E g h) (hn : NoCrossing y E)
    (he : e.2 ∈ V) {x : ℝ} (p : Blocker V y e f x) (q : Blocker V y g h x)
    (h₁ : height y e x < height y h x) (h₂ : height y g x < height y f x) :
    ¬e.2 < g.2 := by
  intro hz
  rcases q.last e.2 he p.right hz with hl | hu
  · apply hn g K.lower f G.upper
    refine ⟨x, e.2, q.left₁, p.left₂, p.right, hz.le, G.same.le, h₂, ?_⟩
    rwa [G.same, height_right, ← G.same]
  · apply hn e G.lower h K.upper
    refine ⟨x, e.2, p.left₁, q.left₂, p.right, le_rfl, (hz.trans_eq K.same).le, h₁, ?_⟩
    rwa [height_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Gap.blocker_unique (G : Gap y E e f) (K : Gap y E g h) (hn : NoCrossing y E)
    (hd : DistinctRates y E) (he : e.2 ∈ V) (hg : g.2 ∈ V)
    {x : ℝ} (p : Blocker V y e f x) (q : Blocker V y g h x)
    (hbit : (y x < height y f x) ↔ (y x < height y h x)) : e = g := by
  have h₁ : height y e x < height y h x := by
    by_cases hh : y x < height y f x
    · exact p.lo.trans_lt (hbit.mp hh)
    · exact ((G.lt_height p.right).trans_le (le_of_not_gt hh)).trans_le q.hi
  have h₂ : height y g x < height y f x := by
    by_cases hh : y x < height y h x
    · exact q.lo.trans_lt (hbit.mpr hh)
    · exact ((K.lt_height q.right).trans_le (le_of_not_gt hh)).trans_le p.hi
  have hsame : e.2 = g.2 :=
    le_antisymm (le_of_not_gt (K.no_earlier G hn hg q p h₂ h₁))
      (le_of_not_gt (G.no_earlier K hn he p q h₁ h₂))
  apply hd e G.lower g K.lower hsame
  rcases lt_trichotomy (rate y e) (rate y g) with hh | hh | hh
  · have hl := G.next g K.lower hsame.symm hh
    unfold height at h₂
    rw [← G.same, ← hsame] at h₂
    linarith only [h₂, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr p.right.le)]
  · exact hh
  · have hl := K.next e G.lower hsame hh
    unfold height at h₁
    rw [← K.same, hsame] at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr q.right.le)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TopEdge (y : ℝ → ℝ) (E : Finset Edge) (e : Edge) : Prop :=
  ∀ f ∈ E, f.2 = e.2 → rate y f ≤ rate y e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem top_or_gap (he : e ∈ E) : TopEdge y E e ∨ ∃ f, Gap y E e f := by
  classical
  by_cases h : TopEdge y E e
  · exact Or.inl h
  right
  unfold TopEdge at h
  push Not at h
  obtain ⟨f, hf, hs, hl⟩ := h
  let T := E.filter (fun g => g.2 = e.2 ∧ rate y e < rate y g)
  have hm : f ∈ T := Finset.mem_filter.mpr ⟨hf, hs, hl⟩
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image T (rate y) ⟨f, hm⟩
  obtain ⟨hg, hsame, hlt⟩ := Finset.mem_filter.mp hg
  exact ⟨g, he, hg, hsame.symm, hlt, fun i hi heq hil =>
    hmin i (Finset.mem_filter.mpr ⟨hi, heq, hil⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Charge (V : Finset ℝ) (y : ℝ → ℝ) (E : Finset Edge) (e : Edge) (c : ℝ × ℕ) : Prop :=
  (c.2 = 0 ∧ c.1 = e.2 ∧ TopEdge y E e) ∨
  (c.2 ≠ 0 ∧ ∃ f, Gap y E e f ∧ Blocker V y e f c.1 ∧ (c.2 = 1 ↔ y c.1 < height y f c.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_exists (he : e ∈ E) (hs : ∀ i ∈ E, Starts V i) :
    ∃ c ∈ V ×ˢ Finset.range 3, Charge V y E e c := by
  rcases top_or_gap (y := y) he with ht | ⟨f, G⟩
  · exact ⟨(e.2, 0), Finset.mem_product.mpr ⟨(hs e he).2.1, by simp⟩, Or.inl ⟨rfl, rfl, ht⟩⟩
  obtain ⟨x, hx⟩ := G.blocker (hs e he) (hs f G.upper)
  by_cases h : y x < height y f x
  · exact ⟨(x, 1), Finset.mem_product.mpr ⟨hx.mem, by simp⟩,
      Or.inr ⟨by simp, f, G, hx, by simp [h]⟩⟩
  · exact ⟨(x, 2), Finset.mem_product.mpr ⟨hx.mem, by simp⟩,
      Or.inr ⟨by simp, f, G, hx, by simp [h]⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem charge_inj (hs : ∀ i ∈ E, Starts V i) (hd : DistinctRates y E) (hn : NoCrossing y E)
    (he : e ∈ E) (hg : g ∈ E) {c : ℝ × ℕ}
    (p : Charge V y E e c) (q : Charge V y E g c) : e = g := by
  rcases p with ⟨h₀, heq, ht⟩ | ⟨h₀, f, G, p, hb⟩
  · rcases q with ⟨_, heq', ht'⟩ | ⟨hh, _⟩
    · have h := heq.symm.trans heq'
      exact hd e he g hg h (le_antisymm (ht' e he h) (ht g hg h.symm))
    · exact (hh h₀).elim
  rcases q with ⟨hh, _⟩ | ⟨_, h, K, q, hb'⟩
  · exact (h₀ hh).elim
  exact G.blocker_unique K hn hd (hs e he).2.1 (hs g hg).2.1 p q (hb.symm.trans hb')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem planar_bound (hs : ∀ i ∈ E, Starts V i) (hd : DistinctRates y E)
    (hn : NoCrossing y E) : E.card ≤ 3 * V.card := by
  classical
  have h : ∀ e ∈ E, ∃ c ∈ V ×ˢ Finset.range 3, Charge V y E e c :=
    fun _ he => charge_exists he hs
  choose! F hF₁ hF₂ using h
  have hF : ∀ e ∈ E, F e ∈ V ×ˢ Finset.range 3 ∧ Charge V y E e (F e) :=
    fun e he => ⟨hF₁ e he, hF₂ e he⟩
  have hi : Set.InjOn F (E : Set Edge) := by
    intro e he g hg hh
    exact charge_inj hs hd hn he hg (hF e he).2 (hh ▸ (hF g hg).2)
  have hsub : E.image F ⊆ V ×ˢ Finset.range 3 := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
    exact (hF e he).1
  simpa only [Finset.card_image_of_injOn hi, Finset.card_product, Finset.card_range, mul_comm]
    using Finset.card_le_card hsub
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def crossings (y : ℝ → ℝ) (E : Finset Edge) : Finset (Edge × Edge) := by
  classical
  exact (E ×ˢ E).filter fun ef => Crosses y ef.1 ef.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_crossings {p : Edge × Edge} :
    p ∈ crossings y E ↔ p.1 ∈ E ∧ p.2 ∈ E ∧ Crosses y p.1 p.2 := by
  classical
  simp only [crossings, Finset.mem_filter, Finset.mem_product, and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crossing_bound (hs : ∀ i ∈ E, Starts V i) (hd : DistinctRates y E) :
    E.card ≤ 3 * V.card + (crossings y E).card := by
  classical
  let T := (crossings y E).image Prod.fst
  have ht : T ⊆ E := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact (mem_crossings.mp hp).1
  have h : (E \ T).card ≤ 3 * V.card := by
    apply planar_bound (y := y) (fun e he => hs e (Finset.sdiff_subset he))
      (fun e he f hf => hd e (Finset.sdiff_subset he) f (Finset.sdiff_subset hf))
    intro e he f hf hc
    apply (Finset.mem_sdiff.mp he).2
    exact Finset.mem_image.mpr ⟨(e, f),
      mem_crossings.mpr ⟨Finset.sdiff_subset he, Finset.sdiff_subset hf, hc⟩, rfl⟩
  have h' := Finset.card_sdiff_add_card_eq_card ht
  have hb : T.card ≤ (crossings y E).card := Finset.card_image_le
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def endpoints (e : Edge) : Finset ℝ := {e.1, e.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Crosses.intersection (h : Crosses y e f) :
    ∃ z : ℝ, e.1 < z ∧ f.1 < z ∧ z < e.2 ∧ z < f.2 ∧ height y e z = height y f z := by
  obtain ⟨x, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  let d := fun z => height y e z - height y f z
  have hc : Continuous d := by unfold d height; fun_prop
  have hx : d x < 0 := sub_neg.mpr h₆
  have hw : 0 < d w := sub_pos.mpr h₇
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc h₃.le hc.continuousOn ⟨hx.le, hw.le⟩
  have hl : x < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have hu : z < w := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  exact ⟨z, h₁.trans_lt hl, h₂.trans_lt hl, hu.trans_le h₄, hu.trans_le h₅, sub_eq_zero.mp he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Crosses.rate_ne (h : Crosses y e f) : rate y e ≠ rate y f := by
  rintro he
  obtain ⟨x, w, _, _, _, _, _, hx, hw⟩ := h
  unfold height at hx hw
  rw [he] at hx hw
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Crosses.unique (h : Crosses y e f) {x z : ℝ}
    (hx : height y e x = height y f x) (hz : height y e z = height y f z) : x = z := by
  have hr := h.rate_ne
  unfold height at hx hz
  have he : (x - z) * (rate y e - rate y f) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hr))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem end_height (he : e.1 < e.2) {x : ℝ} (hx : x ∈ endpoints e) :
    height y e x = y x := by
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact height_left _ he
  rw [Finset.mem_singleton.mp h, height_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Crosses.disjoint (h : Crosses y e f) : Disjoint (endpoints e) (endpoints f) := by
  obtain ⟨z, h₁, h₂, h₃, h₄, he⟩ := h.intersection
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have hh : height y e x = height y f x :=
    (end_height (h₁.trans h₃) hx).trans (end_height (h₂.trans h₄) hx').symm
  have hz := h.unique hh he
  simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx <;> linarith
end Sweep
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def Avg.blend {X : Type*} (μ ν : Avg X) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    Avg X where
  val f := p * μ.val f + (1 - p) * ν.val f
  const a := by rw [μ.const, ν.const]; ring
  add hf hg := by rw [μ.add hf hg, ν.add hf hg]; ring
  scale a hf := by rw [μ.scale a hf, ν.scale a hf]; ring
  mono hf hg h := add_le_add (mul_le_mul_of_nonneg_left (μ.mono hf hg h) hp.1)
    (mul_le_mul_of_nonneg_left (ν.mono hf hg h) (sub_nonneg.mpr hp.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def retain {X : Type*} (T : Finset X) : Finset X → ℝ := ind (T ⊆ ·)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_mean {X : Type*} (V : Finset X) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∃ μ : Avg (Finset X), ∀ T ⊆ V, μ.val (retain T) = p ^ T.card := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨Avg.point ∅, fun T hT => ?_⟩
    simp [Finset.subset_empty.mp hT, Avg.point, retain, ind]
  | @insert a V ha ih =>
    obtain ⟨μ, hm⟩ := ih
    let μ₁ := μ.map (insert a)
    let μ₂ := μ.map (fun s => s.erase a)
    refine ⟨μ₁.blend μ₂ p hp, fun T hT => ?_⟩
    let R := T.erase a
    have hR : R ⊆ V := by
      intro x hx
      obtain ⟨hn, hx⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (hT hx)).resolve_left hn
    have h₁ : μ₁.val (retain T) = p ^ R.card := by
      have he : (fun s => retain T (insert a s)) = retain R := by
        funext s
        have hh : T ⊆ insert a s ↔ R ⊆ s := by
          simp only [R, Finset.subset_iff, Finset.mem_insert, Finset.mem_erase]
          grind
        simp only [retain, ind, hh]
        split <;> simp_all
      exact (congrArg μ.val he).trans (hm R hR)
    change p * μ₁.val (retain T) + (1 - p) * μ₂.val (retain T) = _
    rw [h₁]
    by_cases haT : a ∈ T
    · have he : (fun s : Finset X => retain T (s.erase a)) = fun _ => 0 := by
        funext s
        have hn : ¬T ⊆ s.erase a := fun h => (Finset.mem_erase.mp (h haT)).1 rfl
        exact ite_eq_right hn
      have h₂ : μ₂.val (retain T) = 0 := (congrArg μ.val he).trans (μ.const 0)
      rw [h₂, mul_zero, add_zero, ← Finset.card_erase_add_one haT, pow_succ']
    · have hRT : R = T := Finset.erase_eq_of_notMem haT
      have he : (fun s : Finset X => retain T (s.erase a)) = retain T := by
        funext s
        have hh : T ⊆ s.erase a ↔ T ⊆ s := by
          simp only [Finset.subset_iff, Finset.mem_erase]
          grind
        simp only [retain, ind, hh]
        split <;> simp_all
      have h₂ : μ₂.val (retain T) = p ^ T.card :=
        (congrArg μ.val he).trans (hm T (hRT ▸ hR))
      rw [h₂, hRT]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def sample {X I : Type*} (s : Finset I) (D : I → Finset X) (W : Finset X) :
    Finset I := by
  classical exact s.filter (fun i => D i ⊆ W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_sample {X I : Type*} {s : Finset I} {D : I → Finset X} {W : Finset X} {i : I} :
    i ∈ sample s D W ↔ i ∈ s ∧ D i ⊆ W := by
  classical exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_bnd {X I : Type*} (s : Finset I) (D : I → Finset X) :
    Bnd (fun W => ((sample s D W).card : ℝ)) :=
  Bnd.count (fun _ _ h => (mem_sample.mp h).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sample_val {X I : Type*} (s : Finset I) (D : I → Finset X) {V : Finset X}
    {μ : Avg (Finset X)} {p : ℝ} (hm : ∀ T ⊆ V, μ.val (retain T) = p ^ T.card)
    (k : ℕ) (hs : ∀ i ∈ s, D i ⊆ V ∧ (D i).card = k) :
    μ.val (fun W => ((sample s D W).card : ℝ)) = s.card * p ^ k := by
  classical
  have he : (fun W => ((sample s D W).card : ℝ)) = fun W => ∑ i ∈ s, retain (D i) W := by
    funext W
    unfold sample retain ind
    symm
    convert Finset.sum_boole (R := ℝ) (fun i => D i ⊆ W) s using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : D i ⊆ W <;> simp only [h, ↓reduceIte]
  rw [he, μ.sum s (fun i => retain (D i)) (fun _ _ => ind_bnd _)]
  have hx : ∀ i ∈ s, μ.val (retain (D i)) = p ^ k := by
    intro i hi
    rw [hm _ (hs i hi).1, (hs i hi).2]
  rw [Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul]
namespace Sweep
variable {V : Finset ℝ} {y : ℝ → ℝ} {E : Finset Edge} {e f : Edge}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourEnds (q : Edge × Edge) : Finset ℝ := endpoints q.1 ∪ endpoints q.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Starts.ends (h : Starts V e) : endpoints e ⊆ V ∧ (endpoints e).card = 2 :=
  ⟨Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2.1), Finset.card_pair h.2.2.ne⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crossing_sample (W : Finset ℝ) :
    crossings y (sample E endpoints W) = sample (crossings y E) fourEnds W := by
  ext q
  simp only [mem_crossings, mem_sample, fourEnds, Finset.union_subset_iff]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crossing_inequality (hs : ∀ i ∈ E, Starts V i) (hd : DistinctRates y E)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    E.card * p ^ 2 ≤ 3 * (V.card * p) + (crossings y E).card * p ^ 4 := by
  classical
  let X : ℝ → Finset ℝ := fun x => {x}
  let Q := crossings y E
  obtain ⟨μ, hm⟩ := sample_mean V hp
  have hnat (W : Finset ℝ) : (sample E endpoints W).card ≤
      3 * (sample V X W).card + (sample Q fourEnds W).card := by
    rw [← crossing_sample]
    apply crossing_bound
    · intro e he
      obtain ⟨he, he'⟩ := mem_sample.mp he
      obtain ⟨hl, hr, hh⟩ := hs e he
      exact ⟨mem_sample.mpr ⟨hl, Finset.singleton_subset_iff.mpr (he' (by simp [endpoints]))⟩,
        mem_sample.mpr ⟨hr, Finset.singleton_subset_iff.mpr (he' (by simp [endpoints]))⟩, hh⟩
    · exact fun e he f hf => hd e (mem_sample.mp he).1 f (mem_sample.mp hf).1
  have hreal (W : Finset ℝ) : ((sample E endpoints W).card : ℝ) ≤
      3 * (sample V X W).card + (sample Q fourEnds W).card := by exact_mod_cast hnat W
  have hV := sample_bnd V X
  have hQ := sample_bnd Q fourEnds
  have h := μ.mono (sample_bnd E endpoints) ((hV.scale 3).add hQ) hreal
  have hv : ∀ x ∈ V, X x ⊆ V ∧ (X x).card = 1 := by simp [X]
  have he := fun i hi => (hs i hi).ends
  have hq : ∀ q ∈ Q, fourEnds q ⊆ V ∧ (fourEnds q).card = 4 := by
    intro q hq
    obtain ⟨h₁, h₂, hc⟩ := mem_crossings.mp hq
    refine ⟨Finset.union_subset (he _ h₁).1 (he _ h₂).1, ?_⟩
    rw [fourEnds, Finset.card_union_of_disjoint hc.disjoint, (he _ h₁).2, (he _ h₂).2]
  rw [μ.add (hV.scale 3) hQ, μ.scale 3 hV, sample_val E endpoints hm 2 he,
    sample_val V X hm 1 hv, sample_val Q fourEnds hm 4 hq, pow_one] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Line := ℝ × ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def value (l : Line) (x : ℝ) : ℝ := l.2 - x * l.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def through (y : ℝ → ℝ) (e : Edge) : Line :=
  (rate y e, y e.2 + e.2 * rate y e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_through (y : ℝ → ℝ) (e : Edge) (x : ℝ) :
    value (through y e) x = height y e x := by
  unfold value through height
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem through_unique {l : Line} (h : e.1 < e.2)
    (h₁ : y e.1 = value l e.1) (h₂ : y e.2 = value l e.2) : through y e = l := by
  have he : rate y e = l.1 := by
    unfold rate
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr h))).mpr
    rw [h₁, h₂]
    unfold value
    ring
  unfold through
  rw [he, h₂]
  apply Prod.ext
  · rfl
  · unfold value; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Adjacent (V : Finset ℝ) (y : ℝ → ℝ) (e : Edge) : Prop :=
  Starts V e ∧ ∀ x ∈ V, e.1 < x → x < e.2 → y x ≠ height y e x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Adjacent.unique (he : Adjacent V y e) (hf : Adjacent V y f)
    (h : through y e = through y f) (hl : e.1 < f.2) (hr : f.1 < e.2) : e = f := by
  have hh (x : ℝ) : height y e x = height y f x := by rw [← value_through, ← value_through, h]
  apply Prod.ext
  · apply le_antisymm <;> apply le_of_not_gt
    · intro hn
      exact hf.2 _ he.1.1 hn hl ((height_left y he.1.2.2).symm.trans (hh _))
    · intro hn
      exact he.2 _ hf.1.1 hn hr ((height_left y hf.1.2.2).symm.trans (hh _).symm)
  · apply le_antisymm <;> apply le_of_not_gt
    · intro hn
      exact he.2 _ hf.1.2.1 hl hn ((height_right y f).symm.trans (hh _).symm)
    · intro hn
      exact hf.2 _ he.1.2.1 hr hn ((height_right y e).symm.trans (hh _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def segments (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) : Finset Edge := by
  classical
  exact (V ×ˢ V).filter fun e => Adjacent V y e ∧ through y e ∈ L
variable {L : Finset Line}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_segments : e ∈ segments V y L ↔ Adjacent V y e ∧ through y e ∈ L := by
  classical
  simp only [segments, Finset.mem_filter, Finset.mem_product]
  exact ⟨And.right, fun h => ⟨⟨h.1.1.1, h.1.1.2.1⟩, h⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem segments_rates (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) :
    DistinctRates y (segments V y L) := by
  intro e he f hf hs hr
  have h₁ := (mem_segments.mp he).1
  have h₂ := (mem_segments.mp hf).1
  exact h₁.unique h₂ (by unfold through; rw [hs, hr])
    (h₁.1.2.2.trans_eq hs) (h₂.1.2.2.trans_eq hs.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem segment_crossings (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) :
    (crossings y (segments V y L)).card ≤ L.card ^ 2 := by
  classical
  let S := crossings y (segments V y L)
  let F (q : Edge × Edge) := (through y q.1, through y q.2)
  have hi : Set.InjOn F (S : Set (Edge × Edge)) := by
    intro a ha b hb he
    have hl : through y a.1 = through y b.1 := congrArg Prod.fst he
    have hr : through y a.2 = through y b.2 := congrArg Prod.snd he
    obtain ⟨ha₁, ha₂, ca⟩ := mem_crossings.mp ha
    obtain ⟨hb₁, hb₂, cb⟩ := mem_crossings.mp hb
    obtain ⟨x, hx₁, hx₂, hx₃, hx₄, hx⟩ := ca.intersection
    obtain ⟨z, hz₁, hz₂, hz₃, hz₄, hz⟩ := cb.intersection
    have h : height y a.1 z = height y a.2 z := by
      rw [← value_through, ← value_through, hl, hr, value_through, value_through, hz]
    have h' := ca.unique hx h
    subst z
    exact Prod.ext
      ((mem_segments.mp ha₁).1.unique (mem_segments.mp hb₁).1 hl (hx₁.trans hz₃) (hz₁.trans hx₃))
      ((mem_segments.mp ha₂).1.unique (mem_segments.mp hb₂).1 hr (hx₂.trans hz₄) (hz₂.trans hx₄))
  have hs : S.image F ⊆ L ×ˢ L := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h₁, h₂, _⟩ := mem_crossings.mp hb
    exact Finset.mem_product.mpr ⟨(mem_segments.mp h₁).2, (mem_segments.mp h₂).2⟩
  simpa only [Finset.card_image_of_injOn hi, Finset.card_product, pow_two] using Finset.card_le_card hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def onLine (V : Finset ℝ) (y : ℝ → ℝ) (l : Line) : Finset ℝ :=
  V.filter (fun x => y x = value l x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem previous_segment {l : Line} (hl : l ∈ L) {u x : ℝ}
    (hu : u ∈ onLine V y l) (hx : x ∈ onLine V y l) (hux : u < x) :
    ∃ e ∈ segments V y L, through y e = l ∧ e.2 = x := by
  let T := (onLine V y l).filter (· < x)
  have hT : T.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, hux⟩⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image T id hT
  obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz, hzl⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx, hxl⟩ := Finset.mem_filter.mp hx
  have he : through y (z, x) = l := through_unique hz' hzl hxl
  refine ⟨(z, x), mem_segments.mpr ⟨⟨⟨hz, hx, hz'⟩, ?_⟩, he.symm ▸ hl⟩, he, rfl⟩
  intro w hw hzw hwx hwe
  rw [← value_through, he] at hwe
  exact (not_le_of_gt hzw)
    (hmax w (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, hwe⟩, hwx⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_segments {l : Line} (hl : l ∈ L) :
    (onLine V y l).card ≤ ((segments V y L).filter (fun e => through y e = l)).card + 1 := by
  let S := onLine V y l
  let T := (segments V y L).filter (fun e => through y e = l)
  change S.card ≤ T.card + 1
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image S id h
  have hs : S.erase u ⊆ T.image Prod.snd := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨e, he, he', heq⟩ := previous_segment hl hu hx (lt_of_le_of_ne (hmin x hx) hne.symm)
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, he'⟩, heq⟩
  have h₁ := (Finset.card_le_card hs).trans Finset.card_image_le
  have h₂ := Finset.card_erase_add_one hu
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidences_le_segments (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) :
    (∑ l ∈ L, (onLine V y l).card) ≤ (segments V y L).card + L.card := by
  have hm : ∀ e ∈ segments V y L, through y e ∈ L := fun _ he => (mem_segments.mp he).2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ l ∈ L, (((segments V y L).filter (fun e => through y e = l)).card + 1) :=
      Finset.sum_le_sum (fun _ hl => line_segments hl)
    _ = _ := by rw [Finset.sum_add_distrib]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidence_inequality (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    ((∑ l ∈ L, (onLine V y l).card : ℕ) : ℝ) * p ^ 2 ≤
      L.card * p ^ 2 + 3 * (V.card * p) + (L.card : ℝ) ^ 2 * p ^ 4 := by
  let S := segments V y L
  have hs : ∀ e ∈ S, Starts V e := fun _ he => (mem_segments.mp he).1.1
  have h := crossing_inequality hs (segments_rates V y L) p hp
  have hc : ((crossings y S).card : ℝ) ≤ (L.card : ℝ) ^ 2 := by
    exact_mod_cast segment_crossings V y L
  have hl : ((∑ l ∈ L, (onLine V y l).card : ℕ) : ℝ) ≤ S.card + L.card := by
    exact_mod_cast incidences_le_segments V y L
  linarith only [h, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ p ^ 4),
    mul_le_mul_of_nonneg_right hl (sq_nonneg p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_scalar {h m n : ℝ} (hh : 0 < h) (hn : 0 < n)
    (hi : ∀ p ∈ Set.Icc (0 : ℝ) 1, h * m * p ^ 2 ≤ 3 * (n * p) + m ^ 2 * p ^ 4) :
    h * m ≤ 6 * n ∨ h ^ 3 * m ≤ 72 * n ^ 2 := by
  rcases le_or_gt (h * m) (6 * n) with hl | hu
  · exact Or.inl hl
  right
  have hm : 0 < m := by nlinarith
  let p := 6 * n / (h * m)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity)).mpr hu.le
  have hd := hi p ⟨hp.le, hp'⟩
  have he : h * m * p = 6 * n := by
    unfold p
    field_simp
  have hf : 3 * n ≤ m ^ 2 * p ^ 3 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hd, congrArg (fun x : ℝ => x * p) he]
  apply le_of_mul_le_mul_left _ (show 0 < 3 * n by positivity)
  calc
    3 * n * (h ^ 3 * m) ≤ (m ^ 2 * p ^ 3) * (h ^ 3 * m) := by gcongr
    _ = (h * m * p) ^ 3 := by ring
    _ = 3 * n * (72 * n ^ 2) := by rw [he]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_lines (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) (h : ℝ) (hh : 0 < h)
    (hr : ∀ l ∈ L, h + 1 ≤ ((onLine V y l).card : ℝ)) :
    h * L.card ≤ 6 * V.card ∨ h ^ 3 * L.card ≤ 72 * (V.card : ℝ) ^ 2 := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
  · left
    simp
  have hv : 0 < (V.card : ℝ) := by
    have hb : (onLine V y l).card ≤ V.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hb' : ((onLine V y l).card : ℝ) ≤ V.card := Nat.cast_le.mpr hb
    linarith [hr l hl]
  have hb : (h + 1) * L.card ≤ ((∑ l ∈ L, (onLine V y l).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _l ∈ L, (h + 1) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum hr
  apply rich_scalar hh hv
  intro p hp
  linarith only [incidence_inequality V y L p hp, mul_le_mul_of_nonneg_right hb (sq_nonneg p)]
end Sweep
end Diameter100
namespace Diameter100
namespace Sweep
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rich (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) (i : ℕ) : Finset Line :=
  L.filter fun l => i < (onLine V y l).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def clipped (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) (i : ℕ) : ℝ :=
  ∑ l ∈ L, ((min i (onLine V y l).card : ℕ) : ℝ) ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_increment (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) (i : ℕ) :
    clipped V y L (i + 1) - clipped V y L i =
      (rich V y L i).card * (2 * (i : ℝ) + 1) := by
  classical
  unfold clipped
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ l ∈ L, if i < (onLine V y l).card then 2 * (i : ℝ) + 1 else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : i < (onLine V y l).card
      · rw [ite_eq_left h, min_eq_left h.le, min_eq_left (Nat.succ_le_iff.mpr h),
          Nat.cast_succ]
        ring
      · rw [ite_eq_right h, min_eq_right (le_of_not_gt h), min_eq_right (by omega), sub_self]
    _ = _ := by rw [← Finset.sum_filter]; simp [rich, mul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_scalar {i m n : ℝ} (hi : 1 ≤ i) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hr : i * m ≤ 6 * n ∨ i ^ 3 * m ≤ 72 * n ^ 2) :
    m * (2 * i + 1) ≤ 18 * n + 432 * n ^ 2 * (1 / i - 1 / (i + 1)) := by
  have h : m * (2 * i + 1) ≤ 3 * i * m := by nlinarith
  have hpos : 0 < i := zero_lt_one.trans_le hi
  have hdiff : 1 / i - 1 / (i + 1) = 1 / (i * (i + 1)) := by field_simp; ring
  rw [hdiff, mul_one_div]
  rcases hr with hr | hr
  · have hnn : 0 ≤ 432 * n ^ 2 / (i * (i + 1)) := by positivity
    linarith
  · have hh : 3 * i * m ≤ 432 * n ^ 2 / (i * (i + 1)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (3 * i * m) * (i * (2 * i)) := by gcongr; linarith
        _ = 6 * (i ^ 3 * m) := by ring
        _ ≤ _ := by linarith
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_step (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) (i : ℕ) (hi : 1 ≤ i) :
    clipped V y L (i + 1) - clipped V y L i ≤
      18 * V.card + 432 * (V.card : ℝ) ^ 2 * (1 / i - 1 / ((i : ℝ) + 1)) := by
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  rw [clip_increment]
  apply tail_scalar hi' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply rich_lines V y _ _ (by linarith)
  intro l hl
  have h := (Finset.mem_filter.mp hl).2
  exact_mod_cast (show i + 1 ≤ (onLine V y l).card from h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clip_bound (V : Finset ℝ) (y : ℝ → ℝ) (L : Finset Line) (k t : ℕ) (hk : 1 ≤ k) :
    clipped V y L (k + t) ≤ (k : ℝ) ^ 2 * L.card + 18 * (V.card : ℝ) * t +
      432 * (V.card : ℝ) ^ 2 * (1 / k - 1 / ((k : ℝ) + t)) := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_self]
    unfold clipped
    calc
      _ ≤ ∑ _l ∈ L, (k : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro l _
        gcongr
        exact min_le_left _ _
      _ = _ := by simp [mul_comm]
  | succ t ih =>
    have h := clip_step V y L (k + t) (by omega)
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at h ⊢
    linarith only [ih, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def determined (V : Finset ℝ) (y : ℝ → ℝ) : Finset Line :=
  ((V ×ˢ V).filter fun e => e.1 < e.2).image (through y)
variable {V : Finset ℝ} {y : ℝ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_pair_line {x z : ℝ} (hx : x ∈ V) (hz : z ∈ V) (h : x < z) :
    ∃ l ∈ determined V y, x ∈ onLine V y l ∧ z ∈ onLine V y l := by
  let e := (x, z)
  refine ⟨through y e, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx, hz⟩, h⟩, rfl⟩, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨hx, ((value_through y e x).trans (height_left y h)).symm⟩
  · exact Finset.mem_filter.mpr ⟨hz, ((value_through y e z).trans (height_right y e)).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_count (V : Finset ℝ) (y : ℝ → ℝ) :
    (V.card : ℝ) ^ 2 - V.card ≤ ∑ l ∈ determined V y, ((onLine V y l).card : ℝ) ^ 2 := by
  let f := fun l => onLine V y l ×ˢ onLine V y l
  have hs : V.offDiag ⊆ (determined V y).biUnion f := by
    rintro ⟨x, z⟩ h
    obtain ⟨hx, hz, hn⟩ := Finset.mem_offDiag.mp h
    rcases lt_or_gt_of_ne hn with hl | hl
    · obtain ⟨l, h, h₁, h₂⟩ := ordered_pair_line (y := y) hx hz hl
      exact Finset.mem_biUnion.mpr ⟨l, h, Finset.mem_product.mpr ⟨h₁, h₂⟩⟩
    · obtain ⟨l, h, h₁, h₂⟩ := ordered_pair_line (y := y) hz hx hl
      exact Finset.mem_biUnion.mpr ⟨l, h, Finset.mem_product.mpr ⟨h₂, h₁⟩⟩
  have hh := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  rw [Finset.offDiag_card] at hh
  have hn := Nat.sub_le_iff_le_add.mp hh
  have hr : (V.card : ℝ) * V.card ≤ (∑ l ∈ determined V y, ((f l).card : ℝ)) + V.card := by
    exact_mod_cast hn
  simpa only [f, Finset.card_product, Nat.cast_mul, pow_two] using sub_le_iff_le_add.mpr hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem beck (V : Finset ℝ) (y : ℝ → ℝ) (hn : 2 ≤ V.card) :
    (∃ l ∈ determined V y, V.card ≤ 128 * (onLine V y l).card) ∨
    V.card ^ 2 ≤ 67108864 * (determined V y).card := by
  classical
  let L := determined V y
  by_cases h : ∃ l ∈ L, V.card ≤ 128 * (onLine V y l).card
  · exact Or.inl h
  right
  push Not at h
  let t := V.card / 128
  have he : clipped V y L (4096 + t) = ∑ l ∈ L, ((onLine V y l).card : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := h l hl
    have hx : (onLine V y l).card ≤ 4096 + t := by unfold t; omega
    rw [min_eq_right hx]
  have hl : (V.card : ℝ) ^ 2 - V.card ≤ clipped V y L (4096 + t) := by
    rw [he]
    exact pair_count V y
  have ht : 128 * (t : ℝ) ≤ V.card := by
    exact_mod_cast (show 128 * t ≤ V.card by unfold t; omega)
  have hn' : 2 ≤ (V.card : ℝ) := by exact_mod_cast hn
  have hu := clip_bound V y L 4096 t (by norm_num)
  simp only [Nat.cast_ofNat] at hu
  have hh : 0 ≤ (V.card : ℝ) ^ 2 * (1 / (4096 + (t : ℝ))) := by positivity
  have hres : (V.card : ℝ) ^ 2 ≤ 67108864 * L.card := by
    nlinarith only [hl, hu, hh, hn', mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg V.card)]
  exact_mod_cast hres
end Sweep
end Diameter100
namespace Diameter100
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem doubled_eq_iff {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    doubled x = doubled y ↔ x.re * y.im = y.re * x.im := by
  have ha : doubled x = doubled y ↔ x * conj y = y * conj x := by
    constructor
    · intro h
      calc
        _ = ((doubled x : ℂ) * conj x) * conj y := by rw [doubled_mul hx]
        _ = ((doubled y : ℂ) * conj y) * conj x := by rw [h]; ring
        _ = _ := by rw [doubled_mul hy]
    · intro h
      apply phase_eq (by simpa using hx)
      apply mul_right_cancel₀ (show conj y ≠ 0 by simpa using hy)
      rw [mul_right_comm, doubled_mul hy, h]
  rw [ha]
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re] at hi
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_im, Complex.conj_re]
      ring
    · simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re]
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shearX (t : ℝ) (x : ℂ) : ℝ := x.re + t * x.im
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shear_inj (S : Finset ℂ) : ∃ t, Set.InjOn (shearX t) (S : Set ℂ) := by
  classical
  let f (p : ℂ × ℂ) := (p.2.re - p.1.re) / (p.1.im - p.2.im)
  obtain ⟨t, ht⟩ := ((S ×ˢ S).image f).exists_notMem
  refine ⟨t, fun a ha b hb he => ?_⟩
  unfold shearX at he
  by_cases hi : a.im = b.im
  · rw [hi] at he
    exact Complex.ext (by linarith) hi
  have hh : f (a, b) = t := by
    unfold f
    apply (div_eq_iff (sub_ne_zero.mpr hi)).mpr
    linarith
  exact (ht (Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, hh⟩)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def src (a : Label) : ℂ := planeIso.symm a.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Chart (S : Finset Label) where
  t : ℝ
  x : Label → ℝ
  y : ℝ → ℝ
  coord : ∀ a, x a = shearX t (src a)
  snd : ∀ a ∈ S, y (x a) = (src a).im
  inj : Set.InjOn x (S : Set Label)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Congruent.chart {S : Finset Label} (h : Congruent S) : Nonempty (Chart S) := by
  classical
  obtain ⟨t, ht⟩ := shear_inj (S.image src)
  let x := fun a => shearX t (src a)
  have hi : Set.InjOn x (S : Set Label) := by
    intro a ha b hb he
    have hz := ht (Finset.mem_image_of_mem src ha) (Finset.mem_image_of_mem src hb) he
    by_contra hn
    exact (h a ha b hb hn).1 (planeIso.symm.injective hz)
  have hy : ∀ z ∈ S.image x, ∃ a ∈ S, x a = z := fun _ hz => Finset.mem_image.mp hz
  choose! g hg he using hy
  refine ⟨⟨t, x, fun z => (src (g z)).im, fun _ => rfl, ?_, hi⟩⟩
  intro a ha
  have hz := Finset.mem_image_of_mem x ha
  have hh := hi (hg _ hz) ha (he _ hz)
  rw [hh]
namespace Chart
variable {S : Finset Label} (F : Chart S) {a b c d : Label}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def V : Finset ℝ := S.image F.x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def L : Finset Sweep.Line := Sweep.determined F.V F.y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def line (a b : Label) : Sweep.Line := Sweep.through F.y (F.x a, F.x b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def group (l : Sweep.Line) : Finset Label :=
  S.filter fun a => F.y (F.x a) = Sweep.value l (F.x a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_V : F.V.card = S.card := Finset.card_image_of_injOn F.inj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_group (l : Sweep.Line) : (F.group l).card = (Sweep.onLine F.V F.y l).card := by
  have hi : Set.InjOn F.x (↑(F.group l) : Set Label) :=
    fun _ ha _ hb he => F.inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he
  rw [← Finset.card_image_of_injOn hi]
  congr 1
  ext x
  simp only [group, V, Sweep.onLine, Finset.mem_filter, Finset.mem_image]
  grind
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rate_eq (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hm : Match a b) (hm' : Match c d) :
    (F.line a b).1 = (F.line c d).1 ↔ doubled (vec a.1 b.1) = doubled (vec c.1 d.1) := by
  have h₁ : F.x b - F.x a ≠ 0 := sub_ne_zero.mpr
    (fun h => hm.1 (congrArg Prod.fst (F.inj ha hb h.symm)))
  have h₂ : F.x d - F.x c ≠ 0 := sub_ne_zero.mpr
    (fun h => hm'.1 (congrArg Prod.fst (F.inj hc hd h.symm)))
  rw [doubled_eq_iff (vec_ne_zero hm.1) (vec_ne_zero hm'.1)]
  change (F.y (F.x a) - F.y (F.x b)) / (F.x b - F.x a) =
    (F.y (F.x c) - F.y (F.x d)) / (F.x d - F.x c) ↔ _
  rw [div_eq_div_iff h₁ h₂, F.snd a ha, F.snd b hb, F.snd c hc, F.snd d hd]
  simp only [F.coord, shearX, src, vec, Complex.sub_im, Complex.sub_re]
  constructor <;> intro h <;> linarith only [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem line_of_group {l : Sweep.Line} (ha : a ∈ F.group l) (hb : b ∈ F.group l) (hne : a ≠ b) :
    F.line a b = l := by
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
  have hx : F.x b ≠ F.x a := fun he => hne (F.inj ha hb he.symm)
  have h : Sweep.rate F.y (F.x a, F.x b) = l.1 := by
    unfold Sweep.rate
    apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
    rw [ha', hb']
    unfold Sweep.value
    ring
  unfold line Sweep.through
  rw [h, hb']
  apply Prod.ext
  · rfl
  · unfold Sweep.value; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_pair {l : Sweep.Line} (hl : l ∈ F.L) :
    ∃ a ∈ F.group l, ∃ b ∈ F.group l, a ≠ b := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨he, hd⟩ := Finset.mem_filter.mp he
  obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp he
  obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp he₁
  obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp he₂
  refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, b, Finset.mem_filter.mpr ⟨hb, ?_⟩, ?_⟩
  · rw [ha', Sweep.value_through, Sweep.height_left _ hd]
  · rw [hb', Sweep.value_through, Sweep.height_right]
  · intro h
    exact hd.ne (ha'.symm.trans ((congrArg F.x h).trans hb'))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rate_phase (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hm : Match a b) (hm' : Match c d) (hi : improper a b = improper c d) :
    (F.line a b).1 = (F.line c d).1 ↔ proper a b = proper c d := by
  rw [F.rate_eq ha hb hc hd hm hm']
  rw [hm.phase_src, hm'.phase_src] at hi
  constructor
  · intro he
    rw [he] at hi
    exact mul_right_cancel hi
  · intro he
    rw [he] at hi
    exact mul_left_cancel hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_proper (hs : Congruent S) {w : Circle} (hi : ConstantPhase S improper w)
    {l : Sweep.Line} (hl : l ∈ F.L) : ∃ z, ConstantPhase (F.group l) proper z := by
  obtain ⟨a, ha, b, hb, hab⟩ := F.exists_pair hl
  refine ⟨proper a b, fun c hc d hd hcd => ?_⟩
  have hsub : F.group l ⊆ S := Finset.filter_subset _ _
  have h₁ := hs c (hsub hc) d (hsub hd) hcd
  have h₂ := hs a (hsub ha) b (hsub hb) hab
  apply (F.rate_phase (hsub hc) (hsub hd) (hsub ha) (hsub hb) h₁ h₂
    ((hi c (hsub hc) d (hsub hd) hcd).trans (hi a (hsub ha) b (hsub hb) hab).symm)).mp
  rw [F.line_of_group hc hd hcd, F.line_of_group ha hb hab]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem groups_unique {l k : Sweep.Line} (ha : a ∈ F.group l) (hb : a ∈ F.group k)
    (h : l.1 = k.1) : l = k := by
  have hh := (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
  unfold Sweep.value at hh
  rw [h] at hh
  exact Prod.ext h (by linarith)
end Chart
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Link := Label × Label
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Touch (e : Link) (a : Label) : Prop := a = e.1 ∨ a = e.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Links (S : Finset Label) (E : Finset Link) : Prop where
  sub : E ⊆ S ×ˢ S
  ne : ∀ e ∈ E, e.1 ≠ e.2
  inj : ∀ e ∈ E, ∀ f ∈ E, ∀ a, Touch e a → Touch f a →
    proper e.1 e.2 = proper f.1 f.2 → e = f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Links.mono {S T : Finset Label} {E : Finset Link} (h : Links S E) (hsub : S ⊆ T) :
    Links T E :=
  ⟨h.sub.trans (Finset.product_subset_product hsub hsub), h.ne, h.inj⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Chart.select_links {S : Finset Label} (F : Chart S) (hs : Congruent S)
    {w : Circle} (hi : ConstantPhase S improper w) :
    ∃ E : Finset Link, Links S E ∧ E.card = F.L.card := by
  classical
  have h : ∀ l ∈ F.L, ∃ e : Link, e.1 ∈ F.group l ∧ e.2 ∈ F.group l ∧ e.1 ≠ e.2 := by
    intro l hl
    obtain ⟨a, ha, b, hb, hn⟩ := F.exists_pair hl
    exact ⟨(a, b), ha, hb, hn⟩
  choose! e h₁ h₂ hne using h
  have he : ∀ l ∈ F.L, F.line (e l).1 (e l).2 = l :=
    fun l hl => F.line_of_group (h₁ l hl) (h₂ l hl) (hne l hl)
  have hinj : Set.InjOn e (F.L : Set Sweep.Line) := by
    intro l hl k hk hh
    rw [← he l hl, ← he k hk, hh]
  have ha : ∀ l ∈ F.L, (e l).1 ∈ S := fun l hl => (Finset.mem_filter.mp (h₁ l hl)).1
  have hb : ∀ l ∈ F.L, (e l).2 ∈ S := fun l hl => (Finset.mem_filter.mp (h₂ l hl)).1
  have ht : ∀ l ∈ F.L, ∀ a, Touch (e l) a → a ∈ F.group l := by
    intro l hl a h
    rcases h with rfl | rfl
    · exact h₁ l hl
    · exact h₂ l hl
  refine ⟨F.L.image e, ⟨?_, ?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro u hu
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_product.mpr ⟨ha l hl, hb l hl⟩
  · intro u hu
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
    exact hne l hl
  · intro u hu v hv a ht₁ ht₂ hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    have hl' := hi _ (ha l hl) _ (hb l hl) (hne l hl)
    have hk' := hi _ (ha k hk) _ (hb k hk) (hne k hk)
    have hr := (F.rate_phase (ha l hl) (hb l hl) (ha k hk) (hb k hk)
      (hs _ (ha l hl) _ (hb l hl) (hne l hl)) (hs _ (ha k hk) _ (hb k hk) (hne k hk))
      (hl'.trans hk'.symm)).mpr hp
    rw [he l hl, he k hk] at hr
    exact congrArg e (F.groups_unique (ht l hl a ht₁) (ht k hk a ht₂) hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Congruent.beck {S : Finset Label} (hs : Congruent S) (hn : 2 ≤ S.card) :
    (∃ T ⊆ S, S.card ≤ 128 * T.card ∧ ∃ w, ConstantPhase T proper w) ∨
    (∃ E : Finset Link, Links S E ∧ S.card ^ 2 ≤ 67108864 * E.card) := by
  rcases hs.rigidity with hp | ⟨w, hw⟩
  · exact Or.inl ⟨S, by rfl, by omega, hp⟩
  obtain ⟨F⟩ := hs.chart
  have hb := Sweep.beck F.V F.y (by rwa [F.card_V])
  rw [F.card_V] at hb
  rcases hb with ⟨l, hl, hh⟩ | hb
  · rw [← F.card_group] at hh
    exact Or.inl ⟨F.group l, Finset.filter_subset _ _, hh, F.group_proper hs hw hl⟩
  · obtain ⟨E, he, he'⟩ := F.select_links hs hw
    exact Or.inr ⟨E, he, he'.symm ▸ hb⟩
end Diameter100
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.ne {a b : Label} (h : Match a b) : a ≠ b := fun he => h.1 (congrArg Prod.fst he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cross_links {S X Y : Finset Label} (hs : Congruent S) (hx : X ⊆ S) (hy : Y ⊆ S)
    {a : Label} (ha : a ∈ S) {w u : Circle} (hne : w ≠ u)
    (hw : ∀ b ∈ X, a ≠ b ∧ proper a b = w)
    (hu : ∀ b ∈ Y, a ≠ b ∧ proper a b = u) : Links S (X ×ˢ Y) := by
  have hd : ∀ b ∈ X, ∀ c ∈ Y, b ≠ c := by
    intro b hb c hc he
    exact hne ((hw b hb).2.symm.trans ((congrArg (proper a) he).trans (hu c hc).2))
  refine ⟨Finset.product_subset_product hx hy, ?_, ?_⟩
  · intro e he
    exact hd _ (Finset.mem_product.mp he).1 _ (Finset.mem_product.mp he).2
  rintro ⟨b, c⟩ hbc ⟨d, f⟩ hdf v hv hv' hh
  obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
  obtain ⟨hd', hf⟩ := Finset.mem_product.mp hdf
  change proper b c = proper d f at hh
  change v = b ∨ v = c at hv
  change v = d ∨ v = f at hv'
  rcases hv with hv | hv <;> rcases hv' with hv' | hv'
  · have he := hv.symm.trans hv'
    clear hv hv'
    subst d
    congr 1
    by_contra hn
    apply cross_distinct hs ha (hx hb) (hy hc) (hy hf) (hw b hb).1 (hu c hc).1
      (hu f hf).1 hn ((hu c hc).2.trans (hu f hf).2.symm) _ hh
    rwa [(hw b hb).2, (hu c hc).2]
  · exact (hd _ hb _ hf (hv.symm.trans hv')).elim
  · exact (hd _ hd' _ hc (hv'.symm.trans hv)).elim
  · have he := hv.symm.trans hv'
    clear hv hv'
    subst f
    congr 1
    by_contra hn
    have hm := hs b (hx hb) c (hy hc) (hd b hb c hc)
    have hm' := hs d (hx hd') c (hy hc) (hd d hd' c hc)
    rw [← hm.proper_swap, ← hm'.proper_swap] at hh
    apply cross_distinct hs ha (hy hc) (hx hb) (hx hd') (hu c hc).1 (hw b hb).1
      (hw d hd').1 hn ((hw b hb).2.trans (hw d hd').2.symm) _ hh
    rw [(hu c hc).2, (hw b hb).2]
    exact hne.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cluster (S : Finset Label) (z : Circle) (a : Label) (r : ℝ) :=
  diskLabels S (mark (rot z)) (mark (rot z) a) r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_cluster {S : Finset Label} {z : Circle} {a b : Label} {r : ℝ} :
    b ∈ cluster S z a r ↔ b ∈ S ∧ dist (mark (rot z) b) (mark (rot z) a) ≤ r :=
  Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cluster_subset {S : Finset Label} {z : Circle} {a b : Label} {r s t : ℝ}
    (ha : a ∈ cluster S z b r) (hst : s + r ≤ t) : cluster S z a s ⊆ cluster S z b t := by
  intro x hx
  obtain ⟨hx, hd⟩ := mem_cluster.mp hx
  exact mem_cluster.mpr ⟨hx, (dist_triangle _ _ _).trans ((add_le_add hd (mem_cluster.mp ha).2).trans hst)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Ready (S : Finset Label) (z : Circle) (E : Finset Link) : Prop :=
  Links S E ∧ ∀ e ∈ E, dist (mark (rot z) e.1) (mark (rot z) e.2) ≤ 1 / 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Links.ready {S T : Finset Label} {z : Circle} {E : Finset Link}
    (h : Links T E) (ht : T ⊆ S)
    (hd : ∀ a ∈ T, ∀ b ∈ T, dist (mark (rot z) a) (mark (rot z) b) ≤ 1 / 4) : Ready S z E :=
  ⟨h.mono ht, fun _ he => hd _ (Finset.mem_product.mp (h.sub he)).1 _
    (Finset.mem_product.mp (h.sub he)).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_groups {A : Finset Plane} (hs : Separated A) {z u w : Circle} (hne : u ≠ w)
    {a b : Label} (ha : a ∈ cluster (A ×ˢ A) z b 1) {h : ℕ}
    (hu : h ≤ (companions (A ×ˢ A) a u z (1 / 16)).card)
    (hw : h ≤ (companions (A ×ˢ A) a w z (1 / 16)).card) :
    ∃ E, Ready (cluster (A ×ˢ A) z b 2) z E ∧ h ^ 2 ≤ E.card := by
  let T := cluster (A ×ˢ A) z a (1 / 16)
  let X := fun v => companions (A ×ˢ A) a v z (1 / 16)
  have ht : a ∈ T := mem_cluster.mpr ⟨(mem_cluster.mp ha).1, by simp⟩
  have hnear : ∀ c ∈ T, ∀ d ∈ T, dist (mark (rot z) c) (mark (rot z) d) ≤ 1 / 4 := by
    intro c hc d hd
    have h₁ := (mem_cluster.mp hc).2
    have h₂ := (mem_cluster.mp hd).2
    rw [dist_comm] at h₂
    linarith [dist_triangle (mark (rot z) c) (mark (rot z) a) (mark (rot z) d)]
  have hg : Congruent T := congruent_of_marks hs (fun _ h => (mem_cluster.mp h).1)
    (fun c hc d hd => (hnear c hc d hd).trans_lt (by norm_num))
  have hsub (v : Circle) : X v ⊆ T := by
    intro c hc
    obtain ⟨hc, _, _, hd⟩ := mem_companions.mp hc
    exact mem_cluster.mpr ⟨hc, by rwa [dist_comm]⟩
  have hp (v : Circle) : ∀ c ∈ X v, a ≠ c ∧ proper a c = v := by
    intro c hc
    obtain ⟨_, hm, hp, _⟩ := mem_companions.mp hc
    exact ⟨hm.ne, hp⟩
  have he := cross_links hg (hsub u) (hsub w) ht hne (hp u) (hp w)
  refine ⟨X u ×ˢ X w, he.ready (cluster_subset ha (by norm_num)) hnear, ?_⟩
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul hu hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exceptions (S : Finset Label) (h : ℕ) (η : ℝ) (z : Circle) : Finset Label := by
  classical exact S.filter fun a => Exceptional S a h η z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_exceptions {S : Finset Label} {z : Circle} {a : Label} {h : ℕ} {η : ℝ} :
    a ∈ exceptions S h η z ↔ a ∈ S ∧ Exceptional S a h η z := by
  classical exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_exceptions {A : Finset Plane} (hs : Separated A) {h : ℕ} (hh : 0 < h)
    {η : ℝ} (hη : 0 < η) (hu : η ≤ 1 / 3) :
    angleMean.val (fun z => ((exceptions (A ×ˢ A) h η z).card : ℝ)) ≤
      135 * η * (A.card : ℝ) ^ 2 := by
  classical
  let S := A ×ˢ A
  let f := fun a => ind (Exceptional S a h η)
  have he : (fun z => ((exceptions (A ×ˢ A) h η z).card : ℝ)) =
      fun z => ∑ a ∈ S, f a z := by
    funext z
    exact (Finset.sum_boole (fun a => Exceptional S a h η z) S).symm
  rw [he, angleMean.sum S f (fun _ _ => ind_bnd _)]
  calc
    _ ≤ ∑ _a ∈ S, 135 * η := Finset.sum_le_sum fun _ ha => exceptional_bound hs ha hh hη hu
    _ = _ := by simp [S]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Success (S : Finset Label) (z : Circle) (b : Label) (h : ℕ) : Prop :=
  ∃ E, Ready (cluster S z b 2) z E ∧ h ^ 2 ≤ 67108864 * E.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem failed_piece {A : Finset Plane} (hs : Separated A) {z : Circle} {b : Label}
    {T : Finset Label} (hT : T ⊆ cluster (A ×ˢ A) z b 1)
    {η : ℝ} (hη : η ≤ 1 / 3)
    (hd : ∀ a ∈ T, ∀ c ∈ T, dist (mark (rot z) a) (mark (rot z) c) ≤ η / 16)
    {h : ℕ} (hh : 0 < h) (hbad : ¬Success (A ×ˢ A) z b h) :
    T.card ≤ 256 * h + 128 * (T ∩ exceptions (A ×ˢ A) h η z).card := by
  classical
  by_cases hbig : 256 * h ≤ T.card
  swap
  · omega
  have ht' : T ⊆ A ×ˢ A := fun _ ha => (mem_cluster.mp (hT ha)).1
  have hn := congruent_of_marks hs ht'
    (fun a ha c hc => (hd a ha c hc).trans_lt (by linarith : η / 16 < 1))
  rcases hn.beck (by omega) with ⟨F, hF, hf, w, hw⟩ | ⟨E, hE, he⟩
  · have hexc : F ⊆ T ∩ exceptions (A ×ˢ A) h η z := by
      intro a ha
      have hg (r : ℝ) (hr : η / 16 ≤ r) : h ≤ (companions (A ×ˢ A) a w z r).card := by
        have hl : F.erase a ⊆ companions (A ×ˢ A) a w z r := by
          intro c hc
          obtain ⟨hne, hc⟩ := Finset.mem_erase.mp hc
          exact mem_companions.mpr ⟨ht' (hF hc), hn a (hF ha) c (hF hc) hne.symm,
            hw a ha c hc hne.symm, (hd a (hF ha) c (hF hc)).trans hr⟩
        have hc := Finset.card_le_card hl
        have hcard := Finset.card_erase_add_one ha
        omega
      refine Finset.mem_inter.mpr ⟨hF ha, mem_exceptions.mpr
        ⟨ht' (hF ha), w, hg _ le_rfl, fun u hu => ?_⟩⟩
      by_contra! hgu
      obtain ⟨E, hE, he⟩ := two_groups hs hu (hT (hF ha)) hgu (hg _ (by linarith))
      exact hbad ⟨E, hE, by omega⟩
    have hcard := Finset.card_le_card hexc
    omega
  · have ht₂ : T ⊆ cluster (A ×ˢ A) z b 2 := by
      intro a ha
      obtain ⟨ha, hd⟩ := mem_cluster.mp (hT ha)
      exact mem_cluster.mpr ⟨ha, hd.trans (by norm_num)⟩
    have hready : Ready (cluster (A ×ˢ A) z b 2) z E :=
      hE.ready ht₂ (fun a ha c hc => (hd a ha c hc).trans (by linarith))
    exact (hbad ⟨E, hready, (Nat.pow_le_pow_left (by omega : h ≤ T.card) 2).trans he⟩).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_error {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S B : Finset α) (T : Finset β) (f : α → β) (k m : ℕ) (hf : ∀ a ∈ S, f a ∈ T)
    (hb : ∀ b ∈ T, (S.filter fun a => f a = b).card ≤
      k + m * ((S.filter fun a => f a = b) ∩ B).card) :
    S.card ≤ T.card * k + m * (S ∩ B).card := by
  have hm : ∀ a ∈ S ∩ B, f a ∈ T := fun a ha => hf a (Finset.mem_inter.mp ha).1
  have he (b : β) : (S.filter fun a => f a = b) ∩ B = (S ∩ B).filter (fun a => f a = b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  simp_rw [he] at hb
  rw [Finset.card_eq_sum_card_fiberwise hf, Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ b ∈ T, (k + m * ((S ∩ B).filter (fun a => f a = b)).card) := Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem failed_disk {A : Finset Plane} (hs : Separated A) {z : Circle} {b : Label}
    {t h : ℕ} (hh : 0 < h) {η : ℝ} (hp : 0 < η) (hu : η ≤ 1 / 3)
    (hb : b ∈ crowded (A ×ˢ A) (mark (rot z)) t)
    (ht : 4000000 * (h : ℝ) ≤ (t : ℝ) * η ^ 2) (hbad : ¬Success (A ×ˢ A) z b h) :
    t ≤ 256 * (cluster (A ×ˢ A) z b 1 ∩ exceptions (A ×ˢ A) h η z).card := by
  classical
  let S := cluster (A ×ˢ A) z b 1
  let B := exceptions (A ×ˢ A) h η z
  let r := 16 / η
  have hr : 1 ≤ r := (le_div_iff₀ hp).mpr (by linarith)
  have he : r * (η / 16) = 1 := by unfold r; field_simp
  let v := fun a => r • mark (rot z) a
  have hv (a c : Label) : dist (v a) (v c) = r * dist (mark (rot z) a) (mark (rot z) c) := by
    rw [show dist (v a) (v c) = _ from dist_smul₀ r _ _, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hl (a : Label) (ha : a ∈ S) : dist (v a) (v b) ≤ r := by
    rw [hv]
    exact mul_le_of_le_one_right (by linarith) (mem_cluster.mp ha).2
  let T := Finset.range (⌊4 * r⌋₊ + 1)
  let f := fun a => gridCell (v b) r (v a)
  have hf : ∀ a ∈ S, f a ∈ T ×ˢ T := fun a ha => gridCell_mem (hl a ha)
  have hc (u : ℕ × ℕ) (_ : u ∈ T ×ˢ T) :
      (S.filter fun a => f a = u).card ≤ 256 * h + 128 * ((S.filter fun a => f a = u) ∩ B).card := by
    apply failed_piece hs (Finset.filter_subset _ _) hu _ hh hbad
    intro a ha c hc
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hc, hc'⟩ := Finset.mem_filter.mp hc
    have hdist := gridCell_close (hl a ha) (hl c hc) (ha'.trans hc'.symm)
    rw [hv, ← he] at hdist
    exact le_of_mul_le_mul_left hdist.le (by linarith)
  have ht' : t ≤ S.card := (Finset.mem_filter.mp hb).2
  have hg := ht'.trans (fiber_error S B (T ×ˢ T) f (256 * h) 128 hf hc)
  rw [Finset.card_product, ← pow_two] at hg
  have hg' : (t : ℝ) ≤ (T.card : ℝ) ^ 2 * (256 * h) + 128 * (S ∩ B).card := by
    exact_mod_cast hg
  have hT : (T.card : ℝ) ≤ 5 * r := by
    simp only [T, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ 4 * r)]
  have hs' : (T.card : ℝ) ^ 2 * (256 * h) ≤ (t : ℝ) / 2 := by
    calc
      _ ≤ (5 * r) ^ 2 * (256 * (h : ℝ)) := by gcongr
      _ = (1638400 * (h : ℝ)) / η ^ 2 := by unfold r; ring
      _ ≤ (t : ℝ) / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have : (t : ℝ) ≤ 256 * (S ∩ B).card := by linarith
  exact_mod_cast this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Links.mem {S : Finset Label} {E : Finset Link} (h : Links S E)
    {e : Link} (he : e ∈ E) {a : Label} (ha : Touch e a) : a ∈ S := by
  rcases ha with rfl | rfl
  · exact (Finset.mem_product.mp (h.sub he)).1
  · exact (Finset.mem_product.mp (h.sub he)).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Network (S : Finset Label) (z : Circle) (H : ℝ) (E : Finset Link) : Prop :=
  Ready S z E ∧ ∀ e ∈ E, ∀ a, Touch e a → Regular S (mark (rot z)) H a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem glue_disks {S P : Finset Label} {z : Circle} {H : ℝ}
    (hd : Dispersed (mark (rot z)) 10 P) (hr : ∀ c ∈ P, Regular S (mark (rot z)) H c)
    (E : Label → Finset Link) (hE : ∀ c ∈ P, Ready (cluster S z c 2) z (E c)) :
    Network S z (9 * H) (P.biUnion E) ∧ (P.biUnion E).card = ∑ c ∈ P, (E c).card := by
  classical
  have hu : ∀ c ∈ P, ∀ d ∈ P, ∀ a, a ∈ cluster S z c 2 → a ∈ cluster S z d 2 → c = d := by
    intro c hc d hd' a ha ha'
    by_contra hn
    exact Finset.disjoint_left.mp (hd.disjoint (r := 2) (by norm_num) hc hd' hn) ha ha'
  have hlink : Links S (P.biUnion E) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.mp he
      exact ((hE c hc).1.mono (fun _ h => (mem_cluster.mp h).1)).sub he
    · intro e he
      obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.mp he
      exact (hE c hc).1.ne e he
    · intro e he f hf a ha ha' hh
      obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨d, hd', hf⟩ := Finset.mem_biUnion.mp hf
      have h := hu c hc d hd' a ((hE c hc).1.mem he ha) ((hE d hd').1.mem hf ha')
      subst d
      exact (hE c hc).1.inj e he f hf a ha ha' hh
  refine ⟨⟨⟨hlink, ?_⟩, ?_⟩, Finset.card_biUnion ?_⟩
  · intro e he
    obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.mp he
    exact (hE c hc).2 e he
  · intro e he a ha
    obtain ⟨c, hc, he⟩ := Finset.mem_biUnion.mp he
    exact (hr c hc).nearby (mem_cluster.mp ((hE c hc).1.mem he ha)).2
  · intro c hc d hd' hn
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hn (hu c hc d hd' e.1 ((hE c hc).1.mem he (Or.inl rfl))
      ((hE d hd').1.mem he' (Or.inl rfl)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disks_at_angle {A : Finset Plane} (hs : Separated A) {z : Circle} {P : Finset Label}
    {t u h : ℕ} (hP : Centers (A ×ˢ A) (mark (rot z)) t u P)
    (hh : 0 < h) {η : ℝ} (hp : 0 < η) (hu : η ≤ 1 / 3)
    (ht : 4000000 * (h : ℝ) ≤ (t : ℝ) * η ^ 2) :
    ∃ E, Network (A ×ˢ A) z (9 * (125 * u)) E ∧
      t * h ^ 2 * P.card ≤ t * 67108864 * E.card +
        h ^ 2 * 256 * (exceptions (A ×ˢ A) h η z).card := by
  classical
  let S := A ×ˢ A
  let B := exceptions S h η z
  let W := fun c => cluster S z c 1 ∩ B
  have hw : (∑ c ∈ P, (W c).card) ≤ B.card := by
    have hd : (P : Set Label).PairwiseDisjoint W := by
      intro a ha b hb hn
      exact (hP.2.1.disjoint (S := S) (r := 1) (by norm_num) ha hb hn).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hd]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨c, _, h⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp h).2
  have hed : ∀ c ∈ P, ∃ E, Ready (cluster S z c 2) z E ∧
      t * h ^ 2 ≤ t * 67108864 * E.card + h ^ 2 * 256 * (W c).card := by
    intro c hc
    by_cases he : Success S z c h
    · obtain ⟨E, hE, hk⟩ := he
      refine ⟨E, hE, ?_⟩
      calc
        _ ≤ t * (67108864 * E.card) := Nat.mul_le_mul_left _ hk
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.le_add_right _ _
    · have hf := failed_disk hs hh hp hu (hP.1 hc) ht he
      refine ⟨∅, ⟨⟨by simp, by simp, by simp⟩, by simp⟩, ?_⟩
      simpa only [Finset.card_empty, mul_zero, zero_mul, zero_add, mul_comm, mul_left_comm, mul_assoc]
        using Nat.mul_le_mul_left (h ^ 2) hf
  choose! E hE hcard using hed
  obtain ⟨hnet, hcount⟩ := glue_disks hP.2.1 hP.2.2.1 E hE
  refine ⟨P.biUnion E, hnet, ?_⟩
  rw [hcount]
  calc
    _ = ∑ _c ∈ P, t * h ^ 2 := by simp [mul_comm]
    _ ≤ ∑ c ∈ P, (t * 67108864 * (E c).card + h ^ 2 * 256 * (W c).card) :=
      Finset.sum_le_sum hcard
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_parameters {t ρ M : ℝ} (ht : 1 ≤ t) (hp : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hm : 10 ^ 33 ≤ M) (hl : M ^ 2 ≤ (162 * 2 ^ 20) * t * ρ ^ 20) :
    0 < ρ ∧ ∃ h : ℕ, 0 < h ∧ 4000000 * (h : ℝ) ≤ t * (ρ / 10 ^ 23) ^ 2 ∧
      t * ρ ^ 2 ≤ 10 ^ 53 * (h : ℝ) := by
  have hpow : ρ ^ 20 ≤ ρ ^ 2 := pow_le_pow_of_le_one hp hu (by norm_num)
  have hhi := hl.trans (mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ (162 * 2 ^ 20) * t))
  have hh : (10 ^ 33 : ℝ) ^ 2 ≤ M ^ 2 := by gcongr
  have hbig : 10 ^ 54 ≤ t * ρ ^ 2 := by linarith only [hh, hhi]
  have hρ : 0 < ρ := by
    rcases hp.eq_or_lt with rfl | h
    · norm_num at hbig
    · exact h
  let x := t * (ρ / 10 ^ 23) ^ 2 / 4000000
  have hx : 2 ≤ x := by unfold x; linarith only [hbig]
  have hfloor := Nat.floor_le (show 0 ≤ x by linarith)
  have hlt := Nat.lt_floor_add_one x
  refine ⟨hρ, ⌊x⌋₊, Nat.floor_pos.mpr (by linarith), ?_, ?_⟩
  · exact (by linarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 4000000)).mp hfloor])
  · have htwo : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith
    have he : x * (4 * 10 ^ 52) = t * ρ ^ 2 := by unfold x; ring
    linarith only [he, htwo, hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_lower_scalar {n t ρ h U W : ℝ} (ht : 0 < t) (hp : 0 < ρ)
    (hw : 0 ≤ W) (hb : t * ρ ^ 2 ≤ 10 ^ 53 * h)
    (hc : n ^ 2 * ρ ≤ 25000 * 4 ^ 20 * t * U)
    (he : t * h ^ 2 * U ≤ t * 67108864 * W + h ^ 2 * 256 * (135 * (ρ / 10 ^ 23) * n ^ 2)) :
    n ^ 2 * t * ρ ^ 5 ≤ 10 ^ 133 * W := by
  have hd : n ^ 2 * ρ * h ^ 2 ≤ 10 ^ 27 * t * W := by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg h), he, mul_nonneg ht.le hw]
  have hb' : (t * ρ ^ 2) ^ 2 ≤ (10 ^ 53 * h) ^ 2 := by gcongr
  apply le_of_mul_le_mul_left _ ht
  calc
    t * (n ^ 2 * t * ρ ^ 5) = (n ^ 2 * ρ) * (t * ρ ^ 2) ^ 2 := by ring
    _ ≤ (n ^ 2 * ρ) * (10 ^ 53 * h) ^ 2 := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = 10 ^ 106 * (n ^ 2 * ρ * h ^ 2) := by ring
    _ ≤ 10 ^ 106 * (10 ^ 27 * t * W) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = t * (10 ^ 133 * W) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def weight {α : Type*} (E : Circle → Finset α) : ℝ :=
  angleMean.val (fun z => ((E z).card : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def graphCap (t : ℕ) : ℝ := 9 * (125 * (4 ^ 20 * t : ℕ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Optimal.graph {A : Finset Plane} (hs : Separated A) {t : ℕ} (ht : Optimal A t)
    (hd : 10 ^ 33 ≤ density A) :
    ∃ E : Circle → Finset Link, (∀ z, Network (A ×ˢ A) z (graphCap t) (E z)) ∧
      (A.card : ℝ) ^ 2 * t * crowdProb A t ^ 5 ≤ 10 ^ 133 * weight E := by
  let S := A ×ˢ A
  let ρ := crowdProb A t
  let η := ρ / 10 ^ 23
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht.1
  obtain ⟨hp, hu⟩ := crowdProb_bounds A t
  obtain ⟨hl, h, hh, h₁, h₂⟩ := graph_parameters ht' hp hu hd ht.2.2.1
  have hη : 0 < η := div_pos hl (by positivity)
  have hη' : η ≤ 1 / 3 := by unfold η ρ; linarith
  obtain ⟨P, hP, hcount⟩ := ht.centers
  choose E hnet hg using fun z => disks_at_angle hs (hP z) hh hη hη' h₁
  refine ⟨E, hnet, ?_⟩
  let B := exceptions S h η
  have bP := Bnd.count (S := S) (fun z => (hP z).1.trans (Finset.filter_subset _ _))
  have bE := Bnd.count (S := S ×ˢ S) (fun z => (hnet z).1.1.sub)
  have bB : Bnd (fun z => ((B z).card : ℝ)) := Bnd.count (S := S)
    (fun _ _ hb => (mem_exceptions.mp hb).1)
  let a := (t : ℝ) * (h : ℝ) ^ 2
  let b := (t : ℝ) * 67108864
  let c := (h : ℝ) ^ 2 * 256
  have hreal : ∀ z, a * (P z).card ≤ b * (E z).card + c * (B z).card := by
    intro z
    unfold a b c B S
    exact_mod_cast hg z
  have hmean := angleMean.mono (bP.scale a) ((bE.scale b).add (bB.scale c)) hreal
  rw [angleMean.add (bE.scale b) (bB.scale c), angleMean.scale a bP, angleMean.scale b bE,
    angleMean.scale c bB] at hmean
  have hb := mean_exceptions hs hh hη hη'
  have he : a * weight P ≤ b * weight E + c * (135 * η * (A.card : ℝ) ^ 2) :=
    hmean.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by unfold c; positivity)))
  exact graph_lower_scalar (by linarith) hl
    (angleMean.lower bE (fun _ => Nat.cast_nonneg _)) h₂ hcount he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def incident (E : Finset Link) (a : Label) : Finset Link := by
  classical exact E.filter (fun e => Touch e a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_incident {E : Finset Link} {a : Label} {e : Link} :
    e ∈ incident E a ↔ e ∈ E ∧ Touch e a := by
  classical exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def other (e : Link) (a : Label) : Label := if a = e.1 then e.2 else e.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem other_spec {a : Label} {e : Link} (he : Touch e a) :
    e = (a, other e a) ∨ e = (other e a, a) := by
  by_cases hh : a = e.1
  · left
    simp [other, hh]
  · right
    rw [other, ite_eq_right hh, he.resolve_left hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ready.matches {A : Finset Plane} (hs : Separated A) {z : Circle} {E : Finset Link}
    (he : Ready (A ×ˢ A) z E) {e : Link} (hm : e ∈ E) : Match e.1 e.2 :=
  match_of_close hs (Finset.mem_product.mp (he.1.sub hm)).1 (Finset.mem_product.mp (he.1.sub hm)).2
    (he.1.ne e hm) ((he.2 e hm).trans_lt (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.proper_other {e : Link} (h : Match e.1 e.2) {a : Label} (ha : Touch e a) :
    proper e.1 e.2 = proper a (other e a) := by
  rcases ha with rfl | rfl
  · simp [other]
  · simpa only [other, ite_eq_right h.ne.symm] using h.proper_swap.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Network.degree {A : Finset Plane} (hs : Separated A) {z : Circle}
    {E : Finset Link} {H : ℝ} (h : Network (A ×ˢ A) z H E) (hH : 0 ≤ H) (a : Label) :
    ((incident E a).card : ℝ) ≤ H := by
  classical
  let T := incident E a
  rcases T.eq_empty_or_nonempty with hem | ⟨e, he⟩
  · change (T.card : ℝ) ≤ H
    simpa [hem] using hH
  let f := fun e => other e a
  have hi : Set.InjOn f (T : Set Link) := by
    intro i hi j hj hh
    obtain ⟨hi, hi'⟩ := mem_incident.mp hi
    obtain ⟨hj, hj'⟩ := mem_incident.mp hj
    apply h.1.1.inj i hi j hj a hi' hj'
    rw [(h.1.matches hs hi).proper_other hi', (h.1.matches hs hj).proper_other hj']
    exact congrArg (proper a) hh
  have hsub : T.image f ⊆ cluster (A ×ˢ A) z a 1 := by
    intro b hb
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hb
    obtain ⟨hi, hi'⟩ := mem_incident.mp hi
    have hd := (h.1.2 i hi).trans (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hc := Finset.mem_product.mp (h.1.1.sub hi)
    change other i a = b at heq
    rcases other_spec hi' with hq | hq <;> rw [heq] at hq <;> rw [hq] at hc hd
    · exact mem_cluster.mpr ⟨hc.2, by rwa [dist_comm]⟩
    · exact mem_cluster.mpr ⟨hc.1, hd⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi] at hh
  have hreg := h.2 e (mem_incident.mp he).1 a (mem_incident.mp he).2 1 le_rfl
  rw [one_pow, mul_one] at hreg
  exact (Nat.cast_le.mpr hh).trans hreg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GraphUpper : Prop :=
  ∃ (C : ℝ) (k : ℕ) (M₀ : ℝ), ∀ A : Finset Plane, Separated A → Maximal A →
    M₀ ≤ density A → ∀ t, Optimal A t → ∀ E : Circle → Finset Link,
    (∀ z, Network (A ×ˢ A) z (graphCap t) (E z)) →
    (A.card : ℝ) ^ 2 * t * crowdProb A t ^ 5 ≤ 10 ^ 133 * weight E →
    weight E ≤ (A.card : ℝ) ^ 2 * (C * density A * Real.log (100 + density A + t) ^ k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crowding_of_graph (h : GraphUpper) : CrowdingUpper := by
  obtain ⟨C, k, M₀, hb⟩ := h
  refine ⟨10 ^ 133 * C, k, max (10 ^ 33) M₀, fun A hs hm hd t ht => ?_⟩
  have hd' := (le_max_left _ _).trans hd
  obtain ⟨E, hE, hl⟩ := ht.graph hs hd'
  have hu := hb A hs hm ((le_max_right _ _).trans hd) t ht E hE hl
  have hn : 0 < (A.card : ℝ) := (lt_of_lt_of_le (by positivity) hd').trans_le (density_le_card A)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  calc
    _ ≤ 10 ^ 133 * weight E := by rwa [← mul_assoc]
    _ ≤ 10 ^ 133 * ((A.card : ℝ) ^ 2 * (C * density A * Real.log (100 + density A + t) ^ k)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_graph (h : GraphUpper) : Erdos100PublicTarget :=
  target_of_crowding_upper (crowding_of_graph h)
end Diameter100
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem counting_envelope {ι X : Type*} (μ : Avg X) (T : Finset ι)
    (p : ι → X → Prop) (v : X → ℝ) (hv : Bnd v)
    (hle : ∀ x, v x ≤ ∑ i ∈ T, ind (p i) x) (cost : ι → ℝ)
    (hc : ∀ i ∈ T, μ.val (ind (p i)) ≤ cost i) :
    μ.val v ≤ ∑ i ∈ T, cost i := by
  have h : ∀ i ∈ T, Bnd (ind (p i)) := fun _ _ => ind_bnd _
  exact ((μ.mono hv (Bnd.sum T _ h) hle).trans_eq (μ.sum T _ h)).trans (Finset.sum_le_sum hc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le_sum_ind {ι X : Type*} (W T : Finset ι) (p : ι → X → Prop) (x : X)
    (hsub : W ⊆ T) (h : ∀ i ∈ W, p i x) :
    (W.card : ℝ) ≤ ∑ i ∈ T, ind (p i) x := by
  calc
    _ = ∑ _i ∈ W, (1 : ℝ) := by simp
    _ = ∑ i ∈ W, ind (p i) x := Finset.sum_congr rfl (fun i hi => (ite_eq_left (h i hi)).symm)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (ind_bounds _ _).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_envelope {α ι : Type*} (E : Circle → Finset α) (T : Finset ι)
    (center : ι → Circle) (r : ι → ℝ) (hr : ∀ i ∈ T, 0 < r i)
    (h : ∀ z, ∃ f : α → ι, Set.InjOn f (↑(E z) : Set α) ∧
      ∀ a ∈ E z, f a ∈ T ∧ dist z (center (f a)) ≤ r (f a)) :
    weight E ≤ ∑ i ∈ T, 5 * r i := by
  classical
  have hb : Bnd (fun z => ((E z).card : ℝ)) := by
    refine ⟨T.card, fun z => ?_⟩
    obtain ⟨f, hf, hu⟩ := h z
    have hs : (E z).image f ⊆ T := Finset.image_subset_iff.mpr (fun _ ha => (hu _ ha).1)
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injOn hf] at hc
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr hc
  apply counting_envelope angleMean T (fun i z => dist z (center i) ≤ r i) _ hb _
    (fun i => 5 * r i) (fun i hi => arc_upper _ _ (hr i hi))
  intro z
  obtain ⟨f, hf, hu⟩ := h z
  rw [← Finset.card_image_of_injOn hf]
  apply card_le_sum_ind
  · exact Finset.image_subset_iff.mpr (fun _ ha => (hu _ ha).1)
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact (hu a ha).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def span (e : Link) : ℝ := dist e.1.1 e.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ready.arc_bound {A : Finset Plane} (hs : Separated A) {z : Circle} {E : Finset Link}
    (he : Ready (A ×ˢ A) z E) {e : Link} (hm : e ∈ E) {r : ℝ}
    (hr : 0 < r) (hl : r ≤ span e) : dist z (proper e.1 e.2) ≤ 1 / (4 * r) := by
  have hd := he.2 e hm
  rw [(he.matches hs hm).displacement] at hd
  have h := (mul_le_mul_of_nonneg_left hl (dist_nonneg (x := z) (y := proper e.1 e.2))).trans hd
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidence_weight {A : Finset Plane} (hs : Separated A)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (T : Finset (Label × Circle)) (r : ℝ) (hr : 0 < r)
    (hc : ∀ z, ∀ e ∈ E z, r ≤ span e ∧ ∃ a, Touch e a ∧ (a, proper e.1 e.2) ∈ T) :
    weight E ≤ (T.card : ℝ) * (5 / (4 * r)) := by
  classical
  have hh : ∀ z, ∃ f : Link → Label × Circle, Set.InjOn f (↑(E z) : Set Link) ∧
      ∀ e ∈ E z, f e ∈ T ∧ dist z (f e).2 ≤ 1 / (4 * r) := by
    intro z
    have hg : ∀ e ∈ E z, ∃ a, Touch e a ∧ (a, proper e.1 e.2) ∈ T :=
      fun e he => (hc z e he).2
    choose! a ha hb using hg
    refine ⟨fun e => (a e, proper e.1 e.2), ?_, ?_⟩
    · intro e he f hf h
      have h₁ : a e = a f := congrArg Prod.fst h
      exact (hE z).1.inj e he f hf (a e) (ha e he) (h₁ ▸ ha f hf) (congrArg Prod.snd h)
    · exact fun e he => ⟨hb e he, (hE z).arc_bound hs he hr (hc z e he).1⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div] using
    arc_envelope E T Prod.snd (fun _ => 1 / (4 * r)) (fun _ _ => by positivity) hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mark_lipschitz (z w : Circle) (a b : Label) :
    dist (mark (rot z) a) (mark (rot z) b) ≤
      dist (mark (rot w) a) (mark (rot w) b) + dist z w * dist a.1 b.1 := by
  have he : vec (mark (rot z) a) (mark (rot z) b) =
      vec (mark (rot w) a) (mark (rot w) b) + ((w : ℂ) - (z : ℂ)) * vec a.1 b.1 := by
    rw [mark_vec, mark_vec]
    ring
  rw [← norm_vec, he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_vec, norm_vec, ← circle_dist, dist_comm w z]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_overlap {ι : Type*} (S : Finset ι) (f : ι → Circle) (r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 < r i ∧ r i ≤ 1) (H : ℝ) (hH : 0 ≤ H)
    (hover : ∀ i ∈ S, ((S.filter (fun j => dist (f i) (f j) ≤ 2 * r j)).card : ℝ) ≤ H) :
    ∑ i ∈ S, r i ≤ 9 * H := by
  classical
  let g := fun i => arc (f i) (r i)
  have hg : ∀ i ∈ S, Bnd (g i) := fun _ _ => ind_bnd _
  have hb : ∀ z, ∑ i ∈ S, g i z ≤ H := by
    intro z
    let T := S.filter fun j => dist z (f j) ≤ r j
    have he : ∑ i ∈ S, g i z = (T.card : ℝ) := by
      unfold g arc ind
      exact Finset.sum_boole (R := ℝ) (fun i => dist z (f i) ≤ r i) S
    rw [he]
    rcases T.eq_empty_or_nonempty with he | hn
    · simpa [he] using hH
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image T r hn
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
    rw [dist_comm] at hd
    have hs : T ⊆ S.filter (fun j => dist (f i) (f j) ≤ 2 * r j) := by
      intro j hj
      have h := hmin j hj
      obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj, by linarith [dist_triangle (f i) z (f j)]⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (hover i hi)
  have he := angleMean.upper (Bnd.sum S g hg) hb
  rw [angleMean.sum S g hg] at he
  calc
    _ ≤ ∑ i ∈ S, 9 * angleMean.val (g i) :=
      Finset.sum_le_sum fun i hi => arc_lower _ _ (hr i hi).1 (hr i hi).2
    _ ≤ 9 * H := by rw [← Finset.mul_sum]; linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem far_partners (S J : Finset Label) (hsub : J ⊆ S) (a : Label) (s H : ℝ)
    (hs : 1 ≤ s) (hH : 0 ≤ H) (hl : ∀ b ∈ J, s ≤ dist b.1 a.1)
    (hw : ∀ b ∈ J, ∃ z : Circle, Regular S (mark (rot z)) H b ∧
      dist (mark (rot z) b) (mark (rot z) a) ≤ 4 * s) :
    ∑ b ∈ J, 1 / dist b.1 a.1 ≤ 900 * H * s := by
  classical
  choose! f hreg hnear using hw
  let r := fun b : Label => s / dist b.1 a.1
  have hpos (b : Label) (hb : b ∈ J) : 0 < dist b.1 a.1 := zero_lt_one.trans_le (hs.trans (hl b hb))
  have hr : ∀ b ∈ J, 0 < r b ∧ r b ≤ 1 := by
    intro b hb
    exact ⟨div_pos (by linarith) (hpos b hb), (div_le_one (hpos b hb)).mpr (hl b hb)⟩
  have hover : ∀ i ∈ J, ((J.filter (fun j => dist (f i) (f j) ≤ 2 * r j)).card : ℝ) ≤
      H * (10 * s) ^ 2 := by
    intro i hi
    have h : (J.filter fun j => dist (f i) (f j) ≤ 2 * r j) ⊆ cluster S (f i) i (10 * s) := by
      intro j hj
      obtain ⟨hj, hd⟩ := Finset.mem_filter.mp hj
      refine mem_cluster.mpr ⟨hsub hj, ?_⟩
      have he := mul_le_mul_of_nonneg_right hd (hpos j hj).le
      have he' : 2 * r j * dist j.1 a.1 = 2 * s := by
        unfold r
        rw [mul_assoc, div_mul_cancel₀ _ (hpos j hj).ne']
      rw [he'] at he
      have hu := hnear i hi
      rw [dist_comm] at hu
      linarith only [hu, he, hnear j hj, mark_lipschitz (f i) (f j) j a,
        dist_triangle (mark (rot (f i)) j) (mark (rot (f i)) a) (mark (rot (f i)) i)]
    exact (Nat.cast_le.mpr (Finset.card_le_card h)).trans (hreg i hi _ (by linarith))
  have hb := arc_overlap J f r hr _ (by positivity) hover
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
  rw [Finset.mul_sum]
  simp only [mul_one_div]
  exact hb.trans_eq (by ring)
end Diameter100
namespace Diameter100
namespace Nearest
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def direction (z x : Plane) : Plane := (dist x z)⁻¹ • (x - z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_direction {z x : Plane} (hx : x ≠ z) : ‖direction z x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← dist_eq_norm, inv_mul_cancel₀ (dist_ne_zero.mpr hx)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recover {z x : Plane} (hx : x ≠ z) : dist x z • direction z x = x - z := by
  rw [direction, smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hx), one_smul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem directions_far {z x y : Plane} (hx : x ≠ z) (hy : y ≠ z)
    (h₁ : dist x z ≤ dist x y) (h₂ : dist y z ≤ dist x y) :
    1 ≤ dist (direction z x) (direction z y) := by
  wlog hle : dist y z ≤ dist x z generalizing x y
  · rw [dist_comm]
    exact this hy hx (by rwa [dist_comm y x]) (by rwa [dist_comm y x]) (le_of_not_ge hle)
  have he : x - y = (dist x z - dist y z) • direction z x +
      dist y z • (direction z x - direction z y) := by
    rw [sub_smul, smul_sub, recover hx, recover hy]
    abel
  have h : dist x y ≤ (dist x z - dist y z) + dist y z * dist (direction z x) (direction z y) := by
    rw [dist_eq_norm, he]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg dist_nonneg, norm_direction hx, mul_one, ← dist_eq_norm]
  apply le_of_mul_le_mul_left _ (dist_pos.mpr hy)
  linarith only [h, h₁]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem overlap (S : Finset Plane) (z : Plane)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x z ≤ dist x y) : S.card ≤ 26 := by
  classical
  let T := S.erase z
  let f := fun x => gridCell 0 1 (direction z x)
  have he : ∀ x ∈ T, dist (direction z x) 0 ≤ 1 := by
    intro x hx
    rw [dist_zero_right, norm_direction (Finset.mem_erase.mp hx).1]
  have hi : Set.InjOn f (T : Set Plane) := by
    intro x hx y hy h
    by_contra hn
    have h₁ := gridCell_close (he x hx) (he y hy) h
    obtain ⟨hx, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hy, hy'⟩ := Finset.mem_erase.mp hy
    exact (not_le_of_gt h₁) (directions_far hx hy (hd x hx' y hy' hn)
      ((hd y hy' x hx' (Ne.symm hn)).trans_eq (dist_comm _ _)))
  have hs : T.image f ⊆ Finset.range 5 ×ˢ Finset.range 5 := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    have hh := gridCell_mem (he x hx)
    norm_num at hh
    simpa only [f, Finset.mem_product, Finset.mem_range] using hh
  have hb := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi, Finset.card_product, Finset.card_range] at hb
  have hc : S ⊆ insert z T := by
    intro x hx
    by_cases he : x = z
    · simp [he]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hx⟩)
  have hh := (Finset.card_le_card hc).trans (Finset.card_insert_le z T)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def population (A : Finset Plane) (x : Plane) (r : ℝ) : ℕ :=
  (diskLabels A id x r).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_population {ι : Type*} (S : Finset ι) (A : Finset Plane) (x : ι → Plane)
    (r : ι → ℝ) (hi : Set.InjOn x (S : Set ι))
    (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ dist (x i) (x j)) :
    ∑ i ∈ S, population A (x i) (r i) ≤ 26 * A.card := by
  classical
  have hh (z : Plane) : (S.filter fun i => dist z (x i) ≤ r i).card ≤ 26 := by
    let T := S.filter fun i => dist z (x i) ≤ r i
    have ht : T ⊆ S := Finset.filter_subset _ _
    have hinj : Set.InjOn x (T : Set ι) := fun _ ha _ hb h => hi (ht ha) (ht hb) h
    change T.card ≤ 26
    rw [← Finset.card_image_of_injOn hinj]
    apply overlap _ z
    intro a ha b hb hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rw [dist_comm (x i) z]
    exact (Finset.mem_filter.mp hi).2.trans (hr i (ht hi) j (ht hj) (fun he => hn (congrArg x he)))
  calc
    _ = ∑ i ∈ S, ∑ z ∈ A, if dist z (x i) ≤ r i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_boole (R := ℕ) _ A).symm
    _ = ∑ z ∈ A, ∑ i ∈ S, if dist z (x i) ≤ r i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _z ∈ A, 26 := by
      apply Finset.sum_le_sum
      intro z _
      simpa only [Finset.sum_boole, Nat.cast_id] using hh z
    _ = _ := by simp [mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def short (A : Finset Plane) (k : ℝ) : Finset (Plane × Plane) :=
  (A ×ˢ A).filter fun p => (population A p.1 (dist p.1 p.2) : ℝ) ≤ k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_card (A : Finset Plane) (k : ℝ) (hk : 0 ≤ k) :
    ((short A k).card : ℝ) ≤ A.card * k := by
  classical
  let T := short A k
  have ht : T ⊆ A ×ˢ A := Finset.filter_subset _ _
  apply card_le_of_fibers T A Prod.fst k (fun _ h => (Finset.mem_product.mp (ht h)).1)
  intro a _
  let S := T.filter (fun p => p.1 = a)
  change (S.card : ℝ) ≤ k
  rcases S.eq_empty_or_nonempty with he | hn
  · simpa [he] using hk
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S (fun e => dist a e.2) hn
  have hi : Set.InjOn Prod.snd (S : Set Label) := fun _ hp _ hq hh =>
    Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hh
  have hsub : S.image Prod.snd ⊆ diskLabels A id a (dist a b.2) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have he := ht (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp he).2, (dist_comm _ _).le.trans (hmax p hp)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi] at hc
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
  have hu := (Finset.mem_filter.mp hb).2
  rw [hb'] at hu
  exact (Nat.cast_le.mpr hc).trans hu
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def switch (e : Link) : Link := ((e.1.1, e.2.1), (e.1.2, e.2.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem switch_inj : Function.Injective switch :=
  (show Function.Involutive switch from fun _ => rfl).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def goodPairs (S : Finset Label) (A : Finset Plane) (k : ℝ) : Finset Link := by
  classical exact S.offDiag.filter fun e => switch e ∈ short A k ×ˢ short A k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_population {ι : Type*} (S : Finset ι) (b : ι → ℝ) (k : ℝ)
    (hk : 0 < k) (hb : ∀ i ∈ S, 0 ≤ b i) (ht : 2 * (∑ i ∈ S, b i) ≤ (S.card : ℝ) * k) :
    S.card ≤ 2 * (S.filter (fun i => b i ≤ k)).card := by
  let B := S.filter (fun i => ¬b i ≤ k)
  have he : (B.card : ℝ) * k ≤ ∑ i ∈ S, b i := by
    calc
      _ = ∑ _i ∈ B, k := by simp
      _ ≤ ∑ i ∈ B, b i := Finset.sum_le_sum (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hb i hi)
  have hle : 2 * (B.card : ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ hk
    linarith
  have hc : 2 * B.card ≤ S.card := by exact_mod_cast hle
  have hcard : (S.filter (fun i => b i ≤ k)).card + B.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plenty_pairs {S : Finset Label} (hs : Congruent S) (hsize : 2 ≤ S.card)
    {A : Finset Plane} (hA : S ⊆ A ×ˢ A) {k : ℝ} (hk : 0 < k)
    (hbudget : 104 * (A.card : ℝ) ≤ (S.card : ℝ) * k) :
    S.card ≤ 2 * (goodPairs S A k).card := by
  classical
  have h : ∀ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ c ∈ S, a ≠ c → dist a.1 b.1 ≤ dist a.1 c.1 := by
    intro a ha
    have hc := Finset.card_erase_add_one ha
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (S.erase a) (fun c => dist a.1 c.1)
      (Finset.card_pos.mp (by omega))
    exact ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1.symm,
      fun c hc hn => hmin c (Finset.mem_erase.mpr ⟨hn.symm, hc⟩)⟩
  choose! b hb hne hmin using h
  let r := fun a : Label => dist a.1 (b a).1
  let x := fun a : Label => population A a.1 (r a)
  let y := fun a : Label => population A a.2 (r a)
  have hx : Set.InjOn Prod.fst (S : Set Label) := by
    intro i hi j hj he
    by_contra hn
    exact (hs i hi j hj hn).1 he
  have hy : Set.InjOn Prod.snd (S : Set Label) := by
    intro i hi j hj he
    by_contra hn
    exact (hs i hi j hj hn).target_ne he
  have h₁ : ∑ a ∈ S, x a ≤ 26 * A.card := total_population S A Prod.fst r hx hmin
  have h₂ : ∑ a ∈ S, y a ≤ 26 * A.card :=
    total_population S A Prod.snd r hy (fun i hi j hj hn => (hmin i hi j hj hn).trans_eq (hs.dist_eq hi hj))
  let cost (a : Label) : ℝ := x a + y a
  let T := S.filter fun a => cost a ≤ k
  have ht : S.card ≤ 2 * T.card := by
    apply good_population S cost k hk (by intro a _; unfold cost; positivity)
    simp only [cost, Finset.sum_add_distrib, ← Nat.cast_sum]
    have h₁' : ((∑ a ∈ S, x a : ℕ) : ℝ) ≤ 26 * A.card := by exact_mod_cast h₁
    have h₂' : ((∑ a ∈ S, y a : ℕ) : ℝ) ≤ 26 * A.card := by exact_mod_cast h₂
    linarith
  let f := fun a : Label => (a, b a)
  have hsub : T.image f ⊆ goodPairs S A k := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    have hm := hs.dist_eq ha (hb a ha)
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp (hA ha)
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp (hA (hb a ha))
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb a ha, hne a ha⟩,
      Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, hb₁⟩,
        (le_add_of_nonneg_right (Nat.cast_nonneg (y a))).trans hc⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₂, hb₂⟩, ?_⟩
      change (population A a.2 (dist a.2 (b a).2) : ℝ) ≤ k
      rw [← hm]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg (x a))).trans hc
  have hi : Function.Injective f := fun _ _ hh => congrArg Prod.fst hh
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi] at hc
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_count {ι : Type*} (A : Finset Plane) (I : Finset ι) (S : ι → Finset Label)
    (hs : ∀ i ∈ I, Congruent (S i)) (ha : ∀ i ∈ I, S i ⊆ A ×ˢ A)
    (hu : ∀ i ∈ I, ∀ j ∈ I, ∀ e ∈ (S i).offDiag, e ∈ (S j).offDiag → i = j)
    (h : ℝ) (hh : 2 ≤ h) (hl : ∀ i ∈ I, h ≤ ((S i).card : ℝ)) :
    (I.card : ℝ) * h ^ 3 ≤ 21632 * (A.card : ℝ) ^ 4 := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hn : 0 < (A.card : ℝ) := by
    have hb : (S i).card ≤ A.card * A.card := by
      simpa only [Finset.card_product] using Finset.card_le_card (ha i hi)
    have hc := hl i hi
    by_contra! hx
    have he : A.card = 0 := by exact_mod_cast (le_antisymm hx (Nat.cast_nonneg _))
    simp [he] at hb
    simp [hb] at hc
    linarith
  let k := 104 * (A.card : ℝ) / h
  have hk : 0 < k := by unfold k; positivity
  have he : h * k = 104 * (A.card : ℝ) := by unfold k; field_simp
  let T := fun i => goodPairs (S i) A k
  have hcard (i : ι) (hi : i ∈ I) : h ≤ 2 * ((T i).card : ℝ) := by
    have hsize : 2 ≤ (S i).card := by exact_mod_cast hh.trans (hl i hi)
    have hbudget : 104 * (A.card : ℝ) ≤ (S i).card * k := by
      rw [← he]
      exact mul_le_mul_of_nonneg_right (hl i hi) hk.le
    have hb := plenty_pairs (hs i hi) hsize (ha i hi) hk hbudget
    apply (hl i hi).trans
    exact_mod_cast hb
  have hd : (I : Set ι).PairwiseDisjoint T := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hne (hu i hi j hj e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1)
  have hsub : (I.biUnion T).image switch ⊆ short A k ×ˢ short A k := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp ha).2
  have hb := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ switch_inj, Finset.card_biUnion hd,
    Finset.card_product, ← pow_two] at hb
  have hb' : (∑ i ∈ I, ((T i).card : ℝ)) ≤ ((short A k).card : ℝ) ^ 2 := by exact_mod_cast hb
  have hx : (I.card : ℝ) * h ≤ 2 * ((A.card : ℝ) * k) ^ 2 := by
    calc
      _ = ∑ _i ∈ I, h := by simp
      _ ≤ ∑ i ∈ I, 2 * ((T i).card : ℝ) := Finset.sum_le_sum hcard
      _ ≤ 2 * ((short A k).card : ℝ) ^ 2 := by rw [← Finset.mul_sum]; gcongr
      _ ≤ _ := by gcongr; exact short_card A k hk.le
  calc
    _ = ((I.card : ℝ) * h) * h ^ 2 := by ring
    _ ≤ 2 * ((A.card : ℝ) * k) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg h)
    _ = 2 * (A.card : ℝ) ^ 2 * (h * k) ^ 2 := by ring
    _ = _ := by rw [he]; ring
end Nearest
end Diameter100
namespace Diameter100
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Motion := Circle × ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def flip (rev : Bool) (x : ℂ) : ℂ := if rev then conj x else x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flip_sub (q : Bool) (x y : ℂ) : flip q (x - y) = flip q x - flip q y := by
  cases q <;> simp [flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_flip (q : Bool) (x : ℂ) : ‖flip q x‖ = ‖x‖ := by cases q <;> simp [flip]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def tgt (a : Label) : ℂ := planeIso.symm a.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Carries (q : Bool) (g : Motion) (a : Label) : Prop :=
  (g.1 : ℂ) * flip q (src a) + g.2 = tgt a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carried (S : Finset Label) (q : Bool) (g : Motion) : Finset Label := by
  classical exact S.filter (Carries q g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_carried {S : Finset Label} {q : Bool} {g : Motion} {a : Label} :
    a ∈ carried S q g ↔ a ∈ S ∧ Carries q g a := by
  classical exact Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Carries.difference {q : Bool} {g : Motion} {a b : Label}
    (ha : Carries q g a) (hb : Carries q g b) :
    (g.1 : ℂ) * flip q (vec a.1 b.1) = vec a.2 b.2 := by
  change (g.1 : ℂ) * flip q (src a - src b) = tgt a - tgt b
  rw [flip_sub, mul_sub, ← ha, ← hb]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Carries.matches {q : Bool} {g : Motion} {a b : Label}
    (ha : Carries q g a) (hb : Carries q g b) (hne : a ≠ b) : Match a b := by
  have hd : dist a.1 b.1 = dist a.2 b.2 := by
    rw [← norm_vec, ← norm_vec, ← ha.difference hb, norm_mul, Circle.norm_coe, one_mul, norm_flip]
  refine ⟨fun he => ?_, hd⟩
  rw [he, dist_self] at hd
  exact hne (Prod.ext he (dist_eq_zero.mp hd.symm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carried_congruent (S : Finset Label) (q : Bool) (g : Motion) :
    Congruent (carried S q g) :=
  fun _ ha _ hb hn => (mem_carried.mp ha).2.matches (mem_carried.mp hb).2 hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def atLabel (q : Bool) (w : Circle) (a : Label) : Motion :=
  (w, tgt a - (w : ℂ) * flip q (src a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def motion (q : Bool) (a b : Label) : Motion :=
  atLabel q (phase (flip q (vec a.1 b.1)) (vec a.2 b.2)) a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atLabel_carries (q : Bool) (w : Circle) (a : Label) : Carries q (atLabel q w a) a := by
  unfold Carries atLabel
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Carries.atLabel {q : Bool} {g : Motion} {a : Label} (h : Carries q g a) :
    Diameter100.atLabel q g.1 a = g := by
  apply Prod.ext
  · rfl
  · change tgt a - _ = g.2
    rw [← h]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flip_ne_zero {x : ℂ} (q : Bool) (hx : x ≠ 0) : flip q x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_flip]
  exact norm_ne_zero_iff.mpr hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Carries.motion {q : Bool} {g : Motion} {a b : Label}
    (ha : Carries q g a) (hb : Carries q g b) (hn : a ≠ b) :
    Diameter100.motion q a b = g := by
  have he := phase_eq (flip_ne_zero q (vec_ne_zero (ha.matches hb hn).1)) (ha.difference hb)
  rw [Diameter100.motion, he, ha.atLabel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Match.carried_by {a b : Label} (h : Match a b) (q : Bool) :
    Carries q (motion q a b) a ∧ Carries q (motion q a b) b := by
  let w := phase (flip q (vec a.1 b.1)) (vec a.2 b.2)
  have hm : (w : ℂ) * flip q (vec a.1 b.1) = vec a.2 b.2 :=
    phase_mul (flip_ne_zero q (vec_ne_zero h.1)) (by rw [norm_flip, norm_vec, norm_vec, h.2])
  change (w : ℂ) * flip q (src a - src b) = tgt a - tgt b at hm
  rw [flip_sub, mul_sub] at hm
  refine ⟨atLabel_carries q w a, ?_⟩
  change (w : ℂ) * flip q (src b) + (tgt a - (w : ℂ) * flip q (src a)) = tgt b
  linear_combination -hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carried_unique {S : Finset Label} {q : Bool} {g g' : Motion} {e : Link}
    (he : e ∈ (carried S q g).offDiag) (he' : e ∈ (carried S q g').offDiag) : g = g' := by
  obtain ⟨h₁, h₂, hn⟩ := Finset.mem_offDiag.mp he
  obtain ⟨h₃, h₄, _⟩ := Finset.mem_offDiag.mp he'
  exact ((mem_carried.mp h₁).2.motion (mem_carried.mp h₂).2 hn).symm.trans
    ((mem_carried.mp h₃).2.motion (mem_carried.mp h₄).2 hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_motions (A : Finset Plane) (q : Bool) (I : Finset Motion)
    (h : ℝ) (hh : 2 ≤ h) (hl : ∀ g ∈ I, h ≤ ((carried (A ×ˢ A) q g).card : ℝ)) :
    (I.card : ℝ) * h ^ 3 ≤ 21632 * (A.card : ℝ) ^ 4 :=
  Nearest.rich_count A I (carried (A ×ˢ A) q) (fun g _ => carried_congruent _ _ g)
    (fun _ _ _ ha => (mem_carried.mp ha).1) (fun _ _ _ _ _ he he' => carried_unique he he') h hh hl
end Diameter100
namespace Diameter100
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def motionList (S : Finset Label) (q : Bool) (h : ℝ) : Finset Motion := by
  classical
  exact (S.offDiag.image fun e => motion q e.1 e.2).filter
    (fun g => h ≤ ((carried S q g).card : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_motionList {S : Finset Label} {q : Bool} {g : Motion} {h : ℝ} (hh : 2 ≤ h) :
    g ∈ motionList S q h ↔ h ≤ ((carried S q g).card : ℝ) := by
  classical
  constructor
  · intro he
    exact (Finset.mem_filter.mp he).2
  · intro he
    have hc : 2 ≤ (carried S q g).card := by exact_mod_cast hh.trans he
    obtain ⟨a, ha, b, hb, hn⟩ := Finset.one_lt_card.mp hc
    obtain ⟨ha, h₁⟩ := mem_carried.mp ha
    obtain ⟨hb, h₂⟩ := mem_carried.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hn⟩, h₁.motion h₂ hn⟩, he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carried_mono {S T : Finset Label} (h : S ⊆ T) (q : Bool) (g : Motion) :
    carried S q g ⊆ carried T q g := fun _ ha =>
  mem_carried.mpr ⟨h (mem_carried.mp ha).1, (mem_carried.mp ha).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem motionList_bound {S : Finset Label} {A : Finset Plane} (hS : S ⊆ A ×ˢ A)
    (q : Bool) {h : ℝ} (hh : 2 ≤ h) :
    ((motionList S q h).card : ℝ) * h ^ 3 ≤ 21632 * (A.card : ℝ) ^ 4 :=
  rich_motions A q _ h hh (fun g hg => ((mem_motionList hh).mp hg).trans
    (Nat.cast_le.mpr (Finset.card_le_card (carried_mono hS q g))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carried_card {X Y : Finset Plane} {S : Finset Label} (hS : S ⊆ X ×ˢ Y)
    (q : Bool) (g : Motion) : (carried S q g).card ≤ min X.card Y.card := by
  classical
  let T := carried S q g
  have ht : T ⊆ X ×ˢ Y := fun _ ha => hS (mem_carried.mp ha).1
  have hs := carried_congruent S q g
  have hx : Set.InjOn Prod.fst (T : Set Label) := by
    intro a ha b hb he
    by_contra hn
    exact (hs a ha b hb hn).1 he
  have hy : Set.InjOn Prod.snd (T : Set Label) := by
    intro a ha b hb he
    by_contra hn
    exact (hs a ha b hb hn).target_ne he
  change T.card ≤ _
  apply le_min
  · rw [← Finset.card_image_of_injOn hx]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr (fun _ ha => (Finset.mem_product.mp (ht ha)).1))
  · rw [← Finset.card_image_of_injOn hy]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr (fun _ ha => (Finset.mem_product.mp (ht ha)).2))
end Diameter100

