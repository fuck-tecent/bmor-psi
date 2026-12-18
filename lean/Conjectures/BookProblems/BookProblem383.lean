import Mathlib

/- Statement adapted from The Formal Conjectures Authors,
   FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean,
   OpenProblemsInTopologyII.Chapter17.problem_383 (Apache-2.0).
   This proof gives a space with a continuous selection through
   cardinality two but none through cardinality three.

   There are three vertices at each real number. Between any two
   distinct real numbers put three isolated edges, matching the two
   triples by a cyclic shift. A basic neighborhood of a vertex is its
   star of sufficiently short incident edges and the vertex itself.
   Degenerate edges represent vertices. At a common endpoint compare
   phases by the cyclic tournament; at two common endpoints these
   comparisons agree. Otherwise compare left endpoints.

   A continuous choice on triples would choose a fixed phase on the
   three edges incident to a given real number and a sufficiently
   close partner. Encode this phase and a rational neighborhood.
   Two different reals with the same code force a single edge to have
   the same phase at both endpoints, contrary to the shift.
-/


open Set Topology
namespace Triad383

structure D where
  a : ℝ
  b : ℝ
  hab : a ≤ b
  i : Fin 3

theorem D.equal {d e : D} (a : d.a = e.a) (b : d.b = e.b) (i : d.i = e.i) : d = e := by
  cases d; cases e
  simp_all

def P (x : ℝ) (i : Fin 3) : D := ⟨x,x,le_rfl,i⟩
def width (d : D) := d.b - d.a
def touch (d : D) (x : ℝ) : Prop := d.a = x ∨ d.b = x
noncomputable def color (d : D) (x : ℝ) : Fin 3 := if d.a = x then d.i else d.i + 1
def star (x : ℝ) (i : Fin 3) (r : ℝ) : Set D :=
  {d | touch d x ∧ color d x = i ∧ width d < r}

theorem center {x : ℝ} {i : Fin 3} {r : ℝ} (hr : 0 < r) : P x i ∈ star x i r := by
  exact ⟨Or.inl rfl,by simp [P,color],by simpa [P,width] using hr⟩

theorem central {x y : ℝ} {i j : Fin 3} {r : ℝ} (h : P y j ∈ star x i r) :
    y = x ∧ j = i := by
  have e : y = x := h.1.elim id id
  subst y
  exact ⟨rfl,by simpa [P,color] using h.2.1⟩

theorem star_mono {x : ℝ} {i : Fin 3} {r s : ℝ} (h : r ≤ s) : star x i r ⊆ star x i s :=
  fun _ he => ⟨he.1,he.2.1,he.2.2.trans_le h⟩

def starOpen (S : Set D) : Prop :=
  ∀ x i, P x i ∈ S → ∃ r > 0, star x i r ⊆ S

instance top : TopologicalSpace D where
  IsOpen := starOpen
  isOpen_univ := fun _ _ _ => ⟨1,by norm_num,subset_univ _⟩
  isOpen_inter S T h k := by
    intro x i hm
    obtain ⟨r,hr,hr'⟩ := h x i hm.1
    obtain ⟨s,hs,hs'⟩ := k x i hm.2
    exact ⟨min r s,lt_min hr hs,subset_inter ((star_mono (min_le_left _ _)).trans hr')
      ((star_mono (min_le_right _ _)).trans hs')⟩
  isOpen_sUnion S h := by
    intro x i hm
    obtain ⟨T,ht,hm⟩ := mem_sUnion.mp hm
    obtain ⟨r,hr,hr'⟩ := h T ht x i hm
    exact ⟨r,hr,hr'.trans (subset_sUnion_of_mem ht)⟩

theorem open_star {x : ℝ} {i : Fin 3} {r : ℝ} (hr : 0 < r) : IsOpen (star x i r) := by
  change starOpen _
  intro y j h
  obtain ⟨rfl,rfl⟩ := central h
  exact ⟨r,hr,Subset.rfl⟩

theorem isolated {d : D} (h : 0 < width d) : IsOpen ({d} : Set D) := by
  change starOpen _
  rintro x i (rfl : P x i = d)
  simp [width,P] at h

theorem pt_or_edge (d : D) : (∃ x i, d = P x i) ∨ 0 < width d := by
  rcases d.hab.eq_or_lt with he | he
  · exact Or.inl ⟨d.a,d.i,D.equal rfl he.symm rfl⟩
  · exact Or.inr (sub_pos.mpr he)

instance infD : Infinite D := Infinite.of_injective (fun x => P x 0) (fun _ _ h => congrArg D.a h)

theorem touch_bound {d : D} {x : ℝ} (ht : touch d x) : d.a ≤ x ∧ x ≤ d.b := by
  rcases ht with rfl | rfl
  · exact ⟨le_rfl,d.hab⟩
  · exact ⟨d.hab,le_rfl⟩

theorem bounds {d : D} {x : ℝ} {i : Fin 3} {r : ℝ} (h : d ∈ star x i r) :
    x - r < d.a ∧ d.b < x + r := by
  obtain ⟨ha,hb⟩ := touch_bound h.1
  have hw := h.2.2
  unfold width at hw
  constructor <;> linarith

end Triad383


open Set Topology
namespace Triad383

def rank (d e : D) : Prop :=
  width d < width e ∨ (width d = width e ∧ d.a < e.a)

def beats (d e : D) (x : ℝ) : Prop :=
  color d x + 1 = color e x ∨ (color d x = color e x ∧ rank d e)

def share (d e : D) : Prop := ∃ x, touch d x ∧ touch e x

def win (d e : D) : Prop :=
  (∃ x, touch d x ∧ touch e x ∧ beats d e x) ∨ (¬share d e ∧ d.a < e.a)

theorem two_touches {d : D} {x y : ℝ} (h : x < y) (hx : touch d x) (hy : touch d y) :
    d.a = x ∧ d.b = y := by
  have hb := d.hab
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> constructor <;> linarith

theorem same_bounds {d e : D} {x y : ℝ} (h : x ≠ y)
    (hx : touch d x) (hx' : touch e x) (hy : touch d y) (hy' : touch e y) :
    d.a = e.a ∧ d.b = e.b := by
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨a,b⟩ := two_touches h hx hy
    obtain ⟨a',b'⟩ := two_touches h hx' hy'
    exact ⟨a.trans a'.symm,b.trans b'.symm⟩
  · obtain ⟨a,b⟩ := two_touches h hy hx
    obtain ⟨a',b'⟩ := two_touches h hy' hx'
    exact ⟨a.trans a'.symm,b.trans b'.symm⟩

theorem beats_same {d e : D} (h : d.a = e.a) (x : ℝ) :
    beats d e x ↔ d.i + 1 = e.i ∨ d.i = e.i ∧ rank d e := by
  by_cases he : e.a = x
  · simp [beats,color,h,he]
  · simp [beats,color,h,he]

theorem asym_at {d e : D} {x : ℝ} (h : beats d e x) (k : beats e d x) : False := by
  have cycle : ∀ i j : Fin 3, i+1 = j → ¬ (j+1 = i ∨ j = i) := by decide
  rcases h with h|⟨h,h'⟩ <;> rcases k with k|⟨k,k'⟩
  · exact cycle _ _ h (Or.inl k)
  · exact cycle _ _ h (Or.inr k)
  · exact cycle _ _ k (Or.inr h)
  · rcases h' with h'|⟨h',h''⟩ <;> rcases k' with k'|⟨k',k''⟩ <;> linarith

theorem win_asym {d e : D} (h : win d e) (k : win e d) : False := by
  rcases h with ⟨x,hx,hx',hb⟩ | ⟨hs,hl⟩ <;>
    rcases k with ⟨y,hy',hy,hb'⟩ | ⟨ht,hl'⟩
  · by_cases he : x = y
    · subst y
      exact asym_at hb hb'
    obtain ⟨ha,_⟩ := same_bounds he hx hx' hy hy'
    exact asym_at hb ((beats_same ha.symm x).mpr ((beats_same ha.symm y).mp hb'))
  · exact ht ⟨x,hx',hx⟩
  · exact hs ⟨y,hy,hy'⟩
  · exact hl.not_gt hl'

theorem win_total {d e : D} (h : d ≠ e) : win d e ∨ win e d := by
  by_cases hs : share d e
  · obtain ⟨x,hx,hx'⟩ := hs
    have phase : ∀ i j : Fin 3, i + 1 = j ∨ j + 1 = i ∨ i = j := by decide
    rcases phase (color d x) (color e x) with hp|hp|hp
    · exact Or.inl (Or.inl ⟨x,hx,hx',Or.inl hp⟩)
    · exact Or.inr (Or.inl ⟨x,hx',hx,Or.inl hp⟩)
    have hwin : rank d e ∨ rank e d := by
      rcases lt_trichotomy (width d) (width e) with hw|hw|hw
      · exact Or.inl (Or.inl hw)
      · rcases lt_trichotomy d.a e.a with ha|ha|ha
        · exact Or.inl (Or.inr ⟨hw,ha⟩)
        · have hdb : d.b = e.b := by unfold width at hw; linarith
          have hi : d.i = e.i := by
            by_cases he : e.a = x
            · simpa [color,ha,he] using hp
            · simpa [color,ha,he] using hp
          exact (h (D.equal ha hdb hi)).elim
        · exact Or.inr (Or.inr ⟨hw.symm,ha⟩)
      · exact Or.inr (Or.inl hw)
    rcases hwin with hr|hr
    · exact Or.inl (Or.inl ⟨x,hx,hx',Or.inr ⟨hp,hr⟩⟩)
    · exact Or.inr (Or.inl ⟨x,hx',hx,Or.inr ⟨hp.symm,hr⟩⟩)
  have hn : d.a ≠ e.a := fun he => hs ⟨e.a,Or.inl he,Or.inl rfl⟩
  rcases lt_or_gt_of_ne hn with h'|h'
  · exact Or.inl (Or.inr ⟨hs,h'⟩)
  · exact Or.inr (Or.inr ⟨fun ⟨x,hx,hx'⟩ => hs ⟨x,hx',hx⟩,h'⟩)

end Triad383


open Set Topology Filter
namespace Triad383

theorem continuous_left : Continuous D.a := by
  apply continuous_def.mpr
  intro U ho
  change starOpen _
  intro x i hp
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hp
  refine ⟨r,hr,?_⟩
  intro d hd
  apply hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  have h := (bounds hd).1
  have h' := (touch_bound hd.1).1
  constructor <;> linarith

theorem continuous_right : Continuous D.b := by
  apply continuous_def.mpr
  intro U ho
  change starOpen _
  intro x i hp
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hp
  refine ⟨r,hr,?_⟩
  intro d hd
  apply hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  have h := (bounds hd).2
  have h' := (touch_bound hd.1).2
  constructor <;> linarith

theorem fixed_color {d : D} {x : ℝ} (h : touch d x) :
    ∀ᶠ e in 𝓝 d, touch e x ∧ color e x = color d x := by
  rcases pt_or_edge d with ⟨y,j,rfl⟩ | hw
  · have hxy : y = x := h.elim id id
    subst y
    filter_upwards [(open_star (show (0:ℝ) < 1 by simp)).mem_nhds (center (i := j) (x := x) (by simp))]
      with e he
    exact ⟨he.1,he.2.1.trans (by simp [color,P])⟩
  · filter_upwards [(isolated hw).mem_nhds (mem_singleton d)] with e he
    rw [mem_singleton_iff.mp he]
    exact ⟨h,rfl⟩

theorem near_rank {d e : D} {x : ℝ} (hx : touch d x) (hx' : touch e x) (h : rank d e) : ∀ᶠ z : D × D in 𝓝 (d,e), rank z.1 z.2 := by
  rcases h with h | ⟨hw,ha⟩
  · have hc : Continuous width := continuous_right.sub continuous_left
    filter_upwards [(isOpen_lt (hc.comp continuous_fst) (hc.comp continuous_snd)).mem_nhds
      (x := (d,e)) h] with z hz
    exact Or.inl hz
  · by_cases hd : 0 < width d
    · have he : 0 < width e := hw ▸ hd
      filter_upwards [((isolated hd).prod (isolated he)).mem_nhds
        (x := (d,e)) ⟨rfl,rfl⟩] with z hz
      rw [show z.1 = d from hz.1,show z.2 = e from hz.2]
      exact Or.inr ⟨hw,ha⟩
    have hdead : False := by
      unfold width at hd hw
      obtain ⟨h1,h2⟩ := touch_bound hx
      obtain ⟨h3,h4⟩ := touch_bound hx'
      linarith [d.hab,e.hab]
    exact hdead.elim

theorem near_win {d e : D} (h : win d e) : ∀ᶠ z : D × D in 𝓝 (d,e), win z.1 z.2 := by
  rcases h with ⟨x,hx,hx',h⟩ | ⟨hs,hl⟩
  · have h1 : ∀ᶠ z : D × D in 𝓝 (d,e), touch z.1 x ∧ color z.1 x = color d x :=
      (continuousAt_fst.tendsto).eventually (fixed_color hx)
    have h2 : ∀ᶠ z : D × D in 𝓝 (d,e), touch z.2 x ∧ color z.2 x = color e x :=
      (continuousAt_snd.tendsto).eventually (fixed_color hx')
    rcases h with h|⟨h,h'⟩
    · filter_upwards [h1,h2] with z hz hz'
      exact Or.inl ⟨x,hz.1,hz'.1,Or.inl (by rw [hz.2,hz'.2,h])⟩
    · filter_upwards [h1,h2,near_rank hx hx' h'] with z hz hz' hr
      exact Or.inl ⟨x,hz.1,hz'.1,Or.inr ⟨by rw [hz.2,hz'.2,h],hr⟩⟩
  · have h1 := continuous_left.comp (continuous_fst : Continuous (@Prod.fst D D))
    have h2 := continuous_left.comp (continuous_snd : Continuous (@Prod.snd D D))
    have h3 := continuous_right.comp (continuous_fst : Continuous (@Prod.fst D D))
    have h4 := continuous_right.comp (continuous_snd : Continuous (@Prod.snd D D))
    have hne : IsOpen {z : D × D | z.1.a < z.2.a ∧ z.1.a ≠ z.2.b ∧
        z.1.b ≠ z.2.a ∧ z.1.b ≠ z.2.b} :=
      (isOpen_lt h1 h2).inter ((isClosed_eq h1 h4).isOpen_compl.inter
        ((isClosed_eq h3 h2).isOpen_compl.inter (isClosed_eq h3 h4).isOpen_compl))
    have hab : d.a ≠ e.b := fun he => hs ⟨e.b,Or.inl he,Or.inr rfl⟩
    have hba : d.b ≠ e.a := fun he => hs ⟨e.a,Or.inr he,Or.inl rfl⟩
    have hbb : d.b ≠ e.b := fun he => hs ⟨e.b,Or.inr he,Or.inr rfl⟩
    filter_upwards [hne.mem_nhds (x := (d,e)) ⟨hl,hab,hba,hbb⟩] with z hz
    refine Or.inr ⟨?_,hz.1⟩
    rintro ⟨x,hx | hx,hx' | hx'⟩
    · exact hz.1.ne (hx.trans hx'.symm)
    · exact hz.2.1 (hx.trans hx'.symm)
    · exact hz.2.2.1 (hx.trans hx'.symm)
    · exact hz.2.2.2 (hx.trans hx'.symm)

theorem rect {d e : D} (h : win d e) :
    ∃ U V : Set D, IsOpen U ∧ IsOpen V ∧ d ∈ U ∧ e ∈ V ∧ ∀ a ∈ U, ∀ b ∈ V, win a b := by
  have hw := near_win h
  rw [Filter.Eventually,nhds_prod_eq] at hw
  obtain ⟨U,hU,V,hV,hsub⟩ := Filter.mem_prod_iff.mp hw
  obtain ⟨U',hu,ho,hd⟩ := mem_nhds_iff.mp hU
  obtain ⟨V',hv,ho',he⟩ := mem_nhds_iff.mp hV
  exact ⟨U',V',ho,ho',hd,he,fun a ha b hb => hsub (show (a,b) ∈ U ×ˢ V from ⟨hu ha,hv hb⟩)⟩

theorem sep_win {d e : D} (h : win d e) :
    ∃ U V : Set D, IsOpen U ∧ IsOpen V ∧ d ∈ U ∧ e ∈ V ∧ Disjoint U V := by
  obtain ⟨U,V,ho,ho',hd,he,h'⟩ := rect h
  exact ⟨U,V,ho,ho',hd,he,disjoint_left.mpr fun a ha hb =>
    win_asym (h' a ha a hb) (h' a ha a hb)⟩

instance hausdorff : T2Space D := by
  constructor
  intro d e h
  rcases win_total h with h|h
  · exact sep_win h
  · obtain ⟨U,V,ho,ho',hd,he,h'⟩ := sep_win h
    exact ⟨V,U,ho',ho,he,hd,h'.symm⟩

end Triad383


open Set Topology Filter
namespace Triad383

def pairs : Set (Set D) := {s | s.Nonempty ∧ s.encard ≤ (↑(2:ℕ) : ℕ∞)}

theorem pair_form {s : Set D} (hs : s ∈ pairs) :
    (∃ x, s = {x}) ∨ ∃ x y, win x y ∧ s = {x,y} := by
  obtain ⟨n,hn,hb⟩ := ENat.le_natCast_iff.mp hs.2
  have hne := encard_pos.mpr hs.1
  rw [hn] at hne
  have hnp : 0 < n := by exact_mod_cast hne
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · exact Or.inl (encard_eq_one.mp (by simpa using hn))
  obtain ⟨x,y,hxy,rfl⟩ := encard_eq_two.mp (by simpa using hn : s.encard = 2)
  rcases win_total hxy with h|h
  · exact Or.inr ⟨x,y,h,rfl⟩
  · exact Or.inr ⟨y,x,h,Set.pair_comm _ _⟩

def chosen (s : Set D) (x : D) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, y = x ∨ win x y

theorem choose_pair (s : Set D) (hs : s ∈ pairs) : ∃ x, chosen s x := by
  rcases pair_form hs with ⟨x,rfl⟩|⟨x,y,h,rfl⟩
  · exact ⟨x,rfl,fun _ h => Or.inl h⟩
  · refine ⟨x,Or.inl rfl,?_⟩
    intro z hz
    rcases mem_insert_iff.mp hz with hz|hz
    · exact Or.inl hz
    · rw [mem_singleton_iff.mp hz]
      exact Or.inr h

theorem has_pair :
    ∃ f : Set D → D, (letI := TopologicalSpace.vietoris D
      ContinuousOn f pairs ∧ ∀ s ∈ pairs, f s ∈ s) := by
  classical
  let := TopologicalSpace.vietoris D
  let f := fun s : Set D => if hs : s ∈ pairs then (choose_pair s hs).choose else P 0 0
  have hf (s) (hs : s ∈ pairs) : chosen s (f s) := by
    unfold f
    rw [dite_eq_left hs]
    exact (choose_pair s hs).choose_spec
  refine ⟨f,?_,fun s hs => (hf s hs).1⟩
  intro s hs
  apply Filter.tendsto_def.mpr
  intro W hw
  obtain ⟨O,hsub,ho,hp⟩ := mem_nhds_iff.mp hw
  rcases pair_form hs with ⟨x,rfl⟩|⟨x,y,hxy,rfl⟩
  · have hfx : f {x} = x := (hf _ hs).1
    rw [hfx] at hp
    have he : {x} ⊆ O := singleton_subset_iff.mpr hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.powerset_vietoris.mem_nhds he),
      self_mem_nhdsWithin] with t ht htf
    exact hsub ((show t ⊆ O from ht) (hf t htf).1)
  · have hfx : f {x,y} = x := by
      rcases mem_insert_iff.mp (hf _ hs).1 with he|he
      · exact he
      · rcases (hf _ hs).2 x (Or.inl rfl) with he'|he'
        · exact he'.symm
        · rw [mem_singleton_iff.mp he] at he'
          exact (win_asym hxy he').elim
    rw [hfx] at hp
    obtain ⟨U,V,hU,hV,hx,hy,h'⟩ := rect hxy
    have hhit := TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hU.inter ho)
    have hpow := ((hU.inter ho).union hV).powerset_vietoris
    have hh : (({x,y} : Set D) ∩ (U ∩ O)).Nonempty := ⟨x,Or.inl rfl,hx,hp⟩
    have he : ({x,y} : Set D) ⊆ (U ∩ O) ∪ V := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨Or.inl ⟨hx,hp⟩,Or.inr hy⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hhit.mem_nhds hh),
      mem_nhdsWithin_of_mem_nhds (hpow.mem_nhds he),self_mem_nhdsWithin] with t ht ht' htf
    change t ⊆ (U ∩ O) ∪ V at ht'
    rcases ht' (hf t htf).1 with h|h
    · exact hsub h.2
    obtain ⟨z,hz,hzu,hzo⟩ := ht
    rcases (hf t htf).2 z hz with he'|he'
    · exact hsub (he' ▸ hzo)
    · exact (win_asym (h' z hzu (f t) h) he').elim

end Triad383


open Set Topology Filter
namespace Triad383

noncomputable def edge (x y : ℝ) (i : Fin 3) : D :=
  ⟨min x y,max x y,min_le_max,(if x ≤ y then i else i-1)⟩

theorem edge_touch (x y : ℝ) (i : Fin 3) : touch (edge x y i) x := by
  rcases le_total x y with h|h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (max_eq_left h)

theorem edge_color (x y : ℝ) (i : Fin 3) : color (edge x y i) x = i := by
  by_cases h : x ≤ y
  · simp [edge,color,h]
  · have h' := lt_of_not_ge h
    simp [edge,color,h,min_eq_right h'.le,h'.ne]

theorem edge_eq (x : ℝ) (i : Fin 3) : edge x x i = P x i := by
  apply D.equal <;> simp [P,edge]

theorem edge_width (x y : ℝ) (i : Fin 3) : width (edge x y i) = dist y x := by
  rw [Real.dist_eq]
  rcases le_total x y with h|h
  · simp [width,edge,min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [width,edge,min_eq_right h,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]

theorem edge_cont (x : ℝ) (i : Fin 3) : ContinuousAt (fun y => edge x y i) x := by
  apply Filter.tendsto_def.mpr
  intro V hv
  obtain ⟨U,hsub,hu,hp⟩ := mem_nhds_iff.mp hv
  have ho : starOpen U := hu
  change edge x x i ∈ U at hp
  rw [edge_eq] at hp
  obtain ⟨r,hr,hs⟩ := ho x i hp
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact hsub (hs ⟨edge_touch x y i,edge_color x y i,(edge_width x y i).trans_lt hy⟩)

noncomputable def triple (x y : ℝ) := range (edge x y)

theorem triple_character {x y : ℝ} {d : D} :
    d ∈ triple x y ↔ d.a = min x y ∧ d.b = max x y := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨ha,hb⟩
    by_cases h : x ≤ y
    · exact ⟨d.i,D.equal ha.symm hb.symm (by simp [edge,h])⟩
    · exact ⟨d.i+1,D.equal ha.symm hb.symm (by simp [edge,h])⟩

theorem triple_comm (x y : ℝ) : triple x y = triple y x := by
  ext d
  rw [triple_character,triple_character,min_comm,max_comm]

theorem triple_mem (x y : ℝ) :
    (triple x y).Nonempty ∧ (triple x y).encard ≤ (↑(3:ℕ) : ℕ∞) := by
  refine ⟨⟨edge x y 0,0,rfl⟩,?_⟩
  unfold triple
  rw [← Set.image_univ]
  exact (encard_image_le _ _).trans (by simp [encard_univ])

theorem triple_cont (x : ℝ) :
    letI := TopologicalSpace.vietoris D; ContinuousAt (triple x) x := by
  let := TopologicalSpace.vietoris D
  have he : triple x = (fun y => ({edge x y 0} : Set D) ∪ ({edge x y 1} ∪ {edge x y 2})) := by
    funext y
    ext d
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (h|h|h)
      · exact ⟨0,(mem_singleton_iff.mp h).symm⟩
      · exact ⟨1,(mem_singleton_iff.mp h).symm⟩
      · exact ⟨2,(mem_singleton_iff.mp h).symm⟩
  have hc (i : Fin 3) : ContinuousAt (fun y => ({edge x y i} : Set D)) x :=
    TopologicalSpace.vietoris.continuous_singleton.continuousAt.comp (edge_cont x i)
  rw [he]
  exact TopologicalSpace.vietoris.continuous_union.continuousAt.comp
    ((hc 0).prodMk_nhds (TopologicalSpace.vietoris.continuous_union.continuousAt.comp
      ((hc 1).prodMk_nhds (hc 2))))

theorem no_triple :
    ¬ ∃ f : Set D → D, (letI := TopologicalSpace.vietoris D
      ContinuousOn f {s | s.Nonempty ∧ s.encard ≤ (↑(3:ℕ) : ℕ∞)} ∧
      ∀ s ∈ {s : Set D | s.Nonempty ∧ s.encard ≤ (↑(3:ℕ) : ℕ∞)}, f s ∈ s) := by
  let := TopologicalSpace.vietoris D
  rintro ⟨f,hf,hs⟩
  have loc (x : ℝ) : ∃ c : Fin 3 × ℚ × ℚ, (c.2.1:ℝ) < x ∧ x < (c.2.2:ℝ) ∧
      ∀ y : ℝ, (c.2.1:ℝ) < y → y < (c.2.2:ℝ) → color (f (triple x y)) x = c.1 := by
    have hfc : ContinuousAt (fun y => f (triple x y)) x :=
      ((hf _ (triple_mem x x)).comp (f := triple x) (s := Set.univ)
        (triple_cont x).continuousWithinAt (fun y _ => triple_mem x y)).continuousAt
          (by simp)
    obtain ⟨i,hi⟩ := hs (triple x x) (triple_mem x x)
    rw [edge_eq] at hi
    have hstar : f (triple x x) ∈ star x i 1 := by rw [← hi]; exact center (by norm_num)
    obtain ⟨r,hr,hs'⟩ := Metric.mem_nhds_iff.mp
      (hfc.preimage_mem_nhds ((open_star (by norm_num : (0:ℝ) < 1)).mem_nhds hstar))
    obtain ⟨a,ha,hax⟩ := exists_rat_btwn (show x-r < x by linarith)
    obtain ⟨b,hxb,hb⟩ := exists_rat_btwn (show x < x+r by linarith)
    refine ⟨(i,a,b),hax,hxb,?_⟩
    intro y hy hy'
    change (a:ℝ) < y at hy
    change y < (b:ℝ) at hy'
    have hyb : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    exact (hs' hyb).2.1
  choose c hc using loc
  have bad {x y : ℝ} (h : x < y) (he : c x = c y) : False := by
    have h₁ := hc x
    have h₂ := hc y
    rw [← he] at h₂
    have h3 := h₁.2.2 y h₂.1 h₂.2.1
    have h4 := h₂.2.2 x h₁.1 h₁.2.1
    rw [triple_comm y x] at h4
    have ha := (triple_character.mp (hs (triple x y) (triple_mem x y))).1
    rw [min_eq_left h.le] at ha
    have h5 := h3.trans h4.symm
    simp [color,ha,h.ne] at h5
  have inj : Function.Injective c := by
    intro x y h
    rcases lt_trichotomy x y with h'|h'|h'
    · exact (bad h' h).elim
    · exact h'
    · exact (bad h' h.symm).elim
  exact not_countable inj.countable

end Triad383

open Triad383
theorem Conjectures.BookProblems.BookProblem383 : by
  classical
  exact
    ∃ (X : Type) (t : TopologicalSpace X), Infinite X ∧ T2Space X ∧
          (∃ f : Set X → X, (letI := TopologicalSpace.vietoris X; ContinuousOn f ({s : Set X | s.Nonempty ∧ s.encard ≤ (2 : ℕ)}) ∧ ∀ s ∈ ({s : Set X | s.Nonempty ∧ s.encard ≤ (2 : ℕ)}), f s ∈ s)) ∧ ∃ n : ℕ, 2 < n ∧ ¬ (∃ f : Set X → X, (letI := TopologicalSpace.vietoris X; ContinuousOn f ({s : Set X | s.Nonempty ∧ s.encard ≤ (n : ℕ)}) ∧ ∀ s ∈ ({s : Set X | s.Nonempty ∧ s.encard ≤ (n : ℕ)}), f s ∈ s)) := by
  exact ⟨D,Triad383.top,infD,hausdorff,has_pair,3,by decide,no_triple⟩
