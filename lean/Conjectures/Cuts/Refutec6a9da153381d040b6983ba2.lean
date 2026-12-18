import Mathlib

/- Statement adapted from The Formal Conjectures Authors,
   FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean,
   OpenProblemsInTopologyII.Chapter17.problem_388 (Apache-2.0).
   See also V. Gutev, arXiv:2606.01431, Question 1.

   The points are vertices in triples over the first uncountable
   ordinal, and isolated links between triples. Each pair of indices
   has a matching on two phases, either 01 to 12 or 12 to 20,
   according to the comparison of their distinct real labels. A link
   carries a rank strictly below both indices. A basic neighborhood
   of a vertex keeps its incident links of sufficiently high rank
   whose labels lie sufficiently close to the label of that vertex.

   A weaker linear order topology would compare the three vertices
   of a triple using rectangles of such neighborhoods. Pressing down
   and using a countable rational base give a common code on a
   cofinal family. Both types of matching occur there, forcing the
   three successive cyclic comparisons to agree, an impossibility.

   The selector works for all nonempty subsets. Rank the vertices
   before the links at the same ordinal and use a fixed well-order
   for ties. Starting at the least item, seek the largest incident
   index whose entire initial segment lies in its star. Choose a
   phase there by cyclic dominance when possible, then the least
   item in that phase. If no such index exists take the least item.
   The proof separates the case of an isolated first item from the
   case of a vertex. In the latter case the earliest later item,
   if any, separates potential competing stars: when two centers
   remain possible they see exactly the same initial items, and
   the two-phase matching preserves their cyclic choice.
-/


open Set Topology Ordinal Cardinal Order
namespace Fan388

abbrev I := (ω₁ : Ordinal.{0}).ToType

theorem index_card : #I = ℵ₁ := by rw [Cardinal.mk_toType,Ordinal.card_omega]
theorem index_cof : Order.cof I = ℵ₁ := by rw [Ordinal.cof_toType,Cardinal.cof_omega_one]
theorem index_large : ℵ₀ < Order.cof I := index_cof.symm ▸ aleph0_lt_aleph_one

instance infinite_index : Infinite I := Cardinal.infinite_iff.mpr
  (index_large.le.trans (Order.cof_le_cardinalMk I))

instance regular_index : IsRegularCardinalOrder I :=
  ⟨by rw [Ordinal.type_toType,index_cof,ord_aleph]⟩

instance no_max_index : NoMaxOrder I := by
  constructor
  intro x
  by_contra! h
  exact (Order.aleph0_le_cof_iff.mp index_large.le).not_ge
    (Order.cof_le_one_iff.mpr ⟨x,h⟩)

noncomputable def start : I := Classical.choice inferInstance
abbrev K := {x : I // start < x}

theorem cofinal_uncountable {s : Set I} (hs : IsCofinal s) : ¬ Countable s := by
  intro h
  exact index_large.not_ge ((Order.cof_le hs).trans (Cardinal.mk_le_aleph0 (α := s)))

instance infinite_K : Infinite K := by
  apply Cardinal.infinite_iff.mpr
  exact index_large.le.trans (Order.cof_le (isClub_Ioi start).isCofinal)

noncomputable def codeI : I ↪ ℝ := Classical.choice ((Cardinal.le_def I ℝ).mp
  (by rw [index_card,mk_real]; exact aleph_one_le_continuum))

noncomputable def tag (x : K) := codeI x.val

theorem tag_inj : Function.Injective tag := fun _ _ h => Subtype.ext (codeI.injective h)

theorem rise {s : Set I} (hs : IsCofinal s) (g : I → ℝ) (hg : Function.Injective g) :
    ∃ x ∈ s, ∃ y ∈ s, x < y ∧ g x < g y := by
  by_contra! hn
  have cut (x : s) : ∃ q : ℚ, (q:ℝ) < g x ∧ ∀ y ∈ s, (x:I) < y → g y < (q:ℝ) := by
    obtain ⟨z,hz⟩ := exists_gt (x:I)
    obtain ⟨y,hy,hy'⟩ := hs z
    obtain ⟨w,hw,hw'⟩ := wellFounded_lt.has_min (s ∩ Ioi (x:I)) ⟨y,hy,hz.trans_le hy'⟩
    have hlt : g w < g x := lt_of_le_of_ne (hn x x.property w hw.1 hw.2)
      (fun he => (show (x:I) < w from hw.2).ne' (hg he))
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    refine ⟨q,hq',?_⟩
    intro t ht hxt
    rcases (le_of_not_gt (hw' t ⟨ht,hxt⟩)).eq_or_lt with e|e
    · exact e ▸ hq
    · exact lt_of_le_of_lt (hn w hw.1 t ht e) hq
  choose q hq using cut
  have ne (x y : s) (h : x < y) : q x ≠ q y := by
    intro he
    have h' := (hq x).2 y y.property h
    rw [he] at h'
    exact h'.not_gt (hq y).1
  have hin : Function.Injective q := by
    intro x y he
    rcases lt_trichotomy x y with h|h|h
    · exact (ne x y h he).elim
    · exact h
    · exact (ne y x h he.symm).elim
  exact cofinal_uncountable hs hin.countable

def crossing {C : Type} (cut : K → I) (f : K → C) (k : C) (r : I) (up : Prop) : Prop :=
  ∃ x y : K, x < y ∧ (tag x < tag y ↔ up) ∧ cut x < r ∧ cut y < r ∧ r < x.val ∧ f x = k ∧ f y = k

theorem both_directions {C : Type} [Countable C] (cut : K → I) (hc : ∀ x, cut x < x.val)
    (f : K → C) : ∃ k r, crossing cut f k r True ∧ crossing cut f k r False := by
  classical
  let g (x : I) := if h : start < x then cut ⟨x,h⟩ else start
  have hi := (isClub_Ioi start).isStationary index_large.ne'
  have hg : ∀ x ∈ Ioi start, g x < x := by
    intro x hx
    change start < x at hx
    simpa [g,hx] using hc ⟨x,hx⟩
  obtain ⟨a,ha⟩ := exists_isStationary_preimage_singleton index_large.ne' hi hg
  let B (k : C) := {x : I | ∃ h : start < x, cut ⟨x,h⟩ = a ∧ f ⟨x,h⟩ = k}
  have hB : IsStationary (⋃ k, B k) := by
    refine ha.mono ?_
    rintro x ⟨hx,hgx⟩
    change start < x at hx
    change g x = a at hgx
    exact mem_iUnion.mpr ⟨f ⟨x,hx⟩,hx,by simpa [g,hx] using hgx,rfl⟩
  obtain ⟨k,hk⟩ := (isStationary_iUnion_iff_of_countable index_large.ne').mp hB
  obtain ⟨r,hr⟩ := exists_gt a
  let S := B k ∩ Ioi r
  have hS : IsCofinal S := by
    intro t
    obtain ⟨u,hu⟩ := exists_gt r
    obtain ⟨w,hw,hw'⟩ := hk.isCofinal (max u t)
    exact ⟨w,⟨hw,hu.trans_le ((le_max_left u t).trans hw')⟩,(le_max_right u t).trans hw'⟩
  refine ⟨k,r,?_,?_⟩
  · obtain ⟨x,⟨⟨hx,hcx,hfx⟩,hrx⟩,y,⟨⟨hy,hcy,hfy⟩,_⟩,hxy,ht⟩ :=
      rise hS codeI codeI.injective
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy,iff_true_intro ht,hcx.trans_lt hr,hcy.trans_lt hr,hrx,hfx,hfy⟩
  · obtain ⟨x,⟨⟨hx,hcx,hfx⟩,hrx⟩,y,⟨⟨hy,hcy,hfy⟩,_⟩,hxy,ht⟩ :=
      rise hS (fun i => -codeI i) (fun _ _ he => codeI.injective (neg_injective he))
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy,iff_false_intro (neg_lt_neg_iff.mp ht).not_gt,
      hcx.trans_lt hr,hcy.trans_lt hr,hrx,hfx,hfy⟩

end Fan388


open Set Topology
namespace Fan388

noncomputable def shift (x y : K) : Fin 3 := if tag x < tag y then 0 else 1

inductive D where
  | p (x : K) (i : Fin 3)
  | link (x y : K) (h : x < y) (r : I) (hr : r < x.val) (i : Fin 3)
      (hi : i = shift x y ∨ i = shift x y + 1)

open D

def touch : D → K → Prop
  | p x _, z => x = z
  | link x y _ _ _ _ _, z => x = z ∨ y = z

def rk : D → I
  | p x _ => x.val
  | link _ _ _ r _ _ _ => r

noncomputable def hue : D → K → Fin 3
  | p _ i, _ => i
  | link x _ _ _ _ i _, z => if x = z then i else i+1

def edge (d : D) : Prop := ∀ x i, d ≠ p x i

theorem rank_le {d : D} {x : K} (h : touch d x) : rk d ≤ x.val := by
  cases d with
  | p y _ =>
    change y = x at h
    subst y
    exact le_rfl
  | link y z hyz r hr i hi =>
    rcases h with rfl|rfl
    · exact hr.le
    · exact (hr.trans hyz).le

theorem anchored {d : D} {x : K} (h : touch d x) (hr : x.val ≤ rk d) :
    d = p x (hue d x) := by
  cases d with
  | p y _ =>
    change y = x at h
    subst y
    rfl
  | link y z hyz r hr' i hi =>
    rcases h with rfl|rfl
    · exact (hr'.not_ge hr).elim
    · exact ((hr'.trans hyz).not_ge hr).elim

theorem strict_edge {d : D} {x : K} (he : edge d) (ht : touch d x) : rk d < x.val :=
  lt_of_not_ge fun h => he x _ (anchored ht h)

theorem two_contacts {d : D} {x y : K} (hx : touch d x) (hy : touch d y) (h : x < y) :
    hue d y = hue d x + 1 ∧ (hue d x = shift x y ∨ hue d x = shift x y + 1) := by
  cases d with
  | p z _ =>
    exact (h.ne ((show z = x from hx).symm.trans hy)).elim
  | link z w hzw r hr i hi =>
    change z = x ∨ w = x at hx
    change z = y ∨ w = y at hy
    rcases hx with rfl | rfl <;> rcases hy with hy|hy
    · exact (h.ne hy).elim
    · subst y
      simpa [hue,h.ne] using hi
    · exact (h.not_gt (hy ▸ hzw)).elim
    · exact (h.ne hy).elim

theorem edge_or_pt (d : D) : edge d ∨ ∃ x i, d = p x i := by
  cases d with
  | p x i => exact Or.inr ⟨x,i,rfl⟩
  | link _ _ _ _ _ _ _ => exact Or.inl (fun _ _ he => by cases he)

def inside (d : D) (U : Set ℝ) := ∀ y, touch d y → tag y ∈ U
def star (x : K) (i : Fin 3) (c : I) (U : Set ℝ) : Set D :=
  {d | touch d x ∧ hue d x = i ∧ c < rk d ∧ inside d U}

theorem star_pt {x : K} {i : Fin 3} {c : I} {U : Set ℝ} (hc : c < x.val) (hu : tag x ∈ U) :
    p x i ∈ star x i c U := by
  refine ⟨rfl,rfl,hc,?_⟩
  intro y h
  exact (show x = y from h) ▸ hu

theorem star_sub {x : K} {i : Fin 3} {c d : I} {U V : Set ℝ} (hc : c ≤ d) (h : V ⊆ U) :
    star x i d V ⊆ star x i c U :=
  fun _ he => ⟨he.1,he.2.1,hc.trans_lt he.2.2.1,fun y hy => h (he.2.2.2 y hy)⟩

def fanOpen (S : Set D) := ∀ x i, p x i ∈ S →
    ∃ c < x.val, ∃ U : Set ℝ, IsOpen U ∧ tag x ∈ U ∧ star x i c U ⊆ S

instance top : TopologicalSpace D where
  IsOpen := fanOpen
  isOpen_univ := fun x _ _ => ⟨start,x.property,univ,isOpen_univ,mem_univ _,subset_univ _⟩
  isOpen_inter S T h k := by
    intro x i hm
    obtain ⟨c,hc,U,ho,ht,hs⟩ := h x i hm.1
    obtain ⟨d,hd,V,ho',ht',hs'⟩ := k x i hm.2
    refine ⟨max c d,max_lt hc hd,U ∩ V,ho.inter ho',⟨ht,ht'⟩,?_⟩
    exact subset_inter ((star_sub (le_max_left _ _) inter_subset_left).trans hs)
      ((star_sub (le_max_right _ _) inter_subset_right).trans hs')
  isOpen_sUnion S h := by
    intro x i hm
    obtain ⟨T,ht,hm⟩ := mem_sUnion.mp hm
    obtain ⟨c,hc,U,ho,hx,hs⟩ := h T ht x i hm
    exact ⟨c,hc,U,ho,hx,hs.trans (subset_sUnion_of_mem ht)⟩

theorem open_star {x : K} {i : Fin 3} {c : I} {U : Set ℝ}
    (hc : c < x.val) (ho : IsOpen U) (hu : tag x ∈ U) : IsOpen (star x i c U) := by
  change fanOpen _
  intro y j h
  have e : y = x := h.1
  have e' : j = i := h.2.1
  subst y j
  exact ⟨c,hc,U,ho,hu,Subset.rfl⟩

theorem isolated {d : D} (he : edge d) : IsOpen ({d} : Set D) := by
  change fanOpen _
  exact fun x i h => (he x i (mem_singleton_iff.mp h).symm).elim

theorem p_sep (x : K) (i : Fin 3) {d : D} (h : p x i ≠ d) :
    ∃ U : Set D, IsOpen U ∧ p x i ∈ U ∧ d ∉ U := by
  by_cases hd : rk d < x.val
  · refine ⟨star x i (rk d) univ,open_star hd isOpen_univ (mem_univ _),star_pt hd (mem_univ _),?_⟩
    exact fun he => (lt_irrefl _ he.2.2.1)
  · refine ⟨star x i start univ,open_star x.property isOpen_univ (mem_univ _),
      star_pt x.property (mem_univ _),?_⟩
    intro he
    exact h (he.2.1 ▸ (anchored he.1 (le_of_not_gt hd)).symm)

theorem pt_pair {x y : K} {i j : Fin 3} (h : p x i ≠ p y j) :
    ∃ U V : Set D, IsOpen U ∧ IsOpen V ∧ p x i ∈ U ∧ p y j ∈ V ∧ Disjoint U V := by
  by_cases he : x = y
  · subst y
    refine ⟨star x i start univ,star x j start univ,open_star x.property isOpen_univ (mem_univ _),
      open_star x.property isOpen_univ (mem_univ _),star_pt x.property (mem_univ _),
      star_pt x.property (mem_univ _),disjoint_left.mpr ?_⟩
    exact fun _ ht ht' => h (congrArg (p x) (ht.2.1.symm.trans ht'.2.1))
  · have hn : tag x ∈ ({tag y}ᶜ : Set ℝ) := fun h' => he (tag_inj h')
    refine ⟨star x i start {tag y}ᶜ,star y j start univ,
      open_star x.property isClosed_singleton.isOpen_compl hn,
      open_star y.property isOpen_univ (mem_univ _),star_pt x.property hn,
      star_pt y.property (mem_univ _),disjoint_left.mpr ?_⟩
    exact fun _ ht ht' => ht.2.2.2 y ht'.1 rfl

instance hausdorff : T2Space D := by
  constructor
  intro d e h
  rcases edge_or_pt d with hd|⟨x,i,rfl⟩ <;> rcases edge_or_pt e with he|⟨y,j,rfl⟩
  · exact ⟨{d},{e},isolated hd,isolated he,rfl,rfl,disjoint_singleton.mpr h⟩
  · obtain ⟨V,hV,hv,h'⟩ := p_sep y j h.symm
    exact ⟨{d},V,isolated hd,hV,rfl,hv,disjoint_singleton_left.mpr h'⟩
  · obtain ⟨U,hU,hu,h'⟩ := p_sep x i h
    exact ⟨U,{e},hU,isolated he,hu,rfl,disjoint_singleton_right.mpr h'⟩
  · exact pt_pair h

instance infinite_D : Infinite D :=
  Infinite.of_injective (fun x => p x 0) (fun _ _ h => (D.p.inj h).1)

end Fan388


open Set Topology Filter
namespace Fan388
open D

theorem order_rectangle (ord : LinearOrder D) (ht : top ≤ Preorder.topology D)
    {d e : D} (h : d < e) :
    ∃ U ∈ 𝓝 d, ∃ V ∈ 𝓝 e, ∀ a ∈ U, ∀ b ∈ V, a < b := by
  have h' : IsOpen {z : D × D | z.1 < z.2} := by
    have ho : letI := Preorder.topology D; IsOpen {z : D × D | z.1 < z.2} := by
      let := Preorder.topology D
      let _orderTop : OrderTopology D := ⟨rfl⟩
      exact isOpen_lt_prod
    exact IsOpen.mono ho (TopologicalSpace.prod_mono ht ht)
  obtain ⟨U,hu,V,hv,hs⟩ := mem_nhds_prod_iff.mp (h'.mem_nhds (x := (d,e)) h)
  exact ⟨U,hu,V,hv,fun a ha b hb => hs (show (a,b) ∈ U ×ˢ V from ⟨ha,hb⟩)⟩

theorem order_rectangle_iff (ord : LinearOrder D) (ht : top ≤ Preorder.topology D)
    {d e : D} (h : d ≠ e) :
    ∃ U ∈ 𝓝 d, ∃ V ∈ 𝓝 e, ∀ a ∈ U, ∀ b ∈ V, (a < b ↔ d < e) := by
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨U,hu,V,hv,hs⟩ := order_rectangle ord ht h
    exact ⟨U,hu,V,hv,fun a ha b hb => iff_of_true (hs a ha b hb) h⟩
  · obtain ⟨V,hv,U,hu,hs⟩ := order_rectangle ord ht h
    exact ⟨U,hu,V,hv,fun a ha b hb => iff_of_false (hs b hb a ha).not_gt h.not_gt⟩

theorem local_star {V : Set D} {x : K} {i : Fin 3} (h : V ∈ 𝓝 (p x i)) :
    ∃ c < x.val, ∃ U : Set ℝ, IsOpen U ∧ tag x ∈ U ∧ star x i c U ⊆ V := by
  obtain ⟨V',hsub,ho,hv⟩ := mem_nhds_iff.mp h
  obtain ⟨c,hc,U,hu,hx,hs⟩ := (show fanOpen V' from ho) x i hv
  exact ⟨c,hc,U,hu,hx,hs.trans hsub⟩

theorem order_one (ord : LinearOrder D) (ht : top ≤ Preorder.topology D)
    (x : K) (i : Fin 3) :
    ∃ c < x.val, ∃ U : Set ℝ, IsOpen U ∧ tag x ∈ U ∧
      ∀ a ∈ star x i c U, ∀ b ∈ star x (i+1) c U, (a < b ↔ p x i < p x (i+1)) := by
  have hn : p x i ≠ p x (i+1) := fun he =>
    (show ∀ j : Fin 3, j ≠ j+1 by decide) i (D.p.inj he).2
  obtain ⟨V,hV,W,hW,hw⟩ := order_rectangle_iff ord ht hn
  obtain ⟨c,hc,U,hu,hx,hs⟩ := local_star hV
  obtain ⟨d,hd,R,hr,hx',hs'⟩ := local_star hW
  exact ⟨max c d,max_lt hc hd,U ∩ R,hu.inter hr,⟨hx,hx'⟩,fun a ha b hb =>
    hw a (hs (star_sub (le_max_left _ _) inter_subset_left ha))
      b (hs' (star_sub (le_max_right _ _) inter_subset_right hb))⟩

abbrev Code := (ℚ × ℚ) × (Fin 3 → Bool)
def patch (k : Code) : Set ℝ := Ioo (k.1.1:ℝ) (k.1.2:ℝ)

def recorded (ord : LinearOrder D) (x : K) (c : I) (k : Code) := tag x ∈ patch k ∧
  ∀ i : Fin 3, ∀ a ∈ star x i c (patch k), ∀ b ∈ star x (i+1) c (patch k),
      (a < b ↔ k.2 i = true)

theorem record_order (ord : LinearOrder D) (ht : top ≤ Preorder.topology D) (x : K) :
    ∃ c < x.val, ∃ k : Code, recorded ord x c k := by
  choose c hc U hu hx hs using order_one ord ht x
  obtain ⟨i,hi⟩ := Finite.exists_max c
  have hmem : (⋂ j, U j) ∈ 𝓝 (tag x) :=
    (isOpen_iInter_of_finite hu).mem_nhds (mem_iInter.mpr hx)
  obtain ⟨l,r,⟨hl,hr⟩,hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmem
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn hl
  obtain ⟨b,hxb,hb⟩ := exists_rat_btwn hr
  let k : Code := ((a,b), fun j => decide (p x j < p x (j+1)))
  refine ⟨c i,hc i,k,⟨hax,hxb⟩,?_⟩
  intro j d hd e he
  have hsub : patch k ⊆ U j := fun _ h =>
    mem_iInter.mp (hs' ⟨ha.trans h.1,h.2.trans hb⟩) j
  exact (hs j d (star_sub (hi j) hsub hd) e (star_sub (hi j) hsub he)).trans
    (decide_eq_true_iff.symm)

theorem compare_shift (ord : LinearOrder D) {x y : K} (h : x < y) {c d r : I}
    (hc : c < r) (hd : d < r) (hr : r < x.val) {k : Code}
    (hx : recorded ord x c k) (hy : recorded ord y d k) :
    k.2 (shift x y) = k.2 (shift x y + 1) := by
  let i := shift x y
  let u := link x y h r hr i (Or.inl rfl)
  let v := link x y h r hr (i+1) (Or.inr rfl)
  have ins (a : Fin 3) (ha : a = shift x y ∨ a = shift x y + 1) :
      inside (link x y h r hr a ha) (patch k) := by
    rintro z (rfl|rfl)
    · exact hx.1
    · exact hy.1
  have hu : u ∈ star x i c (patch k) :=
    ⟨Or.inl rfl,by simp [u,hue],hc,ins _ _⟩
  have hv : v ∈ star x (i+1) c (patch k) :=
    ⟨Or.inl rfl,by simp [v,hue],hc,ins _ _⟩
  have hu' : u ∈ star y (i+1) d (patch k) :=
    ⟨Or.inr rfl,by simp [u,hue,h.ne],hd,ins _ _⟩
  have hv' : v ∈ star y (i+1+1) d (patch k) :=
    ⟨Or.inr rfl,by simp [v,hue,h.ne],hd,ins _ _⟩
  exact Bool.eq_iff_iff.mpr ((hx.2 i u hu v hv).symm.trans (hy.2 (i+1) u hu' v hv'))

theorem no_order (ord : LinearOrder D) (ht : top ≤ Preorder.topology D) : False := by
  choose cut hc f hf using record_order ord ht
  obtain ⟨k,r,h₁,h₂⟩ := both_directions cut hc f
  have hrec {x : K} (h : f x = k) : recorded ord x (cut x) k := h ▸ hf x
  obtain ⟨x,y,h,hxy,hc₁,hc₂,hr,hx,hy⟩ := h₁
  have h01 := compare_shift ord h hc₁ hc₂ hr (hrec hx) (hrec hy)
  rw [shift,ite_eq_left (hxy.mpr trivial)] at h01
  obtain ⟨w,z,h',hwz,hd₁,hd₂,hr',hw,hz⟩ := h₂
  have h12 := compare_shift ord h' hd₁ hd₂ hr' (hrec hw) (hrec hz)
  rw [shift,ite_eq_right hwz.mp] at h12
  have he (i : Fin 3) : (p x i < p x (i+1)) ↔ k.2 i = true :=
    (hrec hx).2 i _ (star_pt (hc x) (hrec hx).1) _ (star_pt (hc x) (hrec hx).1)
  have e0 : p x 0 < p x 1 ↔ k.2 0 = true := he 0
  have e1 : p x 1 < p x 2 ↔ k.2 0 = true := (he 1).trans (by rw [h01]; rfl)
  have e2 : p x 2 < p x 0 ↔ k.2 0 = true := (he 2).trans (by rw [h01]; exact congrArg (· = true) h12.symm |>.to_iff)
  by_cases hb : k.2 0 = true
  · exact (e0.mpr hb).not_gt ((e1.mpr hb).trans (e2.mpr hb))
  · have h0 := le_of_not_gt (mt e0.mp hb)
    have h1 := le_of_not_gt (mt e1.mp hb)
    have h2 := le_of_not_gt (mt e2.mp hb)
    exact (show (0 : Fin 3) ≠ 1 by decide) (D.p.inj (le_antisymm (h2.trans h1) h0)).2

end Fan388


open Set Topology
namespace Fan388
open D

abbrev R := I ×ₗ Bool
def row (x : K) : R := toLex (x.val,false)
def level : D → R
  | p x _ => row x
  | link _ _ _ r _ _ _ => toLex (r,true)

theorem level_fst (d : D) : (ofLex (level d)).1 = rk d := by cases d <;> rfl

theorem row_strict : StrictMono row :=
  fun _ _ h => Prod.Lex.lt_iff.mpr (Or.inl h)

theorem level_edge {d : D} (h : edge d) : (ofLex (level d)).2 = true := by
  cases d with
  | p _ _ => exact (h _ _ rfl).elim
  | link _ _ _ _ _ _ _ => rfl

theorem level_edge_ne {d : D} (he : edge d) (x : K) : level d ≠ row x := by
  intro h
  have h' := level_edge he
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem level_le {d : D} {x : K} (h : touch d x) : level d ≤ row x := by
  rcases edge_or_pt d with he|⟨y,i,rfl⟩
  · apply Prod.Lex.le_iff.mpr
    left
    rw [level_fst]
    exact strict_edge he h
  · change y = x at h
    subst y
    exact le_rfl

theorem row_eq {d : D} {x : K} (h : level d = row x) : ∃ i, d = p x i := by
  rcases edge_or_pt d with he|⟨y,i,rfl⟩
  · exact (level_edge_ne he x h).elim
  · have e : y = x := row_strict.injective h
    exact ⟨i,e ▸ rfl⟩

def early (s : Set D) (d : D) := d ∈ s ∧ ∀ e ∈ s,
  level d ≤ level e ∧ (level d = level e → ¬WellOrderingRel e d)

theorem early_exists {s : Set D} (hs : s.Nonempty) : ∃ d, early s d := by
  obtain ⟨r,hr,h'⟩ := wellFounded_lt.has_min (level '' s) (hs.image level)
  obtain ⟨d,hd,rfl⟩ := hr
  obtain ⟨e,⟨he,her⟩,hem⟩ := (IsWellOrder.wf (r := @WellOrderingRel D)).has_min
    {e | e ∈ s ∧ level e = level d} ⟨d,hd,rfl⟩
  refine ⟨e,he,?_⟩
  intro u hu
  exact ⟨her.trans_le (le_of_not_gt (h' _ (mem_image_of_mem _ hu))),
    fun heq => hem u ⟨hu,heq.symm.trans her⟩⟩

theorem early_unique {s : Set D} {d e : D} (hd : early s d) (he : early s e) : d = e := by
  obtain ⟨hle,h⟩ := hd.2 e he.1
  obtain ⟨hge,h'⟩ := he.2 d hd.1
  exact ((trichotomous (r := WellOrderingRel) d e).resolve_left (h' (le_antisymm hge hle))).resolve_right
    (h (le_antisymm hle hge))

def dominates (A : Set (Fin 3)) (i : Fin 3) := i ∈ A ∧ ∀ j ∈ A, j = i ∨ j = i+1

noncomputable def pick (A : Set (Fin 3)) : Fin 3 := by
  classical
  exact if h : ∃ i, dominates A i then h.choose else if h : A.Nonempty then h.choose else 0

theorem pick_mem {A : Set (Fin 3)} (h : A.Nonempty) : pick A ∈ A := by
  classical
  unfold pick
  split
  · rename_i he
    exact he.choose_spec.1
  · exact h.choose_spec

theorem pick_eq {A : Set (Fin 3)} {i : Fin 3} (h : dominates A i) : pick A = i := by
  classical
  have he : ∃ j, dominates A j := ⟨i,h⟩
  unfold pick
  rw [dite_eq_left he]
  have hdom := he.choose_spec
  rcases h.2 _ hdom.1 with e|e
  · exact e
  rcases hdom.2 _ h.1 with e'|e'
  · exact e'.symm
  · exact ((show ∀ a : Fin 3, a ≠ a+1+1 by decide) i (e'.trans (congrArg (·+1) e))).elim

def good (s : Set D) (x : K) : Prop := ∀ d ∈ s, level d ≤ row x → touch d x

def palette (s : Set D) (x : K) := {i | ∃ d ∈ s, touch d x ∧ hue d x = i}
def groupAt (s : Set D) (x : K) := {d | d ∈ s ∧ touch d x ∧ hue d x = pick (palette s x)}

theorem palette_ne {s : Set D} {d : D} {x : K} (hd : d ∈ s) (ht : touch d x) :
    (palette s x).Nonempty := ⟨_,d,hd,ht,rfl⟩

theorem group_ne {s : Set D} {d : D} {x : K} (hd : d ∈ s) (ht : touch d x) :
    (groupAt s x).Nonempty := by
  obtain ⟨e,he,ht',hp⟩ := pick_mem (palette_ne hd ht)
  exact ⟨e,he,ht',hp⟩

theorem transfer {s : Set D} {x y : K} (hxy : x < y)
    (hx : ∀ d ∈ s, touch d y → touch d x) (hy : ∀ d ∈ s, touch d x → touch d y)
    {e : D} (he : e ∈ groupAt s y) : e ∈ groupAt s x := by
  let j := shift x y
  have hp (i : Fin 3) (hi : i ∈ palette s x) : i = j ∨ i = j+1 := by
    obtain ⟨d,hd,ht,rfl⟩ := hi
    exact (two_contacts ht (hy d hd ht) hxy).2
  have forward (i : Fin 3) (hi : i ∈ palette s x) : i+1 ∈ palette s y := by
    obtain ⟨d,hd,ht,rfl⟩ := hi
    exact ⟨d,hd,hy d hd ht,(two_contacts ht (hy d hd ht) hxy).1⟩
  have backward (i : Fin 3) (hi : i ∈ palette s y) : ∃ k ∈ palette s x, i = k+1 := by
    obtain ⟨d,hd,ht,rfl⟩ := hi
    exact ⟨_,⟨d,hd,hx d hd ht,rfl⟩,(two_contacts (hx d hd ht) ht hxy).1⟩
  have het := hx e he.1 he.2.1
  have hdom : ∃ i, dominates (palette s x) i := by
    by_cases hj : j ∈ palette s x
    · exact ⟨j,hj,hp⟩
    · have hsingle (i) (hi : i ∈ palette s x) : i = j+1 :=
        (hp i hi).resolve_left fun e => hj (e ▸ hi)
      have hne := palette_ne he.1 het
      obtain ⟨i,hi⟩ := hne
      exact ⟨j+1,hsingle i hi ▸ hi,fun k hk => Or.inl (hsingle k hk)⟩
  obtain ⟨i,hi⟩ := hdom
  have hdy : dominates (palette s y) (i+1) := by
    refine ⟨forward i hi.1,?_⟩
    intro k hk
    obtain ⟨l,hl,rfl⟩ := backward k hk
    rcases hi.2 l hl with heq|heq
    · exact Or.inl (congrArg (·+1) heq)
    · exact Or.inr (congrArg (·+1) heq)
  refine ⟨he.1,het,?_⟩
  rw [pick_eq hi]
  exact add_right_cancel ((two_contacts het he.2.1 hxy).1.symm.trans (he.2.2.trans (pick_eq hdy)))

def eligible (s : Set D) (d : D) := {x | touch d x ∧ good s x}

theorem eligible_finite (s : Set D) (d : D) : (eligible s d).Finite := by
  cases d with
  | p x _ => exact (finite_singleton x).subset fun _ h => (show x = _ from h.1).symm
  | link x y _ _ _ _ _ =>
    refine ((finite_singleton y).insert x).subset ?_
    rintro z ⟨(rfl|rfl),_⟩ <;> simp

def outcome (s : Set D) (e : D) : Prop := ∃ d, early s d ∧
  ((eligible s d = ∅ ∧ e = d) ∨
    (∃ x, IsGreatest (eligible s d) x ∧ early (groupAt s x) e))

theorem outcome_exists {s : Set D} (hs : s.Nonempty) : ∃ e, outcome s e := by
  obtain ⟨d,hd⟩ := early_exists hs
  rcases (eligible s d).eq_empty_or_nonempty with he|he
  · exact ⟨d,d,hd,Or.inl ⟨he,rfl⟩⟩
  obtain ⟨x,hxm⟩ := (eligible_finite s d).exists_maximal he
  have hx : IsGreatest (eligible s d) x := ⟨hxm.1,fun y hy => le_of_not_gt fun h => h.not_ge (hxm.2 hy h.le)⟩
  obtain ⟨e,hg⟩ := early_exists (group_ne hd.1 hx.1.1)
  exact ⟨e,d,hd,Or.inr ⟨x,hx,hg⟩⟩

theorem outcome_mem {s : Set D} {e : D} (h : outcome s e) : e ∈ s := by
  obtain ⟨d,hd,(⟨_,rfl⟩|⟨_,_,hg⟩)⟩ := h
  · exact hd.1
  · exact hg.1.1

end Fan388


open Set Topology Filter
namespace Fan388
open D

noncomputable def around (s : Set D) : Filter (Set D) :=
  letI := TopologicalSpace.vietoris D
  𝓝 s

theorem lift_all {s : Set D} {Q : D → Prop}
    (h : ∀ d ∈ s, ∀ᶠ e in 𝓝 d, Q e) : ∀ᶠ t in around s, ∀ e ∈ t, Q e := by
  let := TopologicalSpace.vietoris D
  have hs : s ⊆ interior {e | Q e} := fun d hd => mem_interior_iff_mem_nhds.mpr (h d hd)
  unfold around
  filter_upwards [isOpen_interior.powerset_vietoris.mem_nhds hs] with t ht
  exact fun _ he => interior_subset ((show t ⊆ interior {e | Q e} from ht) he)

theorem lift_hit {s : Set D} {d : D} (hd : d ∈ s) {Q : D → Prop}
    (h : ∀ᶠ e in 𝓝 d, Q e) : ∀ᶠ t in around s, ∃ e ∈ t, Q e := by
  let := TopologicalSpace.vietoris D
  have hs : (s ∩ interior {e | Q e}).Nonempty := ⟨d,hd,mem_interior_iff_mem_nhds.mpr h⟩
  have ho := TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen
    (isOpen_interior (s := {e | Q e}))
  unfold around
  filter_upwards [ho.mem_nhds hs] with t ht
  obtain ⟨e,he,h'⟩ := ht
  exact ⟨e,he,interior_subset h'⟩

theorem near_edge {d : D} (h : edge d) : ∀ᶠ e in 𝓝 d, e = d :=
  (isolated h).mem_nhds (mem_singleton d)

theorem edge_stays {s : Set D} {d : D} (hd : d ∈ s) (h : edge d) :
    ∀ᶠ t in around s, d ∈ t := by
  filter_upwards [lift_hit hd (near_edge h)] with t ht
  obtain ⟨e,he,rfl⟩ := ht
  exact he

theorem near_p (x : K) (i : Fin 3) {c : I} {U : Set ℝ}
    (hc : c < x.val) (ho : IsOpen U) (hu : tag x ∈ U) :
    ∀ᶠ d in 𝓝 (p x i), d ∈ star x i c U :=
  (open_star hc ho hu).mem_nhds (star_pt hc hu)

theorem near_down (d : D) : ∀ᶠ e in 𝓝 d, level e ≤ level d := by
  rcases edge_or_pt d with hd|⟨x,i,rfl⟩
  · filter_upwards [near_edge hd] with e he
    exact (congrArg level he).le
  · filter_upwards [near_p x i x.property isOpen_univ (mem_univ _)] with e he
    exact level_le he.1

theorem near_above {a : R} {d : D} (h : a < level d) : ∀ᶠ e in 𝓝 d, a < level e := by
  rcases edge_or_pt d with hd|⟨x,i,rfl⟩
  · filter_upwards [near_edge hd] with e he
    exact he.symm ▸ h
  · have ha : (ofLex a).1 < x.val := by
      rcases Prod.Lex.lt_iff.mp h with h|h
      · exact h
      · have ht : (ofLex a).2 < false := h.2
        cases h' : (ofLex a).2 <;> rw [h'] at ht <;> contradiction
    filter_upwards [near_p x i ha isOpen_univ (mem_univ _)] with e he
    refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
    rw [level_fst]
    exact he.2.2.1

theorem near_touch (d : D) (x : K) :
    ∀ᶠ e in 𝓝 d, (touch e x ↔ touch d x) ∧ (touch d x → hue e x = hue d x) := by
  rcases edge_or_pt d with hd|⟨y,i,rfl⟩
  · filter_upwards [near_edge hd] with e he
    simp [he]
  · by_cases h : y = x
    · subst y
      filter_upwards [near_p x i x.property isOpen_univ (mem_univ _)] with e he
      exact ⟨iff_of_true he.1 rfl,fun _ => he.2.1⟩
    · have hn : tag y ∈ ({tag x}ᶜ : Set ℝ) := fun h' => h (tag_inj h')
      filter_upwards [near_p y i y.property isClosed_singleton.isOpen_compl hn] with e he
      exact ⟨iff_of_false (fun he' => he.2.2.2 x he' rfl) h,fun h' => (h h').elim⟩

theorem near_inside {d : D} {U : Set ℝ} (ho : IsOpen U) (h : inside d U) :
    ∀ᶠ e in 𝓝 d, inside e U := by
  rcases edge_or_pt d with hd|⟨y,i,rfl⟩
  · filter_upwards [near_edge hd] with e he
    exact he.symm ▸ h
  · filter_upwards [near_p y i y.property ho (h y rfl)] with e he
    exact he.2.2.2

theorem stable_good (s : Set D) (x : K) : ∀ᶠ t in around s, good t x ↔ good s x := by
  by_cases h : good s x
  · have h' : ∀ᶠ t in around s, ∀ e ∈ t, level e ≤ row x → touch e x := by
      apply lift_all
      intro d hd
      rcases le_or_gt (level d) (row x) with hle|hlt
      · filter_upwards [near_touch d x] with e he
        exact fun _ => he.1.mpr (h d hd hle)
      · filter_upwards [near_above hlt] with e he
        exact fun he' => (he.not_ge he').elim
    exact h'.mono fun _ ht => iff_of_true ht h
  · have hh := h
    unfold good at hh
    push Not at hh
    obtain ⟨d,hd,hle,hn⟩ := hh
    have h' : ∀ᶠ e in 𝓝 d, level e ≤ row x ∧ ¬touch e x := by
      filter_upwards [near_down d,near_touch d x] with e he ht
      exact ⟨he.trans hle,fun he' => hn (ht.1.mp he')⟩
    filter_upwards [lift_hit hd h'] with t ht
    obtain ⟨e,he,he',hne⟩ := ht
    exact iff_of_false (fun hg => hne (hg e he he')) h

theorem stable_palette (s : Set D) (x : K) : ∀ᶠ t in around s, palette t x = palette s x := by
  have h (i : Fin 3) : ∀ᶠ t in around s, i ∈ palette t x ↔ i ∈ palette s x := by
    by_cases hi : i ∈ palette s x
    · obtain ⟨d,hd,ht,hh⟩ := hi
      have h' : ∀ᶠ e in 𝓝 d, touch e x ∧ hue e x = i := by
        filter_upwards [near_touch d x] with e he
        exact ⟨he.1.mpr ht,(he.2 ht).trans hh⟩
      filter_upwards [lift_hit hd h'] with t ht'
      exact iff_of_true ht' ⟨d,hd,ht,hh⟩
    · have h' : ∀ᶠ t in around s, ∀ e ∈ t, touch e x → hue e x ≠ i := by
        apply lift_all
        intro d hd
        filter_upwards [near_touch d x] with e he
        intro hte heq
        have htd := he.1.mp hte
        exact hi ⟨d,hd,htd,(he.2 htd).symm.trans heq⟩
      filter_upwards [h'] with t ht
      exact iff_of_false (fun ⟨e,he,hte,hee⟩ => ht e he hte hee) hi
  filter_upwards [Filter.eventually_all.mpr h] with t ht
  exact Set.ext ht

theorem stable_eligible (s : Set D) (d : D) :
    ∀ᶠ t in around s, eligible t d = eligible s d := by
  have hfin : {x | touch d x}.Finite := by
    cases d with
    | p x _ => exact (finite_singleton x).subset fun _ h => (show x = _ from h).symm
    | link x y _ _ _ _ _ =>
      refine ((finite_singleton y).insert x).subset ?_
      rintro z (rfl|rfl) <;> simp
  filter_upwards [(Filter.eventually_all_finite hfin).mpr (fun x _ => stable_good s x)] with t ht
  ext x
  exact ⟨fun h => ⟨h.1,(ht x h.1).mp h.2⟩,fun h => ⟨h.1,(ht x h.1).mpr h.2⟩⟩

end Fan388


open Set Topology Filter
namespace Fan388
open D

theorem early_filtered {s : Set D} {d : D} (he : edge d) {A : D → Prop}
    (ha : ∀ u, ∀ᶠ v in 𝓝 u, A v ↔ A u)
    (h : early {u | u ∈ s ∧ A u} d) :
    ∀ᶠ t in around s, early {u | u ∈ t ∧ A u} d := by
  have h' : ∀ᶠ t in around s, ∀ v ∈ t, A v →
      level d ≤ level v ∧ (level d = level v → ¬WellOrderingRel v d) := by
    apply lift_all
    intro u hu
    by_cases hau : A u
    · have hp := h.2 u ⟨hu,hau⟩
      rcases edge_or_pt u with hedge | ⟨x,i,rfl⟩
      · filter_upwards [near_edge hedge] with v hv
        exact fun _ => hv.symm ▸ hp
      · have hlt := lt_of_le_of_ne hp.1 (level_edge_ne he x)
        filter_upwards [near_above hlt] with v hv
        exact fun _ => ⟨hv.le,fun e => (hv.ne e).elim⟩
    · filter_upwards [ha u] with v hv
      exact fun h' => (hau (hv.mp h')).elim
  filter_upwards [edge_stays h.1.1 he,h'] with t ht ht'
  exact ⟨⟨ht,h.1.2⟩,fun u hu => ht' u hu.1 hu.2⟩

theorem early_edge {s : Set D} {d : D} (he : edge d) (h : early s d) :
    ∀ᶠ t in around s, early t d := by
  have h' := early_filtered (s := s) (A := fun _ => True) he
    (fun _ => Eventually.of_forall fun _ => Iff.rfl)
  simpa only [and_true,ofPred_mem_eq] using h' (by simpa only [and_true,ofPred_mem_eq] using h)

theorem near_group (s : Set D) (x : K) (u : D) :
    ∀ᶠ v in 𝓝 u, (touch v x ∧ hue v x = pick (palette s x)) ↔
      (touch u x ∧ hue u x = pick (palette s x)) := by
  filter_upwards [near_touch u x] with v hv
  exact ⟨fun h => ⟨hv.1.mp h.1,(hv.2 (hv.1.mp h.1)).symm.trans h.2⟩,
    fun h => ⟨hv.1.mpr h.1,(hv.2 h.1).trans h.2⟩⟩

theorem group_subset {s : Set D} {x : K} {U : Set D} (ho : IsOpen U) (h : groupAt s x ⊆ U) :
    ∀ᶠ t in around s, groupAt t x ⊆ U := by
  have h' : ∀ᶠ t in around s, ∀ v ∈ t, (touch v x ∧ hue v x = pick (palette s x)) → v ∈ U := by
    apply lift_all
    intro u hu
    by_cases ht : touch u x ∧ hue u x = pick (palette s x)
    · filter_upwards [ho.mem_nhds (h (show u ∈ groupAt s x from ⟨hu,ht⟩))] with v hv
      exact fun _ => hv
    · filter_upwards [near_group s x u] with v hv
      exact fun h' => (ht (hv.mp h')).elim
  filter_upwards [stable_palette s x,h'] with t ht ht'
  intro v hv
  exact ht' v hv.1 ⟨hv.2.1,hv.2.2.trans (congrArg pick ht)⟩

theorem early_group {s : Set D} {x : K} {e : D} (h : early (groupAt s x) e)
    {U : Set D} (ho : IsOpen U) (he : e ∈ U) :
    ∀ᶠ t in around s, ∀ v, early (groupAt t x) v → v ∈ U := by
  rcases edge_or_pt e with he'|⟨y,i,rfl⟩
  · have h' := early_filtered (s := s) he' (near_group s x) h
    filter_upwards [stable_palette s x,h'] with t ht ht'
    intro v hv
    unfold groupAt at hv
    rw [ht] at hv
    exact early_unique ht' hv ▸ he
  · have heq : y = x := h.1.2.1
    subst y
    have hsub : groupAt s x ⊆ U := by
      intro v hv
      have hv' := (h.2 v hv).1
      have eq : level v = row x := le_antisymm (level_le hv.2.1) hv'
      obtain ⟨j,rfl⟩ := row_eq eq
      have hji : j = i := hv.2.2.trans h.1.2.2.symm
      exact hji.symm ▸ he
    filter_upwards [group_subset ho hsub] with t ht
    exact fun _ hv => ht hv.1

theorem edge_cont {s : Set D} {d e : D} (he : edge d) (hd : early s d)
    (hs : outcome s e) {U : Set D} (ho : IsOpen U) (hu : e ∈ U) :
    ∀ᶠ t in around s, ∀ v, outcome t v → v ∈ U := by
  obtain ⟨d',hd',hp⟩ := hs
  have heq := early_unique hd hd'
  subst d'
  rcases hp with ⟨h0,rfl⟩ | ⟨x,hx,hg⟩
  · filter_upwards [early_edge he hd,stable_eligible s e] with t ht ht'
    rintro v ⟨u,hh,hv⟩
    have eq := early_unique ht hh
    subst u
    rcases hv with ⟨_,rfl⟩|⟨y,hy,_⟩
    · exact hu
    · have he' := hy.1
      rw [ht',h0] at he'
      exact (notMem_empty _ he').elim
  · filter_upwards [early_edge he hd,stable_eligible s d,early_group hg ho hu] with t ht ht' hG
    rintro v ⟨u,hh,hv⟩
    have eq := early_unique ht hh
    subst u
    rw [ht'] at hv
    rcases hv with ⟨h0,_⟩|⟨y,hy,hy'⟩
    · have he' := hx.1
      rw [h0] at he'
      exact (notMem_empty _ he').elim
    · have eq' := hx.unique hy
      subst y
      exact hG v hy'

end Fan388


open Set Topology Filter
namespace Fan388
open D

theorem separate_support {d : D} {x : K} (h : ¬touch d x) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ tag x ∈ U ∧ inside d V ∧ Disjoint U V := by
  cases d with
  | p y _ =>
    have hne : tag x ≠ tag y := fun h' => h (tag_inj h').symm
    obtain ⟨U,V,ho,ho',hx,hy,hd⟩ := t2_separation hne
    refine ⟨U,V,ho,ho',hx,?_,hd⟩
    intro z hz
    exact (show y = z from hz) ▸ hy
  | link y z _ _ _ _ _ =>
    have hne : tag x ≠ tag y := fun h' => h (Or.inl (tag_inj h').symm)
    have hne' : tag x ≠ tag z := fun h' => h (Or.inr (tag_inj h').symm)
    obtain ⟨U,V,ho,ho',hx,hy,hd⟩ := t2_separation hne
    obtain ⟨U',V',hp,hp',hx',hz,hd'⟩ := t2_separation hne'
    refine ⟨U ∩ U',V ∪ V',ho.inter hp,ho'.union hp',⟨hx,hx'⟩,?_,disjoint_left.mpr ?_⟩
    · rintro w (rfl|rfl)
      · exact Or.inl hy
      · exact Or.inr hz
    · rintro a ⟨ha,ha'⟩ (hb|hb')
      · exact disjoint_left.mp hd ha hb
      · exact disjoint_left.mp hd' ha' hb'

theorem center_good {s : Set D} {x : K} {i : Fin 3} (h : early s (p x i)) : good s x := by
  intro d hd hr
  have h' : row x ≤ level d := (h.2 d hd).1
  obtain ⟨j,rfl⟩ := row_eq (le_antisymm hr h')
  rfl

theorem same_fan {s : Set D} {x : K} {i : Fin 3} (h : early s (p x i)) :
    ∀ᶠ t in around s, ∀ y : K, x ≤ y → good t y → ∀ e ∈ t, touch e y → touch e x := by
  have hg := center_good h
  let tail : Set D := {d | d ∈ s ∧ row x < level d}
  rcases tail.eq_empty_or_nonempty with he | he
  · have hh : ∀ᶠ t in around s, ∀ e ∈ t, touch e x := by
      apply lift_all
      intro d hd
      have hr : level d ≤ row x := by
        by_contra! hlt
        have h' : d ∈ tail := ⟨hd,hlt⟩
        rw [he] at h'
        exact notMem_empty d h'
      filter_upwards [near_touch d x] with e ht
      exact ht.1.mpr (hg d hd hr)
    filter_upwards [hh] with t ht
    exact fun _ _ _ e he _ => ht e he
  obtain ⟨d,hd⟩ := early_exists he
  have hlt : row x < level d := hd.1.2
  have hn : ¬touch d x := fun ht => hlt.not_ge (level_le ht)
  obtain ⟨U,V,ho,ho',hx,hv,hdis⟩ := separate_support hn
  have low : ∀ᶠ t in around s, ∃ b ∈ t, level b ≤ row x ∧ inside b U := by
    apply lift_hit h.1
    filter_upwards [near_p x i x.property ho hx] with b hb
    exact ⟨level_le hb.1,hb.2.2.2⟩
  have high : ∀ᶠ t in around s, ∃ b ∈ t, level b ≤ level d ∧ inside b V := by
    apply lift_hit hd.1.1
    exact (near_down d).and (near_inside ho' hv)
  have per : ∀ᶠ t in around s, ∀ e ∈ t, touch e x ∨ level d ≤ level e ∨ inside e V := by
    apply lift_all
    intro u hu
    rcases le_or_gt (level u) (row x) with hr|hr
    · filter_upwards [near_touch u x] with e ht
      exact Or.inl (ht.1.mpr (hg u hu hr))
    have hdu := (hd.2 u ⟨hu,hr⟩).1
    rcases hdu.eq_or_lt with hdu | hdu
    · rcases edge_or_pt u with hu'|⟨z,j,rfl⟩
      · filter_upwards [near_edge hu'] with e he
        exact Or.inr (Or.inl (le_of_eq (hdu.trans (congrArg level he.symm))))
      · obtain ⟨k,rfl⟩ := row_eq (x := z) hdu
        have hinside : inside (p z j) V := hv
        filter_upwards [near_inside ho' hinside] with e he
        exact Or.inr (Or.inr he)
    · filter_upwards [near_above hdu] with e he
      exact Or.inr (Or.inl he.le)
  filter_upwards [low,high,per] with t hlow hhigh ht
  obtain ⟨b,hb,hbr,hbu⟩ := hlow
  obtain ⟨a,ha,har,hav⟩ := hhigh
  intro y hxy hy e he hte
  have htY : tag y ∈ U := hbu _ (hy _ hb (hbr.trans (row_strict.monotone hxy)))
  have hny : tag y ∉ V := disjoint_left.mp hdis htY
  rcases ht e he with h'|h'|h'
  · exact h'
  · exact (hny (hav _ (hy _ ha (har.trans (h'.trans (level_le hte)))))).elim
  · exact (hny (h' _ hte)).elim

theorem center_rules {s : Set D} {x : K} {i : Fin 3} (h : early s (p x i)) :
    ∀ᶠ t in around s, ∀ v, outcome t v → v ∈ groupAt t x := by
  have hg := center_good h
  have hh : ∀ᶠ t in around s, ∃ d ∈ t, touch d x := by
    apply lift_hit h.1
    filter_upwards [near_touch (p x i) x] with e he
    exact he.1.mpr rfl
  filter_upwards [same_fan h,stable_good s x,hh] with t ht h' hh'
  obtain ⟨b,hb,htb⟩ := hh'
  have hG := h'.mpr hg
  rintro v ⟨d,hd,hv⟩
  have hdx : touch d x := hG d hd.1 ((hd.2 b hb).1.trans (level_le htb))
  have hx : x ∈ eligible t d := ⟨hdx,hG⟩
  rcases hv with ⟨h0,_⟩|⟨y,hy,hy'⟩
  · rw [h0] at hx
    exact (notMem_empty _ hx).elim
  have hxy : x ≤ y := hy.2 hx
  rcases hxy.eq_or_lt with hxy|hxy
  · subst y
    exact hy'.1
  · have hgy := hy.1.2
    refine transfer hxy (ht y hxy.le hgy) ?_ hy'.1
    exact fun e he hte => hgy e he ((level_le hte).trans (row_strict hxy).le)

theorem center_cont {s : Set D} {x : K} {i : Fin 3} (h : early s (p x i))
    {e : D} (hs : outcome s e) {U : Set D} (ho : IsOpen U) (hu : e ∈ U) :
    ∀ᶠ t in around s, ∀ v, outcome t v → v ∈ U := by
  have hsub : groupAt s x ⊆ U := by
    obtain ⟨d,hd,hv⟩ := hs
    have heq := early_unique hd h
    subst d
    rcases hv with ⟨h0,_⟩|⟨y,hy,hy'⟩
    · have hx : x ∈ eligible s (p x i) := ⟨rfl,center_good h⟩
      rw [h0] at hx
      exact (notMem_empty _ hx).elim
    · have hxy : x = y := hy.1.1
      subst y
      intro v hv'
      obtain ⟨j,rfl⟩ := row_eq (le_antisymm (level_le hv'.2.1) (h.2 v hv'.1).1)
      obtain ⟨k,rfl⟩ := row_eq (le_antisymm (level_le hy'.1.2.1) (h.2 e hy'.1.1).1)
      have hjk : j = k := hv'.2.2.trans hy'.1.2.2.symm
      exact hjk.symm ▸ hu
  filter_upwards [center_rules h,group_subset ho hsub] with t ht ht'
  exact fun v hv => ht' (ht v hv)

end Fan388


open Set Topology Filter
namespace Fan388
open D

theorem whole_choice :
    ∃ f : Set D → D, (letI := TopologicalSpace.vietoris D
      ContinuousOn f {s | s.Nonempty} ∧ ∀ s : Set D, s.Nonempty → f s ∈ s) := by
  classical
  let := TopologicalSpace.vietoris D
  let f (s : Set D) := if h : s.Nonempty then (outcome_exists h).choose else Classical.choice inferInstance
  have hf (s : Set D) (h : s.Nonempty) : outcome s (f s) := by
    unfold f
    rw [dite_eq_left h]
    exact (outcome_exists h).choose_spec
  refine ⟨f,?_,fun s hs => outcome_mem (hf s hs)⟩
  intro s hs
  apply Filter.tendsto_def.mpr
  intro W hw
  obtain ⟨U,hsub,ho,hu⟩ := mem_nhds_iff.mp hw
  obtain ⟨d,hd⟩ := early_exists hs
  have ht : ∀ᶠ t in around s, ∀ v, outcome t v → v ∈ U := by
    rcases edge_or_pt d with he|⟨x,i,rfl⟩
    · exact edge_cont he hd (hf s hs) ho hu
    · exact center_cont hd (hf s hs) ho hu
  have hu' : {t : Set D | ∀ v, outcome t v → v ∈ U} ∈ 𝓝 s := ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu',self_mem_nhdsWithin] with t ht' hne
  exact hsub (ht' (f t) (hf t hne))

theorem closed_choice :
    ∃ f : Set D → D, (letI := TopologicalSpace.vietoris D
      ContinuousOn f {s | s.Nonempty ∧ IsClosed s} ∧
      ∀ s ∈ {s : Set D | s.Nonempty ∧ IsClosed s}, f s ∈ s) := by
  let := TopologicalSpace.vietoris D
  obtain ⟨f,hc,hf⟩ := whole_choice
  exact ⟨f,hc.mono (fun _ h => h.1),fun s hs => hf s hs.1⟩

end Fan388

open Fan388
theorem Conjectures.Cuts.Refutec6a9da153381d040b6983ba2 : ¬ (by
  classical
  exact
    ∀ (X : Type) (t : TopologicalSpace X), Infinite X → T2Space X →
          (∃ f : Set X → X, (letI := TopologicalSpace.vietoris X; ContinuousOn f ({s : Set X | s.Nonempty ∧ IsClosed s}) ∧ ∀ s ∈ ({s : Set X | s.Nonempty ∧ IsClosed s}), f s ∈ s)) → (∃ _ : LinearOrder X, t ≤ Preorder.topology X ∧ ∀ s ∈ {s : Set X | s.Nonempty ∧ IsClosed s}, ∃ x, IsLeast s x)) := by
  intro h
  obtain ⟨ord,ht,_⟩ := h D Fan388.top infinite_D hausdorff closed_choice
  exact no_order ord ht
