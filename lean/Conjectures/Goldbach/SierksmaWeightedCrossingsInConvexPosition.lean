import Mathlib
import Conjectures.Goldbach.SierksmaTenBlockShapesAndUniqueCenter

/-
The proof counts only crossings of diagonals that leave at least three
other vertices on each side. There are fifteen such diagonals and seventy
pairs of them that cross. At each crossing we count completions into
triangles by testing orientations of pairs of the six unused points.

Along each diagonal we record the order of its intersections with all
transverse chords. The order refines the rectangular order given by
the two arcs of the decagon. Two further comparisons follow from a
cyclic relabelling. The local score of an intersection is half its
completion count plus a correction, with opposite corrections on the
two diagonals. Every finite table below is checked by the kernel.
The table bounds sum to thirty-six and each crossing is counted twice.

The block shape lemma is used through the verified community theorem
SierksmaTenBlockShapesAndUniqueCenter.
-/

noncomputable section
namespace Decagon

abbrev V := Fin 10
abbrev Pt := ℝ × ℝ

def det (u v : Pt) := u.1*v.2-u.2*v.1

def orient (x y z : Pt) := det (y-x) (z-x)

lemma mem_span_of_orient_eq_zero {a b c : Pt} (hab : a ≠ b) (h : orient a b c = 0) :
    c ∈ affineSpan ℝ ({a,b} : Set Pt) := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  simp only [orient,det,Prod.fst_sub,Prod.snd_sub] at h
  by_cases hx : b.1 - a.1 = 0
  · have hy : b.2 - a.2 ≠ 0 := fun hy =>
      hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
    refine ⟨(c.2-a.2)/(b.2-a.2),?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    · rw [hx,mul_zero,zero_add]
      rw [hx,zero_mul,zero_sub,neg_eq_zero] at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)).symm
    · rw [div_mul_cancel₀ _ hy,sub_add_cancel]
  · refine ⟨(c.1-a.1)/(b.1-a.1),?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    · rw [div_mul_cancel₀ _ hx,sub_add_cancel]
    · rw [div_mul_eq_mul_div,←eq_sub_iff_add_eq,div_eq_iff hx]
      linarith

lemma orient_ne_zero (P : V → Pt) (hinj : Function.Injective P)
    (hgen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      P i ∉ affineSpan ℝ ({P j,P k} : Set Pt))
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orient (P i) (P j) (P k) ≠ 0 :=
  fun h => hgen k i j hik.symm hjk.symm hij
    (mem_span_of_orient_eq_zero (hinj.ne hij) h)

lemma convex_three {S : Set Pt} (hs : Convex ℝ S)
    {x y z : Pt} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a+b+c = 1) :
    a • x + b • y + c • z ∈ S := by
  have h := hs.sum_mem (t := Finset.univ) (w := ![a,b,c]) (z := ![x,y,z])
    (by intro i _; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_succ,←add_assoc] using habc)
    (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_succ,←add_assoc] using h

lemma mem_convex_of_orient {S : Set Pt} (hs : Convex ℝ S)
    {x y z t : Pt} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hd : 0 < orient x y z) (ha : 0 ≤ orient y z t) (hb : 0 ≤ orient z x t)
    (hc : 0 ≤ orient x y t) : t ∈ S := by
  have he : orient y z t + orient z x t + orient x y t = orient x y z := by
    simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
    ring
  have h := convex_three hs hx hy hz (div_nonneg ha hd.le) (div_nonneg hb hd.le)
    (div_nonneg hc hd.le) (by rw [←add_div,←add_div,he,div_self hd.ne'])
  convert h using 1
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals
    field_simp
    simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
    ring

lemma exists_projection (P : V → Pt) (hinj : Function.Injective P) :
    ∃ a : ℝ, Function.Injective fun i => (P i).2 + a*(P i).1 := by
  let bad := fun ij : V × V => ((P ij.2).2 - (P ij.1).2)/((P ij.1).1 - (P ij.2).1)
  obtain ⟨a,ha⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨a,?_⟩
  intro i j h
  dsimp only at h
  by_cases he : (P i).1 = (P j).1
  · apply hinj
    rw [he] at h
    exact Prod.ext he (add_right_cancel h)
  · exfalso
    apply ha
    refine ⟨(i,j),?_⟩
    unfold bad
    dsimp only
    rw [div_eq_iff (sub_ne_zero.mpr he)]
    linarith

lemma cyclic_order (P : V → Pt) (hinj : Function.Injective P)
    (hgen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      P i ∉ affineSpan ℝ ({P j,P k} : Set Pt))
    (hext : ∀ i, P i ∉ convexHull ℝ (P '' {j | j ≠ i})) :
    ∃ σ : Equiv.Perm V, ∀ i j k, i < j → j < k →
      0 < orient (P (σ i)) (P (σ j)) (P (σ k)) := by
  classical
  obtain ⟨a,ha⟩ := exists_projection P hinj
  let H := fun i => (P i).2 + a*(P i).1
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ H Finset.univ_nonempty
  have hp (i : V) (hi : i ≠ o) : 0 < H i - H o :=
    sub_pos.mpr (lt_of_le_of_ne (ho i (Finset.mem_univ _)) (ha.ne hi.symm))
  let f := fun i : V => if i = o then (⊥ : WithBot ℝ)
    else ↑(((P o).1-(P i).1)/(H i-H o))
  let σ := Tuple.sort f
  have hm (i j : V) (hij : i < j) : f (σ i) ≤ f (σ j) :=
    Tuple.monotone_sort f hij.le
  have hj (i j : V) (hij : i < j) : σ j ≠ o := by
    intro h
    have hi : σ i ≠ o := h ▸ σ.injective.ne hij.ne
    have ht := hm i j hij
    simp [f,h,hi] at ht
  have hpos (i j : V) (hij : i < j) (hi : σ i ≠ o) :
      0 < orient (P o) (P (σ i)) (P (σ j)) := by
    have hj' := hj i j hij
    have hn := orient_ne_zero P hinj hgen hi.symm hj'.symm (σ.injective.ne hij.ne)
    have ht := hm i j hij
    simp only [f,ite_eq_right hi,ite_eq_right hj',WithBot.coe_le_coe] at ht
    have ht' := (div_le_div_iff₀ (hp _ hi) (hp _ hj')).mp ht
    apply lt_of_le_of_ne _ hn.symm
    unfold H at ht'
    simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
    linarith
  refine ⟨σ,fun i j k hij hjk => ?_⟩
  have hj' := hj i j hij
  have ht := hpos j k hjk hj'
  by_cases hi : σ i = o
  · rwa [hi]
  have hu := hpos i j hij hi
  have hv := hpos i k (hij.trans hjk) hi
  by_contra! hn
  apply hext (σ j)
  have hmem (q : V) (hq : q ≠ σ j) :
      P q ∈ convexHull ℝ (P '' {t | t ≠ σ j}) :=
    subset_convexHull ℝ _ ⟨q,hq,rfl⟩
  refine mem_convex_of_orient (convex_convexHull ℝ _) (hmem o hj'.symm)
    (hmem _ (σ.injective.ne hij.ne)) (hmem _ (σ.injective.ne hjk.ne.symm)) hv ?_ ?_ hu.le
  · simp only [orient,det,Prod.fst_sub,Prod.snd_sub] at hn ⊢
    linarith
  · simp only [orient,det,Prod.fst_sub,Prod.snd_sub] at ht ⊢
    linarith

end Decagon
end

noncomputable section
namespace Decagon

variable {a b c d u v x : Pt}

lemma orient_rotate (a b c : Pt) : orient a b c = orient b c a := by
  simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
  ring

lemma orient_flip (a b c : Pt) : orient a b c = -orient b a c := by
  simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
  ring

lemma orient_swap (a b c : Pt) : orient a b c = -orient a c b := by
  simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
  ring

lemma orient_lineMap (u v a b : Pt) (t : ℝ) :
    orient u v (AffineMap.lineMap a b t) = (1-t)*orient u v a + t*orient u v b := by
  rw [AffineMap.lineMap_apply_module]
  simp only [orient,det,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma orient_eq_zero_of_span (h : x ∈ affineSpan ℝ ({a,b} : Set Pt)) : orient a b x = 0 := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [orient_lineMap]
  simp [orient,det,mul_comm]

lemma span_of_hull_pair (h : x ∈ convexHull ℝ ({a,b} : Set Pt)) :
    x ∈ affineSpan ℝ ({a,b} : Set Pt) := by
  rw [convexHull_pair,segment_eq_image_lineMap] at h
  obtain ⟨t,_,ht⟩ := h
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,ht⟩

lemma orient_pos_of_openSegment (hx : x ∈ openSegment ℝ a b)
    (ha : 0 ≤ orient u v a) (hb : 0 ≤ orient u v b)
    (hp : 0 < orient u v a ∨ 0 < orient u v b) : 0 < orient u v x := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hx
  rw [orient_lineMap]
  rcases hp with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') h) (mul_nonneg ht.le hb)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) ha) (mul_pos ht h)

structure Quad (a b c d : Pt) : Prop where
  abc : 0 < orient a b c
  abd : 0 < orient a b d
  acd : 0 < orient a c d
  bcd : 0 < orient b c d

def meet (a b c d : Pt) : Pt :=
  AffineMap.lineMap a c (orient b d a / (orient b d a - orient b d c))

namespace Quad

lemma rotate (h : Quad a b c d) : Quad b c d a :=
  ⟨h.bcd,(orient_rotate a b c) ▸ h.abc,(orient_rotate a b d) ▸ h.abd,
    (orient_rotate a c d) ▸ h.acd⟩

lemma pos_left (h : Quad a b c d) : 0 < orient b d a := h.rotate.acd

lemma neg_right (h : Quad a b c d) : orient b d c < 0 := by
  rw [orient_swap]
  exact neg_neg_of_pos h.bcd

lemma denom_pos (h : Quad a b c d) : 0 < orient b d a - orient b d c :=
  sub_pos.mpr (h.neg_right.trans h.pos_left)

lemma denom (a b c d : Pt) :
    orient b d a - orient b d c = orient a b c + orient a c d := by
  simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
  ring

lemma cross (h : Quad a b c d) :
    ∃ t s : ℝ, t ∈ Set.Ioo (0:ℝ) 1 ∧ s ∈ Set.Ioo (0:ℝ) 1 ∧
      AffineMap.lineMap a c t = meet a b c d ∧ AffineMap.lineMap b d s = meet a b c d := by
  let D := orient b d a - orient b d c
  have hd : 0 < D := h.denom_pos
  refine ⟨orient b d a / D, orient a b c / D,
    ⟨div_pos h.pos_left hd,(div_lt_one hd).mpr (by dsimp [D]; linarith [h.neg_right])⟩,
    ⟨div_pos h.abc hd,(div_lt_one hd).mpr (by dsimp [D]; rw [denom]; exact lt_add_of_pos_right _ h.acd)⟩,
    rfl,?_⟩
  change AffineMap.lineMap b d (orient a b c / D) = AffineMap.lineMap a c (orient b d a / D)
  rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module']
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals
    field_simp
    simp only [D,orient,det,Prod.fst_sub,Prod.snd_sub]
    ring

lemma open_left (h : Quad a b c d) : meet a b c d ∈ openSegment ℝ a c := by
  obtain ⟨t,_,ht,_,he,_⟩ := h.cross
  exact he ▸ lineMap_mem_openSegment ℝ a c ht

lemma open_right (h : Quad a b c d) : meet a b c d ∈ openSegment ℝ b d := by
  obtain ⟨_,s,_,hs,_,he⟩ := h.cross
  exact he ▸ lineMap_mem_openSegment ℝ b d hs

lemma left (h : Quad a b c d) : meet a b c d ∈ convexHull ℝ ({a,c} : Set Pt) := by
  rw [convexHull_pair]
  exact openSegment_subset_segment _ _ _ h.open_left

lemma right (h : Quad a b c d) : meet a b c d ∈ convexHull ℝ ({b,d} : Set Pt) := by
  rw [convexHull_pair]
  exact openSegment_subset_segment _ _ _ h.open_right

lemma unique_span (h : Quad a b c d) (hx : x ∈ affineSpan ℝ ({a,c} : Set Pt))
    (hy : x ∈ affineSpan ℝ ({b,d} : Set Pt)) : x = meet a b c d := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  have ht := orient_eq_zero_of_span hy
  rw [orient_lineMap] at ht
  unfold meet
  apply congrArg (AffineMap.lineMap a c : ℝ → Pt)
  rw [eq_div_iff h.denom_pos.ne']
  linarith

lemma unique (h : Quad a b c d) (hx : x ∈ convexHull ℝ ({a,c} : Set Pt))
    (hy : x ∈ convexHull ℝ ({b,d} : Set Pt)) : x = meet a b c d :=
  h.unique_span (span_of_hull_pair hx) (span_of_hull_pair hy)

lemma meet_rotate (h : Quad a b c d) : meet b c d a = meet a b c d := by
  apply h.unique _ h.rotate.left
  rw [Set.pair_comm]
  exact h.rotate.right

end Quad

lemma cross_ne_zero (P : V → Pt) (hinj : Function.Injective P)
    (htriple : ∀ σ : Fin 6 → V, Function.Injective σ →
      ¬ ∃ y : Pt, y ∈ affineSpan ℝ ({P (σ 0), P (σ 1)} : Set Pt) ∧
        y ∈ affineSpan ℝ ({P (σ 2), P (σ 3)} : Set Pt) ∧
        y ∈ affineSpan ℝ ({P (σ 4), P (σ 5)} : Set Pt))
    {i j k l u v : V} (h : Quad (P i) (P j) (P k) (P l))
    (hn : Function.Injective ![i,j,k,l,u,v]) :
    orient (P u) (P v) (meet (P i) (P j) (P k) (P l)) ≠ 0 := by
  intro he
  have huv : u ≠ v := hn.ne (show (4:Fin 6) ≠ 5 by decide)
  let τ := Equiv.swap (1:Fin 6) 2
  apply htriple (![i,j,k,l,u,v] ∘ τ) (hn.comp τ.injective)
  exact ⟨_,span_of_hull_pair h.left,span_of_hull_pair h.right,
    mem_span_of_orient_eq_zero (hinj.ne huv) he⟩

lemma Quad.pos_of_same_left (h : Quad a b c d)
    (ha : 0 < orient u v a) (hc : 0 < orient u v c) :
    0 < orient u v (meet a b c d) :=
  orient_pos_of_openSegment h.open_left ha.le hc.le (.inl ha)

lemma Quad.pos_of_same_right (h : Quad a b c d)
    (hb : 0 < orient u v b) (hd : 0 < orient u v d) :
    0 < orient u v (meet a b c d) :=
  orient_pos_of_openSegment h.open_right hb.le hd.le (.inl hb)

lemma convex_nonneg_orient (u v : Pt) : Convex ℝ {x : Pt | 0 ≤ orient u v x} := by
  intro x hx y hy t s ht hs hts
  change 0 ≤ orient u v x at hx
  change 0 ≤ orient u v y at hy
  change 0 ≤ orient u v (t • x + s • y)
  have he : t = 1-s := by linarith
  rw [he,←AffineMap.lineMap_apply_module,orient_lineMap,←he]
  exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hs hy)

lemma triangle_nonneg (h : 0 < orient a b c)
    (hx : x ∈ convexHull ℝ ({a,b,c} : Set Pt)) : 0 ≤ orient a b x := by
  have hi : ({a,b,c} : Set Pt) ⊆ {t : Pt | 0 ≤ orient a b t} := by
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    change 0 ≤ orient a b t
    rcases ht with rfl|rfl|rfl
    · simp [orient,det]
    · simp [orient,det,mul_comm]
    · exact h.le
  exact convexHull_min hi (convex_nonneg_orient a b) hx

lemma triangle_iff (h : 0 < orient a b c)
    (hab : orient a b x ≠ 0) (hbc : orient b c x ≠ 0) (hca : orient c a x ≠ 0) :
    x ∈ convexHull ℝ ({a,b,c} : Set Pt) ↔
      0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x := by
  have hr : 0 < orient b c a := (orient_rotate a b c) ▸ h
  have hr' : 0 < orient c a b := (orient_rotate b c a) ▸ hr
  constructor
  · intro hx
    have e : ({a,b,c} : Set Pt) = {b,c,a} := by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    have f : ({a,b,c} : Set Pt) = {c,a,b} := by ext; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
    exact ⟨lt_of_le_of_ne (triangle_nonneg h hx) hab.symm,
      lt_of_le_of_ne (triangle_nonneg hr (e ▸ hx)) hbc.symm,
      lt_of_le_of_ne (triangle_nonneg hr' (f ▸ hx)) hca.symm⟩
  · rintro ⟨ha,hb,hc⟩
    have hs := subset_convexHull ℝ ({a,b,c} : Set Pt)
    exact mem_convex_of_orient (convex_convexHull ℝ _) (hs (by simp : a ∈ ({a,b,c} : Set Pt)))
      (hs (by simp : b ∈ ({a,b,c} : Set Pt))) (hs (by simp : c ∈ ({a,b,c} : Set Pt)))
      h hb.le hc.le ha.le

/-- Determinant of the three directed lines ab, cd, uv. -/
def tri (a b c d u v : Pt) : ℝ :=
  orient c d a * orient u v b - orient c d b * orient u v a

lemma tri_flip1 (a b c d u v : Pt) : tri b a c d u v = -tri a b c d u v := by
  unfold tri
  ring

lemma tri_flip2 (a b c d u v : Pt) : tri a b d c u v = -tri a b c d u v := by
  unfold tri
  rw [orient_flip d c a,orient_flip d c b]
  ring

lemma tri_flip3 (a b c d u v : Pt) : tri a b c d v u = -tri a b c d u v := by
  unfold tri
  rw [orient_flip v u a,orient_flip v u b]
  ring

lemma tri_swap23 (a b c d u v : Pt) : tri a b u v c d = -tri a b c d u v := by
  unfold tri
  ring

lemma tri_swap12 (a b c d u v : Pt) : tri c d a b u v = -tri a b c d u v := by
  simp only [tri,orient,det,Prod.fst_sub,Prod.snd_sub]
  ring

lemma tri_rotate (a b c d u v : Pt) : tri c d u v a b = tri a b c d u v := by
  rw [tri_swap23 c d a b u v,tri_swap12 a b c d u v,neg_neg]

lemma Quad.tri_eq (h : Quad a b c d) (u v : Pt) :
    tri a c b d u v = (orient b d a - orient b d c) * orient u v (meet a b c d) := by
  have hn := h.denom_pos.ne'
  unfold tri meet
  rw [orient_lineMap]
  field_simp
  ring

lemma Quad.sign (h : Quad a b c d) {u v : Pt} :
    0 < orient u v (meet a b c d) ↔ 0 < tri a c b d u v := by
  rw [h.tri_eq,mul_pos_iff_of_pos_left h.denom_pos]

end Decagon
end

noncomputable section
namespace Decagon

abbrev Edge := V × V
abbrev Signs := Edge → Edge → Edge → Bool

def around (a b c : V) : Bool :=
  decide ((a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b))

def across (c p : Edge) : Bool :=
  around c.1 p.1 c.2 && around c.1 c.2 p.2

lemma across_iff {c p : Edge} : across c p = true ↔
    (c.1 < p.1 ∧ p.1 < c.2 ∧ c.2 < p.2) ∨
    (p.1 < c.2 ∧ c.2 < p.2 ∧ p.2 < c.1) ∨
    (c.2 < p.2 ∧ p.2 < c.1 ∧ c.1 < p.1) ∨
    (p.2 < c.1 ∧ c.1 < p.1 ∧ p.1 < c.2) := by
  simp only [across,around,Bool.and_eq_true,decide_eq_true_eq,Fin.lt_def]
  omega

structure Frame where
  P : V → Pt
  e : Equiv.Perm V
  inj : Function.Injective P
  col : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      P i ∉ affineSpan ℝ ({P j,P k} : Set Pt)
  conc : ∀ σ : Fin 6 → V, Function.Injective σ →
      ¬ ∃ y : Pt, y ∈ affineSpan ℝ ({P (σ 0), P (σ 1)} : Set Pt) ∧
        y ∈ affineSpan ℝ ({P (σ 2), P (σ 3)} : Set Pt) ∧
        y ∈ affineSpan ℝ ({P (σ 4), P (σ 5)} : Set Pt)
  sorted : ∀ i j k : V, i < j → j < k → 0 < orient (P (e i)) (P (e j)) (P (e k))

namespace Frame

variable (d : Frame)

def pt (i : V) := d.P (d.e i)

def atCross (c p : Edge) := meet (d.pt c.1) (d.pt p.1) (d.pt c.2) (d.pt p.2)

def signs (c p q : Edge) : Bool :=
  decide (0 < tri (d.pt c.1) (d.pt c.2) (d.pt p.1) (d.pt p.2) (d.pt q.1) (d.pt q.2))

lemma pt_inj : Function.Injective d.pt := d.inj.comp d.e.injective

lemma pos {i j k : V} (h : around i j k = true) :
    0 < orient (d.pt i) (d.pt j) (d.pt k) := by
  simp only [around,decide_eq_true_eq,Fin.lt_def] at h
  rcases h with ⟨hi,hj⟩|⟨hj,hk⟩|⟨hk,hi⟩
  · exact d.sorted i j k hi hj
  · rw [orient_rotate]
    exact d.sorted j k i hj hk
  · rw [←orient_rotate]
    exact d.sorted k i j hk hi

lemma neg {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : around i j k = false) : orient (d.pt i) (d.pt j) (d.pt k) < 0 := by
  rw [orient_flip]
  apply neg_neg_of_pos
  apply d.pos
  simp only [around,decide_eq_true_eq,decide_eq_false_iff_not,Fin.lt_def,ne_eq,Fin.ext_iff] at h hij hik hjk ⊢
  omega

lemma quad {c p : Edge} (h : across c p = true) :
    Quad (d.pt c.1) (d.pt p.1) (d.pt c.2) (d.pt p.2) := by
  simp only [across_iff,Fin.lt_def] at h
  constructor <;> apply d.pos <;> simp only [around,decide_eq_true_eq,Fin.lt_def] <;> omega

lemma ne_zero {c p q : Edge} (h : across c p = true)
    (hn : Function.Injective ![c.1,p.1,c.2,p.2,q.1,q.2]) :
    orient (d.pt q.1) (d.pt q.2) (d.atCross c p) ≠ 0 := by
  have he : ![d.e c.1,d.e p.1,d.e c.2,d.e p.2,d.e q.1,d.e q.2] =
      d.e ∘ ![c.1,p.1,c.2,p.2,q.1,q.2] := by
    funext i
    fin_cases i <;> rfl
  exact cross_ne_zero d.P d.inj d.conc (d.quad h) (he.symm ▸ d.e.injective.comp hn)

end Frame
end Decagon
end

noncomputable section
namespace Decagon.Frame

variable (d : Frame) {c p q : Edge}

def param (c p : Edge) : ℝ :=
  orient (d.pt p.1) (d.pt p.2) (d.pt c.1) /
    (orient (d.pt p.1) (d.pt p.2) (d.pt c.1) - orient (d.pt p.1) (d.pt p.2) (d.pt c.2))

lemma atCross_eq (c p : Edge) :
    d.atCross c p = AffineMap.lineMap (d.pt c.1) (d.pt c.2) (d.param c p) := rfl

lemma param_mem (h : across c p = true) : d.param c p ∈ Set.Ioo (0:ℝ) 1 := by
  have hq := d.quad h
  refine ⟨div_pos hq.pos_left hq.denom_pos,(div_lt_one hq.denom_pos).mpr ?_⟩
  linarith [hq.neg_right]

lemma param_lt_iff_pos (h : across c q = true) :
    d.param c p < d.param c q ↔ 0 < orient (d.pt q.1) (d.pt q.2) (d.atCross c p) := by
  rw [atCross_eq,orient_lineMap,
    show d.param c q = orient (d.pt q.1) (d.pt q.2) (d.pt c.1) /
      (orient (d.pt q.1) (d.pt q.2) (d.pt c.1) - orient (d.pt q.1) (d.pt q.2) (d.pt c.2)) from rfl,
    lt_div_iff₀ (d.quad h).denom_pos]
  constructor <;> intro ht <;> linarith

lemma param_gt_iff_neg (h : across c q = true) :
    d.param c q < d.param c p ↔ orient (d.pt q.1) (d.pt q.2) (d.atCross c p) < 0 := by
  rw [atCross_eq,orient_lineMap,
    show d.param c q = orient (d.pt q.1) (d.pt q.2) (d.pt c.1) /
      (orient (d.pt q.1) (d.pt q.2) (d.pt c.1) - orient (d.pt q.1) (d.pt q.2) (d.pt c.2)) from rfl,
    div_lt_iff₀ (d.quad h).denom_pos]
  constructor <;> intro ht <;> linarith

lemma param_ne (hp : across c p = true) (hq : across c q = true)
    (hn : Function.Injective ![c.1,p.1,c.2,p.2,q.1,q.2]) :
    d.param c p ≠ d.param c q := by
  rcases lt_or_gt_of_ne (d.ne_zero hp hn) with h|h
  · exact ((d.param_gt_iff_neg hq).mpr h).ne'
  · exact ((d.param_lt_iff_pos hq).mpr h).ne

end Decagon.Frame
end

noncomputable section
namespace Decagon.Frame

variable (d : Frame)

def aligned : Prop :=
  0 < orient (d.pt 3) (d.pt 8) (d.atCross (0,5) (1,6)) ∧
  0 < orient (d.pt 5) (d.pt 0) (d.atCross (2,7) (3,8))

lemma around_add (i j k l : V) (hjk : j < k) (hkl : k < l) :
    around (i+j) (i+k) (i+l) = true := by
  simp only [around,decide_eq_true_eq,Fin.lt_def,Fin.val_add] at hjk hkl ⊢
  omega

def turn (i : V) : Frame where
  P := d.P
  e := (Equiv.addLeft i).trans d.e
  inj := d.inj
  col := d.col
  conc := d.conc
  sorted := fun j k l hjk hkl => d.pos (around_add i j k l hjk hkl)

lemma turn_pt (i j : V) : (d.turn i).pt j = d.pt (i+j) := rfl

lemma turn_turn (i j : V) : (d.turn i).turn j = d.turn (i+j) := by
  have he : (Equiv.addLeft j).trans ((Equiv.addLeft i).trans d.e) =
      (Equiv.addLeft (i+j)).trans d.e := by
    apply Equiv.ext
    intro k
    change d.e (i+(j+k)) = d.e (i+j+k)
    rw [add_assoc]
  unfold turn
  congr 1

private def starts : Prop := 0 < orient (d.pt 3) (d.pt 8) (d.atCross (0,5) (1,6))

private lemma starts_neg : (d.turn 5).starts ↔ ¬d.starts := by
  have hq : Quad (d.pt 0) (d.pt 1) (d.pt 5) (d.pt 6) :=
    d.quad (c := (0,5)) (p := (1,6)) (by decide)
  have hn := d.ne_zero (c := (0,5)) (p := (1,6)) (q := (3,8)) (by decide) (by decide)
  have he : (d.turn 5).atCross (0,5) (1,6) = d.atCross (0,5) (1,6) :=
    hq.rotate.meet_rotate.trans hq.meet_rotate
  change (0 < orient (d.pt 8) (d.pt 3) ((d.turn 5).atCross (0,5) (1,6))) ↔
    ¬ 0 < orient (d.pt 3) (d.pt 8) (d.atCross (0,5) (1,6))
  rw [he,orient_flip,neg_pos,not_lt]
  exact ⟨fun h => h.le,fun h => lt_of_le_of_ne h hn⟩

private lemma starts_pair : ∃ i : V, (d.turn i).starts ∧ (d.turn (i+2)).starts := by
  by_contra! h
  have opp (i : V) : (d.turn i).starts ↔ ¬ (d.turn (i+2)).starts := by
    refine ⟨h i,?_⟩
    intro ht
    by_contra hn
    have h₁ := (starts_neg (d.turn i)).mpr hn
    have h₂ := (starts_neg (d.turn (i+2))).mpr ht
    rw [turn_turn] at h₁ h₂
    rw [show i+2+5=i+5+2 by ac_rfl] at h₂
    exact h _ h₁ h₂
  have h₀ : (d.turn 0).starts ↔ ¬(d.turn 2).starts := opp 0
  have h₂ : (d.turn 2).starts ↔ ¬(d.turn 4).starts := opp 2
  have h₄ : (d.turn 4).starts ↔ ¬(d.turn 6).starts := opp 4
  have h₆ : (d.turn 6).starts ↔ ¬(d.turn 8).starts := opp 6
  have h₈ : (d.turn 8).starts ↔ ¬(d.turn 0).starts := opp 8
  have he : (d.turn 0).starts ↔ ¬(d.turn 0).starts :=
    h₀.trans ((not_congr h₂).trans (not_not.trans
      (h₄.trans ((not_congr h₆).trans (not_not.trans h₈)))))
  exact iff_not_self he

lemma align : ∃ f : Frame, f.P = d.P ∧ f.aligned := by
  obtain ⟨i,hi,hj⟩ := d.starts_pair
  rw [←turn_turn] at hj
  exact ⟨d.turn i,rfl,hi,hj⟩

end Decagon.Frame
end

noncomputable section
namespace Decagon
open Finset
open scoped Classical


def valid (P : (Fin 10) → (ℝ × ℝ)) (F : (Finset (Finset (Fin 10)))) : Prop :=
  F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
  (∀ i : (Fin 10), ∃! B, B ∈ F ∧ i ∈ B) ∧
  ∃ y : (ℝ × ℝ), ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))

def anchor (F : (Finset (Finset (Fin 10)))) := F.filter (fun B => B.card = 2)
def allValid (P : (Fin 10) → (ℝ × ℝ)) := univ.filter (valid P)
def weight (P : (Fin 10) → (ℝ × ℝ)) (A : (Finset (Finset (Fin 10)))) : ℕ :=
  ((allValid P).filter (fun F => anchor F = A)).card
def numWeight (P : (Fin 10) → (ℝ × ℝ)) (k : ℕ) : ℕ :=
  (((allValid P).image anchor).filter (fun A => weight P A = k)).card

def fixedAnchor (π : (Equiv.Perm (Fin 10))) : (Finset (Finset (Fin 10))) := {{π 0, π 1}, {π 2, π 3}}
def tailIdx (π : (Equiv.Perm (Fin 10))) (i : Fin 6) : (Fin 10) := π (i.natAdd 4)
def splits : Finset (Finset (Fin 6)) := univ.filter (fun S => S.card = 3 ∧ 0 ∈ S)

def encloses (P : (Fin 10) → (ℝ × ℝ)) (π : (Equiv.Perm (Fin 10))) (x : (ℝ × ℝ)) (S : (Finset (Fin 6))) :=
  x ∈ convexHull ℝ ((P ∘ tailIdx π) '' (S : Set (Fin 6)))

private def blockTail (π : (Equiv.Perm (Fin 10))) (S : (Finset (Fin 6))) := S.image (tailIdx π)
private def buildParts (π : (Equiv.Perm (Fin 10))) (S : (Finset (Fin 6))) : (Finset (Finset (Fin 10))) :=
  {{π 0, π 1}, {π 2, π 3}, blockTail π S, blockTail π Sᶜ}

lemma tailIdx_inj (π : (Equiv.Perm (Fin 10))) : Function.Injective (tailIdx π) :=
  π.injective.comp (Fin.natAdd_injective 6 4)

private lemma tailIdx_cases (π : (Equiv.Perm (Fin 10))) (i : (Fin 10)) :
    i = π 0 ∨ i = π 1 ∨ i = π 2 ∨ i = π 3 ∨ ∃ j : Fin 6, i = tailIdx π j := by
  obtain ⟨t,rfl⟩ := π.surjective i
  simp only [tailIdx, Equiv.apply_eq_iff_eq]
  by_cases h : t.val < 4
  · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    tauto
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨t.val-4,by omega⟩, Fin.ext (by
      simp only [Fin.val_natAdd];omega)⟩)))

private lemma mem_blockTail (π : (Equiv.Perm (Fin 10))) (S : (Finset (Fin 6))) (j : Fin 6) :
    tailIdx π j ∈ blockTail π S ↔ j ∈ S := by
  simp only [blockTail,mem_image,(tailIdx_inj π).eq_iff,exists_eq_right]

private lemma tail_not_front (π : (Equiv.Perm (Fin 10))) (S : (Finset (Fin 6))) (i : (Fin 10)) (hi : i.val < 4) :
    π i ∉ blockTail π S := by
  rintro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  have := congrArg Fin.val (π.injective (show π (j.natAdd 4) = π i from e))
  simp only [Fin.val_natAdd] at this
  omega

private lemma tail_not_anchors (π : (Equiv.Perm (Fin 10))) (j : Fin 6) :
    tailIdx π j ∉ ({π 0,π 1} : Finset (Fin 10)) ∧
      tailIdx π j ∉ ({π 2,π 3} : Finset (Fin 10)) := by
  simp only [tailIdx, mem_insert, mem_singleton, Equiv.apply_eq_iff_eq]
  fin_cases j <;> decide

private lemma tail_card (π : (Equiv.Perm (Fin 10))) (S : (Finset (Fin 6))) :
    (blockTail π S).card = S.card := card_image_of_injective _ (tailIdx_inj π)

private lemma mem_hull_tail (P : (Fin 10) → (ℝ × ℝ)) (π : (Equiv.Perm (Fin 10))) (x : (ℝ × ℝ)) (S : (Finset (Fin 6))) :
    x ∈ convexHull ℝ (P '' (blockTail π S : Set (Fin 10))) ↔ encloses P π x S := by
  rw [blockTail,coe_image,Set.image_image]
  rfl

private lemma fixed_distinct (π : (Equiv.Perm (Fin 10))) :
    ({π 0, π 1} : Finset (Fin 10)) ≠ {π 2, π 3} := by
  intro h
  have ha : π 0 ∈ ({π 2, π 3} : Finset (Fin 10)) := h ▸ (by simp : π 0 ∈ ({π 0,π 1} : Finset (Fin 10)))
  simp at ha

private lemma fixed_cards (π : (Equiv.Perm (Fin 10))) :
    ({π 0,π 1} : Finset (Fin 10)).card = 2 ∧ ({π 2,π 3} : Finset (Fin 10)).card = 2 := by
  simp

private lemma build_card (π : (Equiv.Perm (Fin 10))) (S : (Finset (Fin 6))) (h : S.card = 3) :
    (buildParts π S).card = 4 ∧ anchor (buildParts π S) = fixedAnchor π := by
  have h' : Sᶜ.card = 3 := by simp [card_compl,h]
  have hA := (fixed_cards π).1
  have hB := (fixed_cards π).2
  have hC : (blockTail π S).card = 3 := (tail_card π S).trans h
  have hD : (blockTail π Sᶜ).card = 3 := (tail_card π Sᶜ).trans h'
  have neCD : blockTail π S ≠ blockTail π Sᶜ := by
    intro he
    have hh := congrArg (fun Z => tailIdx π 0 ∈ Z) he
    simp [mem_blockTail] at hh
  have neAC : ({π 0,π 1} : Finset (Fin 10)) ≠ blockTail π S := fun e =>
    (by omega : (2:ℕ) ≠ 3) (hA.symm.trans ((congrArg card e).trans hC))
  have neAD : ({π 0,π 1} : Finset (Fin 10)) ≠ blockTail π Sᶜ := fun e =>
    (by omega : (2:ℕ) ≠ 3) (hA.symm.trans ((congrArg card e).trans hD))
  have neBC : ({π 2,π 3} : Finset (Fin 10)) ≠ blockTail π S := fun e =>
    (by omega : (2:ℕ) ≠ 3) (hB.symm.trans ((congrArg card e).trans hC))
  have neBD : ({π 2,π 3} : Finset (Fin 10)) ≠ blockTail π Sᶜ := fun e =>
    (by omega : (2:ℕ) ≠ 3) (hB.symm.trans ((congrArg card e).trans hD))
  constructor
  · simp [buildParts, fixed_distinct, neAC, neAD, neBC, neBD, neCD]
  · have hn : ({blockTail π Sᶜ} : (Finset (Finset (Fin 10)))).filter (fun B => B.card = 2) = ∅ := by
      ext B
      simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,hb⟩
      omega
    simp [anchor,buildParts,fixedAnchor,filter_insert,hA,hB,hC,hn]

private lemma build_unique (π : (Equiv.Perm (Fin 10))) (S : (Finset (Fin 6))) (i : (Fin 10)) :
    ∃! B, B ∈ buildParts π S ∧ i ∈ B := by
  have hmem {B : Finset (Fin 10)} : B ∈ buildParts π S ↔
      B = {π 0,π 1} ∨ B = {π 2,π 3} ∨ B = blockTail π S ∨ B = blockTail π Sᶜ := by
    simp only [buildParts,mem_insert,mem_singleton]
  rcases tailIdx_cases π i with rfl|rfl|rfl|rfl|⟨j,rfl⟩
  · refine ⟨{π 0, π 1},⟨hmem.mpr (.inl rfl),by simp⟩,?_⟩
    rintro B ⟨hB,hi⟩
    rcases hmem.mp hB with rfl|rfl|rfl|rfl
    · rfl
    · simp at hi
    · exact (tail_not_front π S 0 (by decide) hi).elim
    · exact (tail_not_front π Sᶜ 0 (by decide) hi).elim
  · refine ⟨{π 0, π 1},⟨hmem.mpr (.inl rfl),by simp⟩,?_⟩
    rintro B ⟨hB,hi⟩
    rcases hmem.mp hB with rfl|rfl|rfl|rfl
    · rfl
    · simp at hi
    · exact (tail_not_front π S 1 (by decide) hi).elim
    · exact (tail_not_front π Sᶜ 1 (by decide) hi).elim
  · refine ⟨{π 2, π 3},⟨hmem.mpr (.inr (.inl rfl)),by simp⟩,?_⟩
    rintro B ⟨hB,hi⟩
    rcases hmem.mp hB with rfl|rfl|rfl|rfl
    · simp at hi
    · rfl
    · exact (tail_not_front π S 2 (by decide) hi).elim
    · exact (tail_not_front π Sᶜ 2 (by decide) hi).elim
  · refine ⟨{π 2, π 3},⟨hmem.mpr (.inr (.inl rfl)),by simp⟩,?_⟩
    rintro B ⟨hB,hi⟩
    rcases hmem.mp hB with rfl|rfl|rfl|rfl
    · simp at hi
    · rfl
    · exact (tail_not_front π S 3 (by decide) hi).elim
    · exact (tail_not_front π Sᶜ 3 (by decide) hi).elim
  · by_cases hj : j ∈ S
    · refine ⟨blockTail π S, ⟨hmem.mpr (.inr (.inr (.inl rfl))), (mem_blockTail _ _ _).mpr hj⟩,?_⟩
      rintro B ⟨hB,hi⟩
      rcases hmem.mp hB with rfl|rfl|rfl|rfl
      · exact ((tail_not_anchors π j).1 hi).elim
      · exact ((tail_not_anchors π j).2 hi).elim
      · rfl
      · simp [mem_blockTail,hj] at hi
    · refine ⟨blockTail π Sᶜ, ⟨hmem.mpr (.inr (.inr (.inr rfl))),
        (mem_blockTail _ _ _).mpr (mem_compl.mpr hj)⟩,?_⟩
      rintro B ⟨hB,hi⟩
      rcases hmem.mp hB with rfl|rfl|rfl|rfl
      · exact ((tail_not_anchors π j).1 hi).elim
      · exact ((tail_not_anchors π j).2 hi).elim
      · exact (hj ((mem_blockTail _ _ _).mp hi)).elim
      · rfl

private lemma build_valid (P : (Fin 10) → (ℝ × ℝ)) (π : (Equiv.Perm (Fin 10))) (x : (ℝ × ℝ))
    (h01 : x ∈ convexHull ℝ ({P (π 0),P (π 1)} : Set (ℝ × ℝ)))
    (h23 : x ∈ convexHull ℝ ({P (π 2),P (π 3)} : Set (ℝ × ℝ)))
    (S : (Finset (Fin 6))) (h : S.card = 3) (hS : encloses P π x S) (hT : encloses P π x Sᶜ) :
    valid P (buildParts π S) := by
  refine ⟨(build_card π S h).1,?_,build_unique π S,x,?_⟩
  · intro B hB
    simp only [buildParts,mem_insert,mem_singleton] at hB
    rcases hB with rfl|rfl|rfl|rfl
    · simp
    · simp
    · exact card_pos.mp (by rw [tail_card,h];decide)
    · exact card_pos.mp (by simp [tail_card,card_compl,h])
  · intro B hB
    simp only [buildParts,mem_insert,mem_singleton] at hB
    rcases hB with rfl|rfl|rfl|rfl
    · simpa only [coe_insert,coe_singleton,Set.image_pair] using h01
    · simpa only [coe_insert,coe_singleton,Set.image_pair] using h23
    · exact (mem_hull_tail _ _ _ _).mpr hS
    · exact (mem_hull_tail _ _ _ _).mpr hT

private lemma build_inj (π : (Equiv.Perm (Fin 10))) (S T : (Finset (Fin 6))) (hS : 0 ∈ S) (hT : 0 ∈ T)
    (h : buildParts π S = buildParts π T) : S = T := by
  apply image_injective (tailIdx_inj π)
  apply (build_unique π T (tailIdx π 0)).unique
  · refine ⟨?_,(mem_blockTail π S 0).mpr hS⟩
    rw [← h]
    simp [buildParts,blockTail]
  · exact ⟨by simp [buildParts,blockTail],(mem_blockTail π T 0).mpr hT⟩

private lemma get_three (P : (Fin 10) → (ℝ × ℝ)) (hp : Function.Injective P)
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      P i ∉ affineSpan ℝ ({P j, P k} : Set (ℝ × ℝ)))
    (hconc : ∀ σ : Fin 6 → (Fin 10), Function.Injective σ →
      ¬ ∃ y : (ℝ × ℝ), y ∈ affineSpan ℝ ({P (σ 0), P (σ 1)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 2), P (σ 3)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 4), P (σ 5)} : Set (ℝ × ℝ)))
    (F : (Finset (Finset (Fin 10)))) (hF : valid P F) (π : (Equiv.Perm (Fin 10))) (he : anchor F = fixedAnchor π) :
    (F.filter (fun B => B.card = 3)).card = 2 := by
  have hshape := (Conjectures.Goldbach.SierksmaTenBlockShapesAndUniqueCenter
    P hp hcol hconc F hF).1
  change ((F.filter (fun B => B.card = 1)).card = 1 ∧
    (F.filter (fun B => B.card = 3)).card = 3) ∨
    ((anchor F).card = 2 ∧ (F.filter (fun B => B.card = 3)).card = 2) at hshape
  rcases hshape with h|h
  · have ha : (anchor F).card = 2 := by simp [he,fixedAnchor,fixed_distinct]
    have hh : (F.filter (fun B => B.card = 3)).card + (anchor F).card ≤ F.card := by
      rw [← card_union_of_disjoint]
      · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      · apply disjoint_left.mpr
        intro B hB hB'
        have := (mem_filter.mp hB).2
        have := (mem_filter.mp hB').2
        omega
    rw [h.2,ha,hF.1] at hh
    omega
  · exact h.2

private lemma recover (P : (Fin 10) → (ℝ × ℝ)) (F : (Finset (Finset (Fin 10)))) (hF : valid P F)
    (π : (Equiv.Perm (Fin 10))) (he : anchor F = fixedAnchor π)
    (h3 : (F.filter (fun B => B.card = 3)).card = 2) :
    ∃ S ∈ splits, buildParts π S = F := by
  obtain ⟨C,D,hCD,hpair⟩ := card_eq_two.mp h3
  have ha : ({π 0, π 1} : Finset (Fin 10)) ∈ F :=
    (mem_filter.mp (show ({π 0, π 1} : Finset (Fin 10)) ∈ anchor F by
      rw [he]; simp [fixedAnchor])).1
  have hb : ({π 2, π 3} : Finset (Fin 10)) ∈ F :=
    (mem_filter.mp (show ({π 2, π 3} : Finset (Fin 10)) ∈ anchor F by
      rw [he]; simp [fixedAnchor])).1
  have hc : C ∈ F ∧ C.card = 3 := mem_filter.mp (show C ∈ F.filter (fun B => B.card = 3) by rw [hpair]; simp)
  have hd : D ∈ F ∧ D.card = 3 := mem_filter.mp (show D ∈ F.filter (fun B => B.card = 3) by rw [hpair]; simp)
  let S := univ.filter (fun j : Fin 6 => tailIdx π j ∈ C)
  have eqC : blockTail π S = C := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    · intro i hi
      have ua {B : Finset (Fin 10)} (hu : B ∈ F) (hu' : B.card = 2) (h : i ∈ B) : False := by
        have eq := (hF.2.2.1 i).unique ⟨hc.1,hi⟩ ⟨hu,h⟩
        have := hc.2
        rw [eq,hu'] at this
        contradiction
      rcases tailIdx_cases π i with rfl|rfl|rfl|rfl|⟨j,rfl⟩
      · exact (ua ha (fixed_cards π).1 (by simp)).elim
      · exact (ua ha (fixed_cards π).1 (by simp)).elim
      · exact (ua hb (fixed_cards π).2 (by simp)).elim
      · exact (ua hb (fixed_cards π).2 (by simp)).elim
      · exact (mem_blockTail _ _ _).mpr (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have hs : S.card = 3 := by rw [← tail_card π S, eqC,hc.2]
  have hs' : Sᶜ.card = 3 := by simp [card_compl,hs]
  have eqD : blockTail π Sᶜ = D := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [tail_card,hs',hd.2])
    intro i hi
    have ua {B : Finset (Fin 10)} (hu : B ∈ F) (hu' : B.card = 2) (h : i ∈ B) : False := by
      have eq := (hF.2.2.1 i).unique ⟨hd.1,hi⟩ ⟨hu,h⟩
      have := hd.2
      rw [eq,hu'] at this
      contradiction
    rcases tailIdx_cases π i with rfl|rfl|rfl|rfl|⟨j,rfl⟩
    · exact (ua ha (fixed_cards π).1 (by simp)).elim
    · exact (ua ha (fixed_cards π).1 (by simp)).elim
    · exact (ua hb (fixed_cards π).2 (by simp)).elim
    · exact (ua hb (fixed_cards π).2 (by simp)).elim
    · apply (mem_blockTail _ _ _).mpr
      apply mem_compl.mpr
      intro hj
      exact hCD ((hF.2.2.1 _).unique ⟨hc.1,(mem_filter.mp hj).2⟩ ⟨hd.1,hi⟩)
  have eqF : buildParts π S = F := by
    apply eq_of_subset_of_card_le _ (by rw [(build_card π S hs).1,hF.1])
    rw [buildParts,eqC,eqD]
    intro B hB
    simp only [mem_insert,mem_singleton] at hB
    rcases hB with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc.1
    · exact hd.1
  by_cases h0 : 0 ∈ S
  · exact ⟨S,mem_filter.mpr ⟨mem_univ _,hs,h0⟩,eqF⟩
  · refine ⟨Sᶜ,mem_filter.mpr ⟨mem_univ _,hs',mem_compl.mpr h0⟩,?_⟩
    rw [← eqF,buildParts,buildParts,compl_compl]
    rw [Finset.pair_comm (blockTail π Sᶜ) (blockTail π S)]

lemma weight_fixed (P : (Fin 10) → (ℝ × ℝ)) (hp : Function.Injective P)
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      P i ∉ affineSpan ℝ ({P j, P k} : Set (ℝ × ℝ)))
    (hconc : ∀ σ : Fin 6 → (Fin 10), Function.Injective σ →
      ¬ ∃ y : (ℝ × ℝ), y ∈ affineSpan ℝ ({P (σ 0), P (σ 1)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 2), P (σ 3)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 4), P (σ 5)} : Set (ℝ × ℝ)))
    (π : (Equiv.Perm (Fin 10))) (x : (ℝ × ℝ))
    (h01 : x ∈ convexHull ℝ ({P (π 0),P (π 1)} : Set (ℝ × ℝ)))
    (h23 : x ∈ convexHull ℝ ({P (π 2),P (π 3)} : Set (ℝ × ℝ)))
    (hu : ∀ y : (ℝ × ℝ), y ∈ convexHull ℝ ({P (π 0),P (π 1)} : Set (ℝ × ℝ)) →
      y ∈ convexHull ℝ ({P (π 2),P (π 3)} : Set (ℝ × ℝ)) → y = x) :
    weight P (fixedAnchor π) =
      (splits.filter (fun S => encloses P π x S ∧ encloses P π x Sᶜ)).card := by
  symm
  unfold weight
  apply card_bij (fun S _ => buildParts π S)
  · intro S hS
    obtain ⟨hM,h,h'⟩ := mem_filter.mp hS
    have hs := (mem_filter.mp hM).2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,build_valid P π x h01 h23 S hs h h'⟩,
      (build_card π S hs).2⟩
  · intro S hS T hT he
    exact build_inj π S T (mem_filter.mp (mem_filter.mp hS).1).2.2
      (mem_filter.mp (mem_filter.mp hT).1).2.2 he
  · intro F hF
    obtain ⟨hf,he⟩ := mem_filter.mp hF
    have hv : valid P F := (mem_filter.mp hf).2
    obtain ⟨S,hS,eq⟩ := recover P F hv π he (get_three P hp hcol hconc F hv π he)
    refine ⟨S,?_,eq⟩
    obtain ⟨y,hy⟩ := hv.2.2.2
    rw [← eq] at hy
    have yy : y = x := by
      apply hu
      · simpa only [coe_insert,coe_singleton,Set.image_pair] using
          hy {π 0,π 1} (by simp [buildParts])
      · simpa only [coe_insert,coe_singleton,Set.image_pair] using
          hy {π 2,π 3} (by simp [buildParts])
    subst y
    exact mem_filter.mpr ⟨hS,(mem_hull_tail _ _ _ _).mp (hy _ (by simp [buildParts])),
      (mem_hull_tail _ _ _ _).mp (hy _ (by simp [buildParts]))⟩

lemma weight_count_bound (P : Fin 10 → ℝ × ℝ) {ι : Type} [Fintype ι]
    (A : ι → Finset (Finset (Fin 10))) (hA : Function.Injective A)
    (k : ℕ) (hk : 0 < k) :
    (univ.filter (fun i => weight P (A i) = k)).card ≤ numWeight P k := by
  rw [← card_image_of_injective _ hA]
  apply card_le_card
  intro B hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have hw := (mem_filter.mp hi).2
  have hpos : 0 < weight P (A i) := hk.trans_eq hw.symm
  obtain ⟨F,hF⟩ := card_pos.mp hpos
  exact mem_filter.mpr ⟨mem_image.mpr ⟨F,mem_filter.mp hF⟩,hw⟩

lemma sum_weight_le (P : Fin 10 → ℝ × ℝ) {ι : Type} [Fintype ι]
    (A : ι → Finset (Finset (Fin 10))) (hA : Function.Injective A) :
    (∑ i, ((if weight P (A i) = 2 then 1 else 0) +
      (if weight P (A i) = 4 then 2 else 0))) ≤ numWeight P 2 + 2 * numWeight P 4 := by
  have h := Nat.add_le_add (weight_count_bound P A hA 2 (by decide))
    (Nat.mul_le_mul_left 2 (weight_count_bound P A hA 4 (by decide)))
  simpa only [sum_add_distrib,card_filter,mul_sum,mul_ite,mul_one,mul_zero] using h

end Decagon
end

noncomputable section
namespace Decagon
open Finset
open scoped Classical

abbrev Mask := Fin 6 → Fin 6 → Bool

def trip (f : Mask) (i j k : Fin 6) := f i j && f j k && !(f i k)

def completions (f : Mask) : ℕ :=
  (trip f 0 1 2 && trip f 3 4 5).toNat +
  (trip f 0 1 3 && trip f 2 4 5).toNat +
  (trip f 0 1 4 && trip f 2 3 5).toNat +
  (trip f 0 1 5 && trip f 2 3 4).toNat +
  (trip f 0 2 3 && trip f 1 4 5).toNat +
  (trip f 0 2 4 && trip f 1 3 5).toNat +
  (trip f 0 2 5 && trip f 1 3 4).toNat +
  (trip f 0 3 4 && trip f 1 2 5).toNat +
  (trip f 0 3 5 && trip f 1 2 4).toNat +
  (trip f 0 4 5 && trip f 1 2 3).toNat

private def firstTriple : Fin 10 → Finset (Fin 6) :=
  ![{0,1,2},
    {0,1,3},
    {0,1,4},
    {0,1,5},
    {0,2,3},
    {0,2,4},
    {0,2,5},
    {0,3,4},
    {0,3,5},
    {0,4,5}]

private def splitTerm (f : Mask) : Fin 10 → ℕ :=
  ![(trip f 0 1 2 && trip f 3 4 5).toNat,
    (trip f 0 1 3 && trip f 2 4 5).toNat,
    (trip f 0 1 4 && trip f 2 3 5).toNat,
    (trip f 0 1 5 && trip f 2 3 4).toNat,
    (trip f 0 2 3 && trip f 1 4 5).toNat,
    (trip f 0 2 4 && trip f 1 3 5).toNat,
    (trip f 0 2 5 && trip f 1 3 4).toNat,
    (trip f 0 3 4 && trip f 1 2 5).toNat,
    (trip f 0 3 5 && trip f 1 2 4).toNat,
    (trip f 0 4 5 && trip f 1 2 3).toNat]

set_option maxHeartbeats 800000 in
private lemma splits_exact : splits = univ.image firstTriple := by
  decide

set_option maxHeartbeats 800000 in
private lemma firstTriple_injective : Function.Injective firstTriple := by
  change ∀ ⦃i j : Fin 10⦄, firstTriple i = firstTriple j → i = j
  decide

private lemma splitTerm_sum (f : Mask) : (∑ i, splitTerm f i) = completions f := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    ← add_assoc]
  rfl

private lemma pair_term (p : Finset (Fin 6) → Prop) (f : Mask)
    (hp : ∀ i j k : Fin 6, i < j → j < k → (p {i,j,k} ↔ trip f i j k = true))
    (i j k r s t : Fin 6) (hij : i < j) (hjk : j < k) (hrs : r < s) (hst : s < t)
    (he : ({i,j,k} : Finset (Fin 6))ᶜ = {r,s,t}) :
    (if p {i,j,k} ∧ p ({i,j,k} : Finset (Fin 6))ᶜ then 1 else 0) =
      (trip f i j k && trip f r s t).toNat := by
  simp only [he,hp i j k hij hjk,hp r s t hrs hst]
  cases trip f i j k <;> cases trip f r s t <;> simp

lemma count_splits (p : Finset (Fin 6) → Prop) (f : Mask)
    (hp : ∀ i j k : Fin 6, i < j → j < k → (p {i,j,k} ↔ trip f i j k = true)) :
    (splits.filter (fun S => p S ∧ p Sᶜ)).card = completions f := by
  rw [splits_exact,card_filter,sum_image firstTriple_injective.injOn,← splitTerm_sum]
  apply sum_congr rfl
  intro i _
  fin_cases i
  · exact pair_term p f hp 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 1 3 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 1 4 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 1 5 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 2 3 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 2 4 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 2 5 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 3 4 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 3 5 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term p f hp 0 4 5 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)


namespace Frame

set_option maxHeartbeats 1400000 in
private lemma fixed_six_inj : ∀ i j : Fin 6, i ≠ j → ∀ u v : Fin 6,
    (![0,2,1,3,i.natAdd 4,j.natAdd 4] : Fin 6 → Fin 10) u =
    (![0,2,1,3,i.natAdd 4,j.natAdd 4] : Fin 6 → Fin 10) v → u = v := by
  decide

private lemma mask_ne (d : Frame) (b : V → V) (h : Function.Injective b)
    (hc : across (b 0,b 1) (b 2,b 3) = true)
    {i j : Fin 6} (hij : i ≠ j) :
    orient (d.pt (b (i.natAdd 4))) (d.pt (b (j.natAdd 4)))
      (d.atCross (b 0,b 1) (b 2,b 3)) ≠ 0 := by
  apply d.ne_zero (q := (b (i.natAdd 4),b (j.natAdd 4))) hc
  change Function.Injective ![b 0,b 2,b 1,b 3,b (i.natAdd 4),b (j.natAdd 4)]
  have e : ![b 0,b 2,b 1,b 3,b (i.natAdd 4),b (j.natAdd 4)] =
      b ∘ ![0,2,1,3,i.natAdd 4,j.natAdd 4] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact h.comp (fun {u v} => fixed_six_inj i j hij u v)

lemma count_weight (d : Frame) (b : V → V) (h : Function.Injective b)
    (hc : across (b 0,b 1) (b 2,b 3) = true)
    (ho : ∀ i j k : Fin 6, i < j → j < k →
      around (b (i.natAdd 4)) (b (j.natAdd 4)) (b (k.natAdd 4)) = true)
    (f : Mask)
    (hf : ∀ i j : Fin 6, i < j → (f i j = true ↔
      0 < orient (d.pt (b (i.natAdd 4))) (d.pt (b (j.natAdd 4)))
        (d.atCross (b 0,b 1) (b 2,b 3)))) :
    weight d.P {{d.e (b 0),d.e (b 1)}, {d.e (b 2),d.e (b 3)}} = completions f := by
  let σ : Equiv.Perm V := (Equiv.ofBijective b (Finite.injective_iff_bijective.mp h)).trans d.e
  let x := d.atCross (b 0,b 1) (b 2,b 3)
  have q := d.quad hc
  change weight d.P (fixedAnchor σ) = completions f
  rw [weight_fixed d.P d.inj d.col d.conc σ x q.left q.right
    (fun _ h₁ h₂ => q.unique h₁ h₂)]
  apply count_splits (encloses d.P σ x) f
  intro i j k hij hjk
  have hik := lt_trans hij hjk
  have neq := d.mask_ne b h hc hik.ne
  let r := fun a : Fin 6 => d.pt (b (a.natAdd 4))
  have pos : 0 < orient (r i) (r j) (r k) := d.pos (ho i j k hij hjk)
  have flip : 0 < orient (r k) (r i) x ↔ f i k = false := by
    rw [orient_flip,neg_pos,← Bool.not_eq_true,hf i k hik,not_lt]
    exact ⟨le_of_lt,fun hle => lt_of_le_of_ne hle neq⟩
  unfold encloses
  simp only [coe_insert,coe_singleton,Set.image_insert_eq,Set.image_singleton]
  change x ∈ convexHull ℝ ({r i,r j,r k} : Set Pt) ↔ trip f i j k = true
  rw [triangle_iff pos (d.mask_ne b h hc hij.ne) (d.mask_ne b h hc hjk.ne)
    (d.mask_ne b h hc hik.ne'),flip]
  have hi : 0 < orient (r i) (r j) x ↔ f i j = true := (hf i j hij).symm
  have hj : 0 < orient (r j) (r k) x ↔ f j k = true := (hf j k hjk).symm
  change (0 < orient (r i) (r j) x ∧ 0 < orient (r j) (r k) x ∧ f i k = false) ↔ _
  simp only [hi,hj,trip,Bool.and_eq_true,Bool.not_eq_true',and_assoc]

end Frame
end Decagon
end

noncomputable section
namespace Decagon

def label (m : ℕ) (i : V) : V :=
  ⟨((m >>> (4*i.val)) % 16) % 10, Nat.mod_lt _ (by decide)⟩

def diag (m : ℕ) : Edge := (label m 0,label m 2)
def other (m : ℕ) : Edge := (label m 1,label m 3)
def remPoint (m : ℕ) (i : Fin 6) : V := label m (i.natAdd 4)

def Frame.key (d : Frame) (m : ℕ) : Finset (Finset V) :=
  {{d.e (label m 0),d.e (label m 2)}, {d.e (label m 1),d.e (label m 3)}}

def Frame.realMask (d : Frame) (m : ℕ) : Mask := fun i j =>
  decide (0 < orient (d.pt (remPoint m i)) (d.pt (remPoint m j)) (d.atCross (diag m) (other m)))

def anchors (i : Fin 70) : ℕ :=
  if i.val < 35 then
    if i.val < 17 then
      if i.val < 8 then
        if i.val < 4 then
          if i.val < 2 then
            if i.val < 1 then 0x9876325410 else 0x9875326410
          else
            if i.val < 3 then 0x9865327410 else 0x9874326510
        else
          if i.val < 6 then
            if i.val < 5 then 0x9864327510 else 0x9854327610
          else
            if i.val < 7 then 0x9875316420 else 0x9865317420
      else
        if i.val < 12 then
          if i.val < 10 then
            if i.val < 9 then 0x9765318420 else 0x9874316520
          else
            if i.val < 11 then 0x9864317520 else 0x9764318520
        else
          if i.val < 14 then
            if i.val < 13 then 0x9854317620 else 0x9754318620
          else
            if i.val < 15 then
              0x9865217430
            else
              if i.val < 16 then 0x9765218430 else 0x8765219430
    else
      if i.val < 26 then
        if i.val < 21 then
          if i.val < 19 then
            if i.val < 18 then 0x9864217530 else 0x9764218530
          else
            if i.val < 20 then 0x8764219530 else 0x9854217630
        else
          if i.val < 23 then
            if i.val < 22 then 0x9754218630 else 0x8754219630
          else
            if i.val < 24 then
              0x9763218540
            else
              if i.val < 25 then 0x8763219540 else 0x9753218640
      else
        if i.val < 30 then
          if i.val < 28 then
            if i.val < 27 then 0x8753219640 else 0x8743219650
          else
            if i.val < 29 then 0x9874306521 else 0x9864307521
        else
          if i.val < 32 then
            if i.val < 31 then 0x9764308521 else 0x9854307621
          else
            if i.val < 33 then
              0x9754308621
            else
              if i.val < 34 then 0x9654308721 else 0x9864207531
  else
    if i.val < 52 then
      if i.val < 43 then
        if i.val < 39 then
          if i.val < 37 then
            if i.val < 36 then 0x9764208531 else 0x8764209531
          else
            if i.val < 38 then 0x9854207631 else 0x9754208631
        else
          if i.val < 41 then
            if i.val < 40 then 0x8754209631 else 0x9654208731
          else
            if i.val < 42 then 0x8654209731 else 0x9763208541
      else
        if i.val < 47 then
          if i.val < 45 then
            if i.val < 44 then 0x8763209541 else 0x9753208641
          else
            if i.val < 46 then 0x8753209641 else 0x9653208741
        else
          if i.val < 49 then
            if i.val < 48 then 0x8653209741 else 0x8743209651
          else
            if i.val < 50 then
              0x8643209751
            else
              if i.val < 51 then 0x9854107632 else 0x9754108632
    else
      if i.val < 61 then
        if i.val < 56 then
          if i.val < 54 then
            if i.val < 53 then 0x8754109632 else 0x9654108732
          else
            if i.val < 55 then 0x8654109732 else 0x7654109832
        else
          if i.val < 58 then
            if i.val < 57 then 0x9753108642 else 0x8753109642
          else
            if i.val < 59 then
              0x9653108742
            else
              if i.val < 60 then 0x8653109742 else 0x7653109842
      else
        if i.val < 65 then
          if i.val < 63 then
            if i.val < 62 then 0x8743109652 else 0x8643109752
          else
            if i.val < 64 then 0x7643109852 else 0x9652108743
        else
          if i.val < 67 then
            if i.val < 66 then 0x8652109743 else 0x7652109843
          else
            if i.val < 68 then
              0x8642109753
            else
              if i.val < 69 then 0x7642109853 else 0x7632109854

private def rankKey (m : ℕ) : ℕ :=
  (label m 0).val * 1000 + (label m 1).val * 100 + (label m 2).val * 10 + (label m 3).val

private lemma rankKey_strict : StrictMono (rankKey ∘ anchors) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide

private lemma order_front (i : Fin 70) :
    label (anchors i) 0 < label (anchors i) 1 ∧
    label (anchors i) 1 < label (anchors i) 2 ∧
    label (anchors i) 2 < label (anchors i) 3 := by
  revert i
  decide

private lemma order_back (i : Fin 70) :
    StrictMono (remPoint (anchors i)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  revert i
  decide

set_option maxHeartbeats 2400000 in
private lemma label_inj (i : Fin 70) : Function.Injective (label (anchors i)) := by
  have check : ∀ a : Fin 70, ∀ j k : V, label (anchors a) j = label (anchors a) k → j = k := by
    decide
  exact fun {j k} => check i j k

private lemma pair_eq {α : Type} [DecidableEq α] {a b c d : α} :
    ({a,b} : Finset α) = {c,d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [← Finset.coe_inj,Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton,
    Finset.coe_singleton,Set.pair_eq_pair_iff]

private lemma ordered_key {a b c d p q r s : V} (e : Equiv.Perm V)
    (h : a < b ∧ b < c ∧ c < d) (h' : p < q ∧ q < r ∧ r < s)
    (he : ({{e a,e c},{e b,e d}} : Finset (Finset V)) = {{e p,e r},{e q,e s}}) :
    a = p ∧ b = q ∧ c = r ∧ d = s := by
  simp only [pair_eq, e.injective.eq_iff] at he
  simp only [Fin.lt_def, Fin.ext_iff] at h h' he ⊢
  omega

lemma Frame.key_inj (d : Frame) : Function.Injective (d.key ∘ anchors) := by
  intro i j e
  obtain ⟨a,b,c,f⟩ := ordered_key d.e (order_front i) (order_front j) e
  apply rankKey_strict.injective
  simp only [Function.comp_apply,rankKey,a,b,c,f]

private def anchoredOrder (m : ℕ) : V → V := label m ∘ Equiv.swap 1 2

private lemma anchor_start (m : ℕ) :
    anchoredOrder m 0 = label m 0 ∧ anchoredOrder m 1 = label m 2 ∧
    anchoredOrder m 2 = label m 1 ∧ anchoredOrder m 3 = label m 3 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private lemma anchor_end (m : ℕ) (i : Fin 6) :
    anchoredOrder m (i.natAdd 4) = remPoint m i := by
  have hs : Equiv.swap (1:V) 2 (i.natAdd 4) = i.natAdd 4 := by
    fin_cases i <;> rfl
  simp only [anchoredOrder,Function.comp_apply,hs,remPoint]

lemma Frame.key_weight (d : Frame) (i : Fin 70) :
    weight d.P (d.key (anchors i)) = completions (d.realMask (anchors i)) := by
  let m := anchors i
  have hm : Function.Injective (anchoredOrder m) :=
    (label_inj i).comp (Equiv.swap (1:V) 2).injective
  obtain ⟨h₀,h₁,h₂,h₃⟩ := anchor_start m
  have hc : across (anchoredOrder m 0,anchoredOrder m 1) (anchoredOrder m 2,anchoredOrder m 3) = true := by
    rw [h₀,h₁,h₂,h₃,across_iff]
    exact .inl (order_front i)
  have ho : ∀ a b c : Fin 6, a < b → b < c →
      around (anchoredOrder m (a.natAdd 4)) (anchoredOrder m (b.natAdd 4))
        (anchoredOrder m (c.natAdd 4)) = true := by
    intro a b c hab hbc
    rw [anchor_end,anchor_end,anchor_end,around,decide_eq_true_eq]
    exact .inl ⟨order_back i hab, order_back i hbc⟩
  have hf : ∀ a b : Fin 6, a < b → (d.realMask m a b = true ↔
      0 < orient (d.pt (anchoredOrder m (a.natAdd 4))) (d.pt (anchoredOrder m (b.natAdd 4)))
        (d.atCross (anchoredOrder m 0, anchoredOrder m 1) (anchoredOrder m 2, anchoredOrder m 3))) := by
    intro a b _
    rw [anchor_end,anchor_end,h₀,h₁,h₂,h₃,realMask,decide_eq_true_eq]
    rfl
  have e := d.count_weight (anchoredOrder m) hm hc ho (d.realMask m) hf
  rw [h₀,h₁,h₂,h₃] at e
  exact e

end Decagon
end

/- A certificate for summing an integer score along a finite total order.
The state records exactly the events already visited. Each row supplies
a lower bound on the sum of all scores from that state onwards. -/
namespace Decagon.Walk
open Finset

abbrev Table := List (ℕ × ℤ)

def enter (s i : ℕ) : ℕ := s ||| (2 ^ i)

def check (n : ℕ) (req : ℕ → List ℕ) (cost : ℕ → ℕ → ℤ) (b : ℤ) (t : Table) : Bool :=
  t.any (fun z => z.1 == 0 && decide (b ≤ z.2)) &&
  t.all (fun z =>
    (!(List.range n).all (Nat.testBit z.1) || decide (z.2 ≤ 0)) &&
    (List.range n).all (fun i =>
      z.1.testBit i || !(req i).all (Nat.testBit z.1) ||
        t.any (fun w => w.1 == enter z.1 i && decide (z.2 ≤ cost z.1 i + w.2))))

theorem sound {n : ℕ} {req : ℕ → List ℕ} {cost : ℕ → ℕ → ℤ} {b : ℤ} {t : Table}
    (H : check n req cost b t = true) (time : ℕ → ℝ) (val : ℕ → ℤ)
    (hi : Set.InjOn time (↑(range n) : Set ℕ))
    (hr : ∀ i < n, ∀ j ∈ req i, j < n ∧ time j < time i)
    (hc : ∀ i < n, ∀ s : ℕ, (∀ j < n, s.testBit j = true ↔ time j < time i) →
        cost s i ≤ val i) :
    b ≤ ∑ i ∈ range n, val i := by
  obtain ⟨hh,hc'⟩ := Bool.and_eq_true_iff.mp H
  obtain ⟨z,hz,h0,hl⟩ := List.any_eq_true.mp hh |>.imp fun _ h =>
    And.intro h.1 (Bool.and_eq_true_iff.mp h.2)
  have he : z.1 = 0 := beq_iff_eq.mp h0
  suffices step : ∀ u : Finset ℕ, u ⊆ range n →
      ∀ z ∈ t, (∀ j < n, z.1.testBit j = true ↔ j ∉ u) →
        (∀ j ∈ range n, j ∉ u → ∀ i ∈ u, time j < time i) →
        z.2 ≤ ∑ i ∈ u, val i by
    apply (of_decide_eq_true hl).trans (step _ (Subset.refl _) z hz ?_ ?_)
    · intro j hj
      simp [he,hj]
    · intro j hj h
      exact (h hj).elim
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro hu a ha hmask htim
    obtain ⟨hfin,hnext⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc' a ha)
    rcases u.eq_empty_or_nonempty with hnil|hne
    · have hg : (List.range n).all (Nat.testBit a.1) = true :=
        List.all_eq_true.mpr fun j hj => (hmask j (List.mem_range.mp hj)).mpr (by simp [hnil])
      simpa [hg,hnil] using hfin
    obtain ⟨i,hui,hmin⟩ := exists_min_image u time hne
    have hin : i < n := mem_range.mp (hu hui)
    have hx (j : ℕ) (hj : j < n) : a.1.testBit j = true ↔ time j < time i := by
      rw [hmask j hj]
      exact ⟨fun e => htim j (mem_range.mpr hj) e i hui,
        fun h h' => (hmin j h').not_gt h⟩
    have hpr : (req i).all (Nat.testBit a.1) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      exact (hx j (hr i hin j hj).1).mpr (hr i hin j hj).2
    have htest := List.all_eq_true.mp hnext i (List.mem_range.mpr hin)
    have hz' : a.1.testBit i = false := Bool.eq_false_iff.mpr (fun ha => (lt_irrefl _ ((hx i hin).mp ha)))
    simp only [hz',hpr,Bool.not_true,Bool.false_or] at htest
    obtain ⟨w,hw,hw'⟩ := List.any_eq_true.mp htest
    obtain ⟨hw1,hw2⟩ := Bool.and_eq_true_iff.mp hw'
    have hew : w.1 = enter a.1 i := beq_iff_eq.mp hw1
    rw [←Finset.add_sum_erase u val hui]
    refine (of_decide_eq_true hw2).trans (add_le_add (hc i hin _ hx)
      (ih (u.erase i) (erase_ssubset hui) ((erase_subset _ _).trans hu) w hw ?_ ?_))
    · intro j hj
      rw [hew,enter,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,hmask j hj,
        decide_eq_true_eq,mem_erase]
      tauto
    · intro j hj hj' k hk
      obtain ⟨hki,hku⟩ := mem_erase.mp hk
      by_cases hj0 : j ∈ u
      · have hji : j = i := by_contra fun h => hj' (mem_erase.mpr ⟨h,hj0⟩)
        subst j
        exact (hmin k hku).lt_of_ne (fun h => hki (hi (hu hku) (hu hui) h.symm))
      exact htim j hj hj0 k hku

end Decagon.Walk

/- A mark is a choice of a pair of crossing chords and one of its two
diagonals. The two marked copies share a signed correction with opposite
signs. Summing over the copies leaves the original weight unchanged. -/
namespace Decagon

def code (f : Mask) : ℕ :=
  (f 0 1).toNat * 1 +
  (f 0 2).toNat * 2 +
  (f 0 3).toNat * 4 +
  (f 0 4).toNat * 8 +
  (f 0 5).toNat * 16 +
  (f 1 2).toNat * 32 +
  (f 1 3).toNat * 64 +
  (f 1 4).toNat * 128 +
  (f 1 5).toNat * 256 +
  (f 2 3).toNat * 512 +
  (f 2 4).toNat * 1024 +
  (f 2 5).toNat * 2048 +
  (f 3 4).toNat * 4096 +
  (f 3 5).toNat * 8192 +
  (f 4 5).toNat * 16384

def adjust (t m : ℕ) : ℤ :=
  (if t < 35 then (if t < 17 then (if t < 8 then (if t < 4 then (if t < 2 then (if t < 1 then if m = 32257 then -1 else if m = 32289 then -1 else if m = 32291 then -1 else if m = 32353 then -1 else if m = 32481 then -1 else if m = 32495 then 1 else if m = 32739 then 1 else if m = 32743 then 1 else if m = 32751 then 1 else if m = 32767 then 1 else 0 else if m = 32291 then -2 else if m = 32355 then -1 else 0) else (if t < 3 then 0 else if m = 32291 then -1 else if m = 32739 then 1 else 0)) else (if t < 6 then (if t < 5 then 0 else if m = 29287 then 1 else if m = 30447 then -2 else if m = 32495 then -2 else if m = 32743 then -2 else if m = 32751 then -2 else if m = 32767 then -2 else 0) else (if t < 7 then if m = 32739 then 1 else 0 else if m = 32355 then -2 else 0))) else (if t < 12 then (if t < 10 then (if t < 9 then if m = 32495 then -1 else 0 else if m = 32355 then 1 else if m = 32483 then 2 else if m = 32739 then 2 else 0) else (if t < 11 then if m = 29283 then -2 else if m = 29287 then -1 else if m = 30307 then -1 else if m = 30311 then -1 else if m = 32359 then -1 else if m = 32739 then 2 else if m = 32743 then 1 else 0 else if m = 32483 then 1 else 0)) else (if t < 14 then (if t < 13 then 0 else 0) else (if t < 15 then 0 else (if t < 16 then if m = 32487 then -1 else if m = 32495 then -1 else 0 else if m = 32291 then 1 else if m = 32495 then -1 else 0))))) else (if t < 26 then (if t < 21 then (if t < 19 then (if t < 18 then if m = 32355 then 1 else 0 else if m = 30435 then 1 else if m = 30447 then -2 else if m = 32495 then -2 else 0) else (if t < 20 then if m = 32291 then 2 else if m = 32483 then 1 else 0 else 0)) else (if t < 23 then (if t < 22 then if m = 30311 then -1 else if m = 32487 then -1 else 0 else 0) else (if t < 24 then if m = 30435 then 1 else 0 else (if t < 25 then if m = 29287 then -1 else 0 else 0)))) else (if t < 30 then (if t < 28 then (if t < 27 then if m = 29287 then -2 else if m = 30311 then -1 else 0 else if m = 16999 then -1 else if m = 21095 then -1 else if m = 22119 then -1 else if m = 22247 then -1 else if m = 29287 then -1 else if m = 32743 then 2 else 0) else (if t < 29 then if m = 32739 then 1 else 0 else if m = 29283 then -2 else if m = 30307 then -2 else if m = 32355 then -2 else 0)) else (if t < 32 then (if t < 31 then 0 else if m = 22247 then 1 else if m = 29283 then -2 else if m = 29287 then -1 else 0) else (if t < 33 then if m = 22247 then 2 else if m = 30439 then 2 else if m = 32487 then 1 else 0 else (if t < 34 then if m = 32481 then -1 else 0 else 0)))))) else (if t < 52 then (if t < 43 then (if t < 39 then (if t < 37 then (if t < 36 then 0 else if m = 32291 then 1 else 0) else (if t < 38 then if m = 32353 then 1 else 0 else if m = 22119 then -1 else 0)) else (if t < 41 then (if t < 40 then if m = 32487 then 1 else 0 else if m = 32481 then -2 else if m = 32487 then -1 else 0) else (if t < 42 then if m = 32481 then -1 else 0 else 0))) else (if t < 47 then (if t < 45 then (if t < 44 then if m = 32483 then -1 else if m = 32739 then -2 else 0 else 0) else (if t < 46 then if m = 29283 then 1 else 0 else 0)) else (if t < 49 then (if t < 48 then 0 else if m = 22247 then -1 else if m = 32743 then 2 else 0) else (if t < 50 then if m = 22247 then -1 else if m = 32743 then 2 else 0 else (if t < 51 then if m = 22119 then -2 else if m = 30243 then 1 else if m = 32257 then 1 else if m = 32289 then 1 else if m = 32291 then 1 else if m = 32353 then 1 else 0 else if m = 22119 then -2 else if m = 30311 then -1 else 0))))) else (if t < 61 then (if t < 56 then (if t < 54 then (if t < 53 then 0 else if m = 5871 then -1 else if m = 22119 then -2 else if m = 22247 then -1 else if m = 22255 then -1 else if m = 32355 then 1 else 0) else (if t < 55 then 0 else if m = 32257 then -1 else if m = 32289 then -1 else if m = 32291 then -1 else if m = 32353 then -1 else if m = 32481 then -1 else if m = 32495 then 1 else if m = 32739 then 1 else if m = 32743 then 1 else if m = 32751 then 1 else if m = 32767 then 1 else 0)) else (if t < 58 then (if t < 57 then if m = 22119 then -2 else if m = 30243 then 1 else 0 else if m = 32359 then 2 else 0) else (if t < 59 then if m = 30243 then 2 else 0 else (if t < 60 then 0 else if m = 32291 then -2 else if m = 32355 then -1 else 0)))) else (if t < 65 then (if t < 63 then (if t < 62 then 0 else if m = 22119 then 1 else if m = 30311 then 1 else 0) else (if t < 64 then 0 else if m = 5871 then -2 else if m = 22119 then -2 else if m = 22247 then -2 else if m = 22255 then -2 else if m = 30243 then 1 else if m = 30447 then -2 else 0)) else (if t < 67 then (if t < 66 then if m = 30439 then -1 else if m = 30447 then -2 else 0 else 0) else (if t < 68 then 0 else (if t < 69 then if m = 29287 then 1 else 0 else 0)))))))

def half (n : ℕ) : ℕ :=
  (if n = 2 then 1 else 0) + (if n = 4 then 2 else 0)

def charge (t : ℕ) (f : Mask) : ℤ :=
  if t < 140 then
    let a := adjust (t / 2) (code f)
    (half (completions f):ℤ) + (if t % 2 = 0 then a else -a)
  else 0

lemma charge_pair (i : Fin 70) (f : Mask) :
    charge (2*i.val) f + charge (2*i.val+1) f = 2 * (half (completions f):ℤ) := by
  unfold charge
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  simp only [show 2*i.val / 2 = i.val by omega,show (2*i.val + 1) / 2 = i.val by omega,
    ite_eq_left (show 2*i.val % 2 = 0 by omega), ite_eq_right (show (2*i.val+1) % 2 ≠ 0 by omega)]
  ring

lemma charge_congr {f g : Mask} (t : ℕ) (h : ∀ i j : Fin 6, i < j → f i j = g i j) :
    charge t f = charge t g := by
  have h1 : code f = code g := by
    simp only [code,h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),h 0 4 (by decide),h 0 5 (by decide),h 1 2 (by decide),h 1 3 (by decide),h 1 4 (by decide),h 1 5 (by decide),h 2 3 (by decide),h 2 4 (by decide),h 2 5 (by decide),h 3 4 (by decide),h 3 5 (by decide),h 4 5 (by decide)]
  have h2 : completions f = completions g := by
    simp only [completions,trip,h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),h 0 4 (by decide),h 0 5 (by decide),h 1 2 (by decide),h 1 3 (by decide),h 1 4 (by decide),h 1 5 (by decide),h 2 3 (by decide),h 2 4 (by decide),h 2 5 (by decide),h 3 4 (by decide),h 3 5 (by decide),h 4 5 (by decide)]
  unfold charge
  rw [h1,h2]

structure Line where
  base : Edge
  n : ℕ
  meetAt : ℕ → Edge
  mark : ℕ → ℕ
  req : ℕ → List ℕ
  signals : ℕ → ℕ

/- The fifteen pairs are ordered lexicographically. A signal in 0 to 15
reads an earlier crossing, 16 to 31 reads a later crossing. Codes 32
and 33 are constant. -/
def position (i j : Fin 6) : ℕ :=
  i.val * (11-i.val) / 2 + j.val - i.val - 1

def signal (l : Line) (p : ℕ) (i j : Fin 6) : ℕ :=
  (l.signals p >>> (6 * position i j)) % 64

def readFlag (s r : ℕ) : Bool :=
  if r < 16 then s.testBit r else
  if r < 32 then !(s.testBit (r-16)) else r == 33

def flags (l : Line) (p s : ℕ) : Mask :=
  fun i j => readFlag s (signal l p i j)

def Line.cost (l : Line) (s p : ℕ) : ℤ :=
  charge (l.mark p) (flags l p s)

end Decagon

namespace Decagon

def row0 : Line where
  base := (0, 4)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (1, 9) else (if i < 2 then (1, 8) else (1, 7))) else (if i < 5 then (if i < 4 then (1, 6) else (1, 5)) else (if i < 6 then (2, 9) else (2, 8)))) else (if i < 11 then (if i < 9 then (if i < 8 then (2, 7) else (2, 6)) else (if i < 10 then (2, 5) else (3, 9))) else (if i < 13 then (if i < 12 then (3, 8) else (3, 7)) else (if i < 14 then (3, 6) else (3, 5)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 4)) else (if i < 5 then (if i < 4 then 2 else 0) else (if i < 6 then 140 else 16))) else (if i < 11 then (if i < 9 then (if i < 8 then 14 else 12) else (if i < 10 then 140 else 32)) else (if i < 13 then (if i < 12 then 30 else 28) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 648444782480821247813453409)) else (if i < 5 then (if i < 4 then 648444782480821179093972577 else 648444782480821178020230689) else (if i < 6 then 0 else 648444782480825645775009057))) else (if i < 11 then (if i < 9 then (if i < 8 then 648444782480821247728235809 else 648444782480821179008754977) else (if i < 10 then 0 else 648444782479677406686295329)) else (if i < 13 then (if i < 12 then 648444782479395931692807457 else 648444782479391533646034209) else (if i < 14 then 0 else 0))))

def table0 : Walk.Table :=
  [(0, 1), (1, 1), (3, 1), (7, 1), (15, 1), (31, 0), (33, 1), (35, 1), (39, 1), (47, 1), (63, 0), (99, 1), (103, 1), (111, 1), (127, 0), (231, 1), (239, 1), (255, 0), (495, 0), (511, 0), (1023, 0), (1057, 1), (1059, 1), (1063, 1), (1071, 1), (1087, 0), (1123, 2), (1127, 1), (1135, 0), (1151, 0), (1255, 1), (1263, 0), (1279, 0), (1519, (-1)), (1535, 0), (2047, 0), (3171, 3), (3175, 1), (3183, (-1)), (3199, 0), (3303, (-1)), (3311, 0), (3327, 0), (3567, (-1)), (3583, 0), (4095, 0), (7399, (-3)), (7407, (-1)), (7423, 0), (7663, (-1)), (7679, 0), (8191, 0), (15855, (-1)), (15871, 0), (16383, 0), (32767, 0)]

def row1 : Line where
  base := (1, 5)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (2, 0) else (if i < 2 then (2, 9) else (2, 8))) else (if i < 5 then (if i < 4 then (2, 7) else (2, 6)) else (if i < 6 then (3, 0) else (3, 9)))) else (if i < 11 then (if i < 9 then (if i < 8 then (3, 8) else (3, 7)) else (if i < 10 then (3, 6) else (4, 0))) else (if i < 13 then (if i < 12 then (4, 9) else (4, 8)) else (if i < 14 then (4, 7) else (4, 6)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 60)) else (if i < 5 then (if i < 4 then 58 else 56) else (if i < 6 then 140 else 72))) else (if i < 11 then (if i < 9 then (if i < 8 then 70 else 68) else (if i < 10 then 140 else 1)) else (if i < 13 then (if i < 12 then 86 else 84) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 648444335092094899312525957)) else (if i < 5 then (if i < 4 then 648444333939168996659167877 else 648444333921154529430209157) else (if i < 6 then 0 else 648444408877922960413950592))) else (if i < 11 then (if i < 9 then (if i < 8 then 648444335090665190599033472 else 648444333937739287945675392) else (if i < 10 then 0 else 648444782479677406686295329)) else (if i < 13 then (if i < 12 then 648444034088361970641273152 else 648443960301104200826356032) else (if i < 14 then 0 else 0))))

def table1 : Walk.Table :=
  [(0, 1), (1, 1), (3, 1), (7, 1), (15, 1), (31, 1), (33, 1), (35, 1), (39, 1), (47, 1), (63, 1), (99, 1), (103, 1), (111, 1), (127, 1), (231, 1), (239, 1), (255, 1), (495, 1), (511, 1), (1023, 1), (1057, 2), (1059, 2), (1063, 2), (1071, 2), (1087, 1), (1123, 2), (1127, 1), (1135, 1), (1151, 0), (1255, 0), (1263, 1), (1279, 0), (1519, 0), (1535, 0), (2047, 0), (3171, 4), (3175, 2), (3183, 2), (3199, 0), (3303, 0), (3311, 1), (3327, 0), (3567, 0), (3583, 0), (4095, 0), (7399, (-2)), (7407, 0), (7423, 0), (7663, 0), (7679, 0), (8191, 0), (15855, 0), (15871, 0), (16383, 0), (32767, 0)]

def row2 : Line where
  base := (2, 6)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (3, 1) else (if i < 2 then (3, 0) else (3, 9))) else (if i < 5 then (if i < 4 then (3, 8) else (3, 7)) else (if i < 6 then (4, 1) else (4, 0)))) else (if i < 11 then (if i < 9 then (if i < 8 then (4, 9) else (4, 8)) else (if i < 10 then (4, 7) else (5, 1))) else (if i < 13 then (if i < 12 then (5, 0) else (5, 9)) else (if i < 14 then (5, 8) else (5, 7)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 104)) else (if i < 5 then (if i < 4 then 102 else 100) else (if i < 6 then 140 else 13))) else (if i < 11 then (if i < 9 then (if i < 8 then 114 else 112) else (if i < 10 then 140 else 57)) else (if i < 13 then (if i < 12 then 19 else 122) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 647221016257308827070804385)) else (if i < 5 then (if i < 4 then 646918711015428874938921377 else 646913987496024500686860705) else (if i < 6 then 0 else 648444408877922960413950592))) else (if i < 11 then (if i < 9 then (if i < 8 then 647220641557819824476827745 else 646918336315939872344944737) else (if i < 10 then 0 else 648444034088361970641273217)) else (if i < 13 then (if i < 12 then 648444034088361970641273152 else 645685872450886846184972385) else (if i < 14 then 0 else 0))))

def table2 : Walk.Table :=
  [(0, 1), (1, 1), (3, 1), (7, 1), (15, 1), (31, 0), (33, 1), (35, 1), (39, 1), (47, 1), (63, 0), (99, 1), (103, 1), (111, 1), (127, 0), (231, 1), (239, 1), (255, 0), (495, 0), (511, 0), (1023, 0), (1057, 1), (1059, 1), (1063, 1), (1071, 1), (1087, 0), (1123, 2), (1127, 1), (1135, 0), (1151, 0), (1255, 0), (1263, 0), (1279, 0), (1519, 0), (1535, 0), (2047, 0), (3171, 4), (3175, 2), (3183, 0), (3199, 0), (3303, (-2)), (3311, (-1)), (3327, 0), (3567, 0), (3583, 0), (4095, 0), (7399, (-4)), (7407, (-2)), (7423, 0), (7663, 0), (7679, 0), (8191, 0), (15855, 0), (15871, 0), (16383, 0), (32767, 0)]

def row3 : Line where
  base := (3, 7)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (4, 2) else (if i < 2 then (4, 1) else (4, 0))) else (if i < 5 then (if i < 4 then (4, 9) else (4, 8)) else (if i < 6 then (5, 2) else (5, 1)))) else (if i < 11 then (if i < 9 then (if i < 8 then (5, 0) else (5, 9)) else (if i < 10 then (5, 8) else (6, 2))) else (if i < 13 then (if i < 12 then (6, 1) else (6, 0)) else (if i < 14 then (6, 9) else (6, 8)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 29)) else (if i < 5 then (if i < 4 then 130 else 128) else (if i < 6 then 140 else 69))) else (if i < 11 then (if i < 9 then (if i < 8 then 35 else 134) else (if i < 10 then 140 else 101)) else (if i < 13 then (if i < 12 then 75 else 41) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 647221016257308827070804385)) else (if i < 5 then (if i < 4 then 587998390693132633988167777 else 568353346124394909899192417) else (if i < 6 then 0 else 647220641557819824476831905))) else (if i < 11 then (if i < 9 then (if i < 8 then 647220641557819824476827745 else 586487233328542011374970977) else (if i < 10 then 0 else 645685872450886915978195105)) else (if i < 13 then (if i < 12 then 645685872450886846184976545 else 645685872450886846184972385) else (if i < 14 then 0 else 0))))

def table3 : Walk.Table :=
  [(0, 0), (1, 0), (3, 0), (7, 0), (15, 0), (31, 0), (33, 0), (35, 0), (39, 0), (47, 0), (63, 0), (99, 0), (103, 0), (111, 0), (127, 0), (231, 0), (239, 0), (255, 0), (495, 0), (511, 0), (1023, 0), (1057, 1), (1059, 1), (1063, 1), (1071, 1), (1087, 0), (1123, 1), (1127, 0), (1135, 0), (1151, 0), (1255, 0), (1263, (-1)), (1279, 0), (1519, (-2)), (1535, 0), (2047, 0), (3171, 2), (3175, 0), (3183, 0), (3199, 0), (3303, (-2)), (3311, (-1)), (3327, 0), (3567, (-2)), (3583, 0), (4095, 0), (7399, (-4)), (7407, (-2)), (7423, 0), (7663, (-2)), (7679, 0), (8191, 0), (15855, (-2)), (15871, 0), (16383, 0), (32767, 0)]

def row4 : Line where
  base := (4, 8)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (5, 3) else (if i < 2 then (5, 2) else (5, 1))) else (if i < 5 then (if i < 4 then (5, 0) else (5, 9)) else (if i < 6 then (6, 3) else (6, 2)))) else (if i < 11 then (if i < 9 then (if i < 8 then (6, 1) else (6, 0)) else (if i < 10 then (6, 9) else (7, 3))) else (if i < 13 then (if i < 12 then (7, 2) else (7, 1)) else (if i < 14 then (7, 0) else (7, 9)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 85)) else (if i < 5 then (if i < 4 then 47 else 138) else (if i < 6 then 140 else 113))) else (if i < 11 then (if i < 9 then (if i < 8 then 89 else 51) else (if i < 10 then 140 else 129)) else (if i < 13 then (if i < 12 then 117 else 93) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 587998390693132633988434017)) else (if i < 5 then (if i < 4 then 587998390693132633988167777 else 641359578310129336524609633) else (if i < 6 then 0 else 586487233328546478141225057))) else (if i < 11 then (if i < 9 then (if i < 8 then 586487233328542011375237217 else 586487233328542011374970977) else (if i < 10 then 0 else 489773163165682534012958817)) else (if i < 13 then (if i < 12 then 489773161994746630896629857 else 489773161994742164130642017) else (if i < 14 then 0 else 0))))

def table4 : Walk.Table :=
  [(0, 2), (1, 2), (3, 2), (7, 2), (15, 2), (31, 2), (33, 2), (35, 2), (39, 2), (47, 2), (63, 2), (99, 2), (103, 2), (111, 2), (127, 2), (231, 2), (239, 2), (255, 2), (495, 2), (511, 2), (1023, 2), (1057, 2), (1059, 2), (1063, 2), (1071, 2), (1087, 2), (1123, 3), (1127, 2), (1135, 1), (1151, 0), (1255, 2), (1263, 1), (1279, 0), (1519, 0), (1535, 0), (2047, 0), (3171, 5), (3175, 3), (3183, 2), (3199, 0), (3303, 2), (3311, 1), (3327, 0), (3567, 0), (3583, 0), (4095, 0), (7399, 0), (7407, 0), (7423, 0), (7663, 0), (7679, 0), (8191, 0), (15855, 0), (15871, 0), (16383, 0), (32767, 0)]

def row5 : Line where
  base := (5, 9)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (6, 4) else (if i < 2 then (6, 3) else (6, 2))) else (if i < 5 then (if i < 4 then (6, 1) else (6, 0)) else (if i < 6 then (7, 4) else (7, 3)))) else (if i < 11 then (if i < 9 then (if i < 8 then (7, 2) else (7, 1)) else (if i < 10 then (7, 0) else (8, 4))) else (if i < 13 then (if i < 12 then (8, 3) else (8, 2)) else (if i < 14 then (8, 1) else (8, 0)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 123)) else (if i < 5 then (if i < 4 then 97 else 55) else (if i < 6 then 140 else 135))) else (if i < 11 then (if i < 9 then (if i < 8 then 125 else 99) else (if i < 10 then 140 else 139)) else (if i < 13 then (if i < 12 then 137 else 127) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 641359578310415209564870753)) else (if i < 5 then (if i < 4 then 641359578310129336541648993 else 641359578310129336524609633) else (if i < 6 then 0 else 641336035653269147515754593))) else (if i < 11 then (if i < 9 then (if i < 8 then 641335960713371348070701153 else 641335960713085475047479393) else (if i < 10 then 0 else 640131463263848538827790433)) else (if i < 13 then (if i < 12 then 639824509442462011888900193 else 639824434502564212443846753) else (if i < 14 then 0 else 0))))

def table5 : Walk.Table :=
  [(0, 1), (1, 1), (3, 1), (7, 1), (15, 1), (31, 0), (33, 1), (35, 1), (39, 1), (47, 1), (63, 0), (99, 1), (103, 1), (111, 1), (127, 0), (231, 2), (239, 1), (255, 0), (495, 0), (511, 0), (1023, 0), (1057, 1), (1059, 1), (1063, 1), (1071, 1), (1087, 0), (1123, 1), (1127, 0), (1135, 1), (1151, 0), (1255, 0), (1263, 0), (1279, 0), (1519, 0), (1535, 0), (2047, 0), (3171, 2), (3175, 0), (3183, 0), (3199, 0), (3303, (-2)), (3311, (-1)), (3327, 0), (3567, 0), (3583, 0), (4095, 0), (7399, (-4)), (7407, (-2)), (7423, 0), (7663, 0), (7679, 0), (8191, 0), (15855, 0), (15871, 0), (16383, 0), (32767, 0)]

def row6 : Line where
  base := (6, 0)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (7, 5) else (if i < 2 then (7, 4) else (7, 3))) else (if i < 5 then (if i < 4 then (7, 2) else (7, 1)) else (if i < 6 then (8, 5) else (8, 4)))) else (if i < 11 then (if i < 9 then (if i < 8 then (8, 3) else (8, 2)) else (if i < 10 then (8, 1) else (9, 5))) else (if i < 13 then (if i < 12 then (9, 4) else (9, 3)) else (if i < 14 then (9, 2) else (9, 1)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 40)) else (if i < 5 then (if i < 4 then 24 else 10) else (if i < 6 then 140 else 50))) else (if i < 11 then (if i < 9 then (if i < 8 then 42 else 26) else (if i < 10 then 140 else 54)) else (if i < 13 then (if i < 12 then 52 else 44) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 641359578310415209564870753)) else (if i < 5 then (if i < 4 then 641359578310129336541648993 else 641359578310129336524609633) else (if i < 6 then 0 else 641336035653269147515754593))) else (if i < 11 then (if i < 9 then (if i < 8 then 641335960713371348070701153 else 641335960713085475047479393) else (if i < 10 then 0 else 640131463263848538827790433)) else (if i < 13 then (if i < 12 then 639824509442462011888900193 else 639824434502564212443846753) else (if i < 14 then 0 else 0))))

def table6 : Walk.Table :=
  [(0, 0), (1, 0), (3, 0), (7, 0), (15, 0), (31, 0), (33, 0), (35, 0), (39, 0), (47, 0), (63, 0), (99, 0), (103, 0), (111, 0), (127, 0), (231, 0), (239, 0), (255, 0), (495, 0), (511, 0), (1023, 0), (1057, 1), (1059, 1), (1063, 1), (1071, 1), (1087, 0), (1123, 1), (1127, 0), (1135, 0), (1151, 0), (1255, 0), (1263, (-1)), (1279, 0), (1519, (-2)), (1535, 0), (2047, 0), (3171, 3), (3175, 1), (3183, (-1)), (3199, 0), (3303, 0), (3311, (-1)), (3327, 0), (3567, (-2)), (3583, 0), (4095, 0), (7399, (-2)), (7407, (-2)), (7423, 0), (7663, (-2)), (7679, 0), (8191, 0), (15855, (-2)), (15871, 0), (16383, 0), (32767, 0)]

def row7 : Line where
  base := (7, 1)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (8, 6) else (if i < 2 then (8, 5) else (8, 4))) else (if i < 5 then (if i < 4 then (8, 3) else (8, 2)) else (if i < 6 then (9, 6) else (9, 5)))) else (if i < 11 then (if i < 9 then (if i < 8 then (9, 4) else (9, 3)) else (if i < 10 then (9, 2) else (0, 6))) else (if i < 13 then (if i < 12 then (0, 5) else (0, 4)) else (if i < 14 then (0, 3) else (0, 2)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 92)) else (if i < 5 then (if i < 4 then 80 else 66) else (if i < 6 then 140 else 98))) else (if i < 11 then (if i < 9 then (if i < 8 then 94 else 82) else (if i < 10 then 140 else 11)) else (if i < 13 then (if i < 12 then 9 else 5) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 98683921331902851620386654)) else (if i < 5 then (if i < 4 then 98683847544926556782180126 else 98683847544645081805469469) else (if i < 6 then 0 else 760561006829039394604894))) else (if i < 11 then (if i < 9 then (if i < 8 then 458329551925382100924254 else 458255764949087262717726) else (if i < 10 then 0 else 640131463263848538827790433)) else (if i < 13 then (if i < 12 then 639824509442462011888900193 else 639824434502564212443846753) else (if i < 14 then 0 else 0))))

def table7 : Walk.Table :=
  [(0, 2), (1, 2), (3, 2), (7, 2), (15, 2), (31, 2), (33, 2), (35, 2), (39, 2), (47, 2), (63, 2), (99, 2), (103, 2), (111, 2), (127, 2), (231, 2), (239, 2), (255, 2), (495, 2), (511, 2), (1023, 2), (1057, 2), (1059, 2), (1063, 2), (1071, 2), (1087, 2), (1123, 3), (1127, 2), (1135, 1), (1151, 0), (1255, 1), (1263, 1), (1279, 0), (1519, 0), (1535, 0), (2047, 0), (3171, 3), (3175, 1), (3183, 1), (3199, 0), (3303, (-1)), (3311, 0), (3327, 0), (3567, 0), (3583, 0), (4095, 0), (7399, (-3)), (7407, (-1)), (7423, 0), (7663, 0), (7679, 0), (8191, 0), (15855, 0), (15871, 0), (16383, 0), (32767, 0)]

def row8 : Line where
  base := (8, 2)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (9, 7) else (if i < 2 then (9, 6) else (9, 5))) else (if i < 5 then (if i < 4 then (9, 4) else (9, 3)) else (if i < 6 then (0, 7) else (0, 6)))) else (if i < 11 then (if i < 9 then (if i < 8 then (0, 5) else (0, 4)) else (if i < 10 then (0, 3) else (1, 7))) else (if i < 13 then (if i < 12 then (1, 6) else (1, 5)) else (if i < 14 then (1, 4) else (1, 3)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 126)) else (if i < 5 then (if i < 4 then 120 else 110) else (if i < 6 then 140 else 27))) else (if i < 11 then (if i < 9 then (if i < 8 then 23 else 17) else (if i < 10 then 140 else 67)) else (if i < 13 then (if i < 12 then 65 else 61) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 648444782480821247813453409)) else (if i < 5 then (if i < 4 then 648444782480821179093972577 else 648444782480821178020230689) else (if i < 6 then 0 else 760561006829039394604894))) else (if i < 11 then (if i < 9 then (if i < 8 then 458329551925382100924254 else 458255764949087262717726) else (if i < 10 then 0 else 20103374120663106188834329)) else (if i < 13 then (if i < 12 then 760561006829039393273369 else 458329551925382099592729) else (if i < 14 then 0 else 0))))

def table8 : Walk.Table :=
  [(0, 1), (1, 1), (3, 1), (7, 1), (15, 1), (31, 0), (33, 1), (35, 1), (39, 1), (47, 1), (63, 0), (99, 1), (103, 1), (111, 1), (127, 0), (231, 1), (239, 1), (255, 0), (495, 0), (511, 0), (1023, 0), (1057, 1), (1059, 1), (1063, 1), (1071, 1), (1087, 0), (1123, 1), (1127, 0), (1135, 0), (1151, 0), (1255, 1), (1263, 0), (1279, 0), (1519, (-1)), (1535, 0), (2047, 0), (3171, 3), (3175, 1), (3183, 0), (3199, 0), (3303, (-1)), (3311, 0), (3327, 0), (3567, (-1)), (3583, 0), (4095, 0), (7399, (-3)), (7407, (-1)), (7423, 0), (7663, (-1)), (7679, 0), (8191, 0), (15855, (-1)), (15871, 0), (16383, 0), (32767, 0)]

def row9 : Line where
  base := (9, 3)
  n := 15
  meetAt i := (if i < 7 then (if i < 3 then (if i < 1 then (0, 8) else (if i < 2 then (0, 7) else (0, 6))) else (if i < 5 then (if i < 4 then (0, 5) else (0, 4)) else (if i < 6 then (1, 8) else (1, 7)))) else (if i < 11 then (if i < 9 then (if i < 8 then (1, 6) else (1, 5)) else (if i < 10 then (1, 4) else (2, 8))) else (if i < 13 then (if i < 12 then (2, 7) else (2, 6)) else (if i < 14 then (2, 5) else (2, 4)))))
  mark i := (if i < 7 then (if i < 3 then (if i < 1 then 140 else (if i < 2 then 140 else 45)) else (if i < 5 then (if i < 4 then 39 else 33) else (if i < 6 then 140 else 83))) else (if i < 11 then (if i < 9 then (if i < 8 then 79 else 73) else (if i < 10 then 140 else 111)) else (if i < 13 then (if i < 12 then 109 else 105) else (if i < 14 then 140 else 140))))
  req i := (if i < 7 then (if i < 3 then (if i < 1 then [] else (if i < 2 then [0] else [1])) else (if i < 5 then (if i < 4 then [2] else [3]) else (if i < 6 then [0] else [1, 5]))) else (if i < 11 then (if i < 9 then (if i < 8 then [2, 6] else [3, 7]) else (if i < 10 then [4, 8] else [5])) else (if i < 13 then (if i < 12 then [6, 10] else [7, 11]) else (if i < 14 then [8, 12] else [9, 13]))))
  signals i := (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 648444782480821247813453409)) else (if i < 5 then (if i < 4 then 648444782480821179093972577 else 648444782480821178020230689) else (if i < 6 then 0 else 648444782480825645775009057))) else (if i < 11 then (if i < 9 then (if i < 8 then 648444782480821247728235809 else 648444782480821179008754977) else (if i < 10 then 0 else 648444782479677406686295329)) else (if i < 13 then (if i < 12 then 648444782479395931692807457 else 648444782479391533646034209) else (if i < 14 then 0 else 0))))

def table9 : Walk.Table :=
  [(0, 1), (1, 1), (3, 1), (7, 1), (15, 1), (31, 1), (33, 1), (35, 1), (39, 1), (47, 1), (63, 1), (99, 1), (103, 1), (111, 1), (127, 1), (231, 1), (239, 1), (255, 1), (495, 1), (511, 1), (1023, 1), (1057, 2), (1059, 2), (1063, 2), (1071, 2), (1087, 1), (1123, 2), (1127, 1), (1135, 1), (1151, 0), (1255, 1), (1263, 1), (1279, 0), (1519, 0), (1535, 0), (2047, 0), (3171, 3), (3175, 1), (3183, 1), (3199, 0), (3303, (-1)), (3311, 0), (3327, 0), (3567, 0), (3583, 0), (4095, 0), (7399, (-3)), (7407, (-1)), (7423, 0), (7663, 0), (7679, 0), (8191, 0), (15855, 0), (15871, 0), (16383, 0), (32767, 0)]

def row10 : Line where
  base := (0, 5)
  n := 16
  meetAt i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (1, 9) else (1, 8)) else (if i < 3 then (1, 7) else (1, 6))) else (if i < 6 then (if i < 5 then (2, 9) else (2, 8)) else (if i < 7 then (2, 7) else (2, 6)))) else (if i < 12 then (if i < 10 then (if i < 9 then (3, 9) else (3, 8)) else (if i < 11 then (3, 7) else (3, 6))) else (if i < 14 then (if i < 13 then (4, 9) else (4, 8)) else (if i < 15 then (4, 7) else (4, 6)))))
  mark i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 140 else 140) else (if i < 3 then 8 else 6)) else (if i < 6 then (if i < 5 then 140 else 22) else (if i < 7 then 20 else 18))) else (if i < 12 then (if i < 10 then (if i < 9 then 38 else 36) else (if i < 11 then 34 else 140)) else (if i < 14 then (if i < 13 then 48 else 46) else (if i < 15 then 140 else 140))))
  req i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then [] else [0]) else (if i < 3 then [1] else [2])) else (if i < 6 then (if i < 5 then [0] else [1, 4]) else (if i < 7 then [2, 5] else [3, 6]))) else (if i < 12 then (if i < 10 then (if i < 9 then [4] else [5, 8, 3]) else (if i < 11 then [6, 9] else [7, 10])) else (if i < 14 then (if i < 13 then [8] else [9, 12]) else (if i < 15 then [10, 13] else [11, 14]))))
  signals i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 648444408897653077894854753 else 648444408879638610665891937)) else (if i < 6 then (if i < 5 then 0 else 648444410050578980480301153) else (if i < 7 then 648444408897653077826680929 else 648444408879638610597718113))) else (if i < 12 then (if i < 10 then (if i < 9 then 648444483836692983341201505 else 648444410049435213509507169) else (if i < 11 then 648444408896509310855886945 else 0)) else (if i < 14 then (if i < 13 then 648444184005044191523059809 else 648444110217786421691365473) else (if i < 15 then 0 else 0))))

def table10 : Walk.Table :=
  [(0, 6), (1, 6), (3, 6), (7, 6), (15, 6), (17, 6), (19, 6), (23, 6), (31, 6), (51, 6), (55, 6), (63, 6), (119, 5), (127, 4), (255, 2), (273, 6), (275, 6), (279, 6), (287, 6), (307, 6), (311, 5), (319, 4), (375, 4), (383, 3), (511, 0), (831, 3), (895, 2), (1023, 0), (1919, 0), (2047, 0), (4095, 0), (4369, 6), (4371, 6), (4375, 6), (4383, 6), (4403, 6), (4407, 5), (4415, 4), (4471, 4), (4479, 2), (4607, 0), (4927, 1), (4991, 1), (5119, 0), (6015, 0), (6143, 0), (8191, 0), (13119, (-2)), (13183, 0), (13311, 0), (14207, 0), (14335, 0), (16383, 0), (30591, 0), (30719, 0), (32767, 0), (65535, 0)]

def row11 : Line where
  base := (1, 6)
  n := 16
  meetAt i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (2, 0) else (2, 9)) else (if i < 3 then (2, 8) else (2, 7))) else (if i < 6 then (if i < 5 then (3, 0) else (3, 9)) else (if i < 7 then (3, 8) else (3, 7)))) else (if i < 12 then (if i < 10 then (if i < 9 then (4, 0) else (4, 9)) else (if i < 11 then (4, 8) else (4, 7))) else (if i < 14 then (if i < 13 then (5, 0) else (5, 9)) else (if i < 15 then (5, 8) else (5, 7)))))
  mark i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 140 else 140) else (if i < 3 then 64 else 62)) else (if i < 6 then (if i < 5 then 140 else 78) else (if i < 7 then 76 else 74))) else (if i < 12 then (if i < 10 then (if i < 9 then 3 else 90) else (if i < 11 then 88 else 140)) else (if i < 14 then (if i < 13 then 7 else 96) else (if i < 15 then 140 else 140))))
  req i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then [] else [0]) else (if i < 3 then [1] else [2])) else (if i < 6 then (if i < 5 then [0] else [1, 4]) else (if i < 7 then [2, 5] else [3, 6]))) else (if i < 12 then (if i < 10 then (if i < 9 then [4] else [5, 8]) else (if i < 11 then [6, 9] else [7, 10])) else (if i < 14 then (if i < 13 then [8] else [9, 12]) else (if i < 15 then [10, 13] else [11, 14]))))
  signals i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 647225814713476804218241540 else 647221091194068031919669764)) else (if i < 6 then (if i < 5 then 0 else 647528119954494739233948160) else (if i < 7 then 647225814712333312125354496 else 647221091192924539826782720))) else (if i < 12 then (if i < 10 then (if i < 9 then 648444483836692983341201505 else 647527820194903541453734144) else (if i < 11 then 647225514952742114345140480 else 0)) else (if i < 14 then (if i < 13 then 648444184005044191523059809 else 646300004909357433698156800) else (if i < 15 then 0 else 0))))

def table11 : Walk.Table :=
  [(0, 4), (1, 4), (3, 4), (7, 4), (15, 4), (17, 4), (19, 4), (23, 4), (31, 4), (51, 4), (55, 4), (63, 4), (119, 4), (127, 4), (255, 3), (273, 4), (275, 4), (279, 4), (287, 4), (307, 4), (311, 3), (319, 3), (375, 2), (383, 2), (511, 1), (819, 4), (823, 2), (831, 2), (887, 0), (895, 1), (1023, 0), (1911, (-2)), (1919, 0), (2047, 0), (4095, 0), (4369, 4), (4371, 4), (4375, 4), (4383, 5), (4403, 4), (4407, 2), (4415, 3), (4471, 1), (4479, 2), (4607, 0), (4915, 4), (4919, 1), (4927, 1), (4983, 0), (4991, 1), (5119, 0), (6007, (-1)), (6015, 0), (6143, 0), (8191, 0), (13107, 2), (13111, 0), (13119, (-1)), (13175, 0), (13183, 0), (13311, 0), (14199, 0), (14207, 0), (14335, 0), (16383, 0), (30583, 0), (30591, 0), (30719, 0), (32767, 0), (65535, 0)]

def row12 : Line where
  base := (2, 7)
  n := 16
  meetAt i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (3, 1) else (3, 0)) else (if i < 3 then (3, 9) else (3, 8))) else (if i < 6 then (if i < 5 then (4, 1) else (4, 0)) else (if i < 7 then (4, 9) else (4, 8)))) else (if i < 12 then (if i < 10 then (if i < 9 then (5, 1) else (5, 0)) else (if i < 11 then (5, 9) else (5, 8))) else (if i < 14 then (if i < 13 then (6, 1) else (6, 0)) else (if i < 15 then (6, 9) else (6, 8)))))
  mark i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 140 else 140) else (if i < 3 then 108 else 106)) else (if i < 6 then (if i < 5 then 140 else 15) else (if i < 7 then 118 else 116))) else (if i < 12 then (if i < 10 then (if i < 9 then 59 else 21) else (if i < 11 then 124 else 140)) else (if i < 14 then (if i < 13 then 63 else 25) else (if i < 15 then 140 else 140))))
  req i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then [] else [0]) else (if i < 3 then [1] else [2])) else (if i < 6 then (if i < 5 then [0] else [1, 4]) else (if i < 7 then [2, 5] else [3, 6]))) else (if i < 12 then (if i < 10 then (if i < 9 then [4] else [5, 8, 3]) else (if i < 11 then [6, 9] else [7, 10])) else (if i < 14 then (if i < 13 then [8] else [9, 12]) else (if i < 15 then [10, 13] else [11, 14]))))
  signals i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 607945029655589630397157729 else 588299911299875611469975905)) else (if i < 6 then (if i < 5 then 0 else 647528119954494739233948160) else (if i < 7 then 607944734507684446749364321 else 588299616151970427822182497))) else (if i < 12 then (if i < 10 then (if i < 9 then 647527820194903541453738305 else 647527820194903541453734144) else (if i < 11 then 606735808688069542696734817 else 0)) else (if i < 14 then (if i < 13 then 646300004909357433698160961 else 646300004909357433698156800) else (if i < 15 then 0 else 0))))

def table12 : Walk.Table :=
  [(0, 7), (1, 7), (3, 7), (7, 7), (15, 7), (17, 7), (19, 7), (23, 7), (31, 7), (51, 7), (55, 7), (63, 7), (119, 7), (127, 7), (255, 5), (273, 7), (275, 7), (279, 7), (287, 7), (307, 7), (311, 6), (319, 4), (375, 5), (383, 4), (511, 3), (831, 3), (895, 2), (1023, 1), (1919, 0), (2047, 0), (4095, 0), (4369, 7), (4371, 7), (4375, 7), (4383, 7), (4403, 7), (4407, 6), (4415, 5), (4471, 5), (4479, 3), (4607, 1), (4927, 2), (4991, 1), (5119, 0), (6015, 0), (6143, 0), (8191, 0), (13119, 0), (13183, 0), (13311, 0), (14207, 0), (14335, 0), (16383, 0), (30591, 0), (30719, 0), (32767, 0), (65535, 0)]

def row13 : Line where
  base := (3, 8)
  n := 16
  meetAt i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (4, 2) else (4, 1)) else (if i < 3 then (4, 0) else (4, 9))) else (if i < 6 then (if i < 5 then (5, 2) else (5, 1)) else (if i < 7 then (5, 0) else (5, 9)))) else (if i < 12 then (if i < 10 then (if i < 9 then (6, 2) else (6, 1)) else (if i < 11 then (6, 0) else (6, 9))) else (if i < 14 then (if i < 13 then (7, 2) else (7, 1)) else (if i < 15 then (7, 0) else (7, 9)))))
  mark i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 140 else 140) else (if i < 3 then 31 else 132)) else (if i < 6 then (if i < 5 then 140 else 71) else (if i < 7 then 37 else 136))) else (if i < 12 then (if i < 10 then (if i < 9 then 103 else 77) else (if i < 11 then 43 else 140)) else (if i < 14 then (if i < 13 then 107 else 81) else (if i < 15 then 140 else 140))))
  req i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then [] else [0]) else (if i < 3 then [1] else [2])) else (if i < 6 then (if i < 5 then [0] else [1, 4]) else (if i < 7 then [2, 5] else [3, 6]))) else (if i < 12 then (if i < 10 then (if i < 9 then [4] else [5, 8]) else (if i < 11 then [6, 9] else [7, 10])) else (if i < 14 then (if i < 13 then [8] else [9, 12]) else (if i < 15 then [10, 13] else [11, 14]))))
  signals i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 607945029655589630397157729 else 648443203605123898563651681)) else (if i < 6 then (if i < 5 then 0 else 607944734507684446749630625) else (if i < 7 then 607944734507684446749364321 else 648443203533066029647800417))) else (if i < 12 then (if i < 10 then (if i < 9 then 606735808688074010536730785 else 606735808688069542697001121) else (if i < 11 then 606735808688069542696734817 else 0)) else (if i < 14 then (if i < 13 then 529364556232720151168442529 else 529364556232715683328712865) else (if i < 15 then 0 else 0))))

def table13 : Walk.Table :=
  [(0, 5), (1, 5), (3, 5), (7, 5), (15, 5), (17, 5), (19, 5), (23, 5), (31, 5), (51, 5), (55, 5), (63, 5), (119, 5), (127, 5), (255, 4), (273, 5), (275, 5), (279, 5), (287, 5), (307, 5), (311, 4), (319, 4), (375, 4), (383, 3), (511, 2), (819, 5), (823, 4), (831, 3), (887, 2), (895, 2), (1023, 1), (1911, 0), (1919, 0), (2047, 1), (4095, 1), (4369, 5), (4371, 5), (4375, 5), (4383, 5), (4403, 5), (4407, 4), (4415, 3), (4471, 3), (4479, 2), (4607, 0), (4915, 5), (4919, 3), (4927, 2), (4983, 2), (4991, 1), (5119, 0), (6007, 0), (6015, 0), (6143, 0), (8191, 0), (13107, 3), (13111, 2), (13119, 2), (13175, 0), (13183, 0), (13311, 0), (14199, 0), (14207, 0), (14335, 0), (16383, 0), (30583, 0), (30591, 0), (30719, 0), (32767, 0), (65535, 0)]

def row14 : Line where
  base := (4, 9)
  n := 16
  meetAt i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (5, 3) else (5, 2)) else (if i < 3 then (5, 1) else (5, 0))) else (if i < 6 then (if i < 5 then (6, 3) else (6, 2)) else (if i < 7 then (6, 1) else (6, 0)))) else (if i < 12 then (if i < 10 then (if i < 9 then (7, 3) else (7, 2)) else (if i < 11 then (7, 1) else (7, 0))) else (if i < 14 then (if i < 13 then (8, 3) else (8, 2)) else (if i < 15 then (8, 1) else (8, 0)))))
  mark i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 140 else 140) else (if i < 3 then 87 else 49)) else (if i < 6 then (if i < 5 then 140 else 115) else (if i < 7 then 91 else 53))) else (if i < 12 then (if i < 10 then (if i < 9 then 131 else 119) else (if i < 11 then 95 else 140)) else (if i < 14 then (if i < 13 then 133 else 121) else (if i < 15 then 140 else 140))))
  req i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then [] else [0]) else (if i < 3 then [1] else [2])) else (if i < 6 then (if i < 5 then [0] else [1, 4]) else (if i < 7 then [2, 5] else [3, 6]))) else (if i < 12 then (if i < 10 then (if i < 9 then [4] else [5, 8]) else (if i < 11 then [6, 9] else [7, 10])) else (if i < 14 then (if i < 13 then [8] else [9, 12]) else (if i < 15 then [10, 13] else [11, 14]))))
  signals i := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 648443203605123898580695137 else 648443203605123898563651681)) else (if i < 6 then (if i < 5 then 0 else 648443203533351971407542369) else (if i < 7 then 648443203533066029664843873 else 648443203533066029647800417))) else (if i < 12 then (if i < 10 then (if i < 9 then 648443273879560558747596897 else 648443198921648360793061473) else (if i < 11 then 648443198921362419050362977 else 0)) else (if i < 14 then (if i < 13 then 648442978730529479420819553 else 648442903772617281466284129) else (if i < 15 then 0 else 0))))

def table14 : Walk.Table :=
  [(0, 4), (1, 4), (3, 4), (7, 4), (15, 4), (17, 4), (19, 4), (23, 4), (31, 4), (51, 4), (55, 4), (63, 4), (119, 5), (127, 4), (255, 2), (273, 4), (275, 4), (279, 4), (287, 4), (307, 4), (311, 4), (319, 3), (375, 3), (383, 2), (511, 0), (819, 4), (823, 3), (831, 2), (887, 2), (895, 1), (1023, 0), (1911, 0), (1919, 0), (2047, 0), (4095, 0), (4369, 4), (4371, 4), (4375, 4), (4383, 4), (4403, 4), (4407, 3), (4415, 4), (4471, 2), (4479, 2), (4607, 0), (4915, 4), (4919, 2), (4927, 2), (4983, 1), (4991, 1), (5119, 0), (6007, 0), (6015, 0), (6143, 0), (8191, 0), (13107, 2), (13111, 0), (13119, 0), (13175, 0), (13183, 0), (13311, 0), (14199, 0), (14207, 0), (14335, 0), (16383, 0), (30583, 0), (30591, 0), (30719, 0), (32767, 0), (65535, 0)]

def board (i : Fin 15) : Line := (if i.val < 7 then (if i.val < 3 then (if i.val < 1 then row0 else (if i.val < 2 then row1 else row2)) else (if i.val < 5 then (if i.val < 4 then row3 else row4) else (if i.val < 6 then row5 else row6))) else (if i.val < 11 then (if i.val < 9 then (if i.val < 8 then row7 else row8) else (if i.val < 10 then row9 else row10)) else (if i.val < 13 then (if i.val < 12 then row11 else row12) else (if i.val < 14 then row13 else row14))))

def target (i : Fin 15) : ℤ := (if i.val < 7 then (if i.val < 3 then (if i.val < 1 then 1 else (if i.val < 2 then 1 else 1)) else (if i.val < 5 then (if i.val < 4 then 0 else 2) else (if i.val < 6 then 1 else 0))) else (if i.val < 11 then (if i.val < 9 then (if i.val < 8 then 2 else 1) else (if i.val < 10 then 1 else 6)) else (if i.val < 13 then (if i.val < 12 then 4 else 7) else (if i.val < 14 then 5 else 4))))

def certificate (i : Fin 15) : Walk.Table := (if i.val < 7 then (if i.val < 3 then (if i.val < 1 then table0 else (if i.val < 2 then table1 else table2)) else (if i.val < 5 then (if i.val < 4 then table3 else table4) else (if i.val < 6 then table5 else table6))) else (if i.val < 11 then (if i.val < 9 then (if i.val < 8 then table7 else table8) else (if i.val < 10 then table9 else table10)) else (if i.val < 13 then (if i.val < 12 then table11 else table12) else (if i.val < 14 then table13 else table14))))

end Decagon

noncomputable section
namespace Decagon

def earlier (p q : Edge) : Bool :=
  (p.1 == q.1 || around q.1 q.2 p.1) &&
  (p.2 == q.2 || around q.1 q.2 p.2) &&
  (around q.1 q.2 p.1 || around q.1 q.2 p.2)

def separated (p q : Edge) : Bool :=
  p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

variable {c p q : Edge}

lemma separated_iff : separated p q = true ↔
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  simp [separated,and_assoc]

lemma across_distinct (h : across c p = true) :
    c.1 ≠ p.1 ∧ c.1 ≠ c.2 ∧ c.1 ≠ p.2 ∧ p.1 ≠ c.2 ∧ p.1 ≠ p.2 ∧ c.2 ≠ p.2 := by
  simp only [across_iff,Fin.lt_def,ne_eq,Fin.ext_iff] at h ⊢
  omega

lemma separate_injective (hp : across c p = true) (hq : across c q = true)
    (h : separated p q = true) : Function.Injective ![c.1,p.1,c.2,p.2,q.1,q.2] := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := across_distinct hp
  obtain ⟨h04,_,h05,h42,h45,h25⟩ := across_distinct hq
  obtain ⟨h14,h15,h34,h35⟩ := separated_iff.mp h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; have := hij.symm; contradiction)

namespace Frame

variable (d : Frame)

lemma earlier_lt (hp : across c p = true) (hq : across c q = true) (h : earlier p q = true) :
    d.param c p < d.param c q := by
  simp only [earlier,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  apply (d.param_lt_iff_pos hq).mpr
  refine orient_pos_of_openSegment (d.quad hp).open_right ?_ ?_ ?_
  · rcases ha with h|h
    · rw [h]
      simp [orient,det]
    · exact (d.pos h).le
  · rcases hb with h|h
    · rw [h]
      simp [orient,det,mul_comm]
    · exact (d.pos h).le
  · exact hc.imp (fun h => d.pos h) (fun h => d.pos h)

lemma separate_ne (hp : across c p = true) (hq : across c q = true) (h : separated p q = true) :
    d.param c p ≠ d.param c q :=
  d.param_ne hp hq (separate_injective hp hq h)

end Frame
end Decagon
end

namespace Decagon

noncomputable def Frame.time (d : Frame) (l : Line) (i : ℕ) : ℝ :=
  d.param l.base (l.meetAt i)

def precedes (c p q : Edge) : Bool :=
  earlier p q ||
  (c == (0,5) && p == (1,6) && q == (3,8)) ||
  (c == (2,7) && p == (3,8) && q == (5,0))

lemma Frame.precedes_lt (d : Frame) (hd : d.aligned) {c p q : Edge}
    (hp : across c p = true) (hq : across c q = true) (h : precedes c p q = true) :
    d.param c p < d.param c q := by
  simp only [precedes,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (h|⟨⟨rfl,rfl⟩,rfl⟩)|⟨⟨rfl,rfl⟩,rfl⟩
  · exact d.earlier_lt hp hq h
  · exact (d.param_lt_iff_pos hq).mpr hd.1
  · exact (d.param_lt_iff_pos hq).mpr hd.2

/-- Only the lower half of the symmetric pair check is needed. -/
def Line.ordered (l : Line) : Bool :=
  (List.range l.n).all fun i =>
    across l.base (l.meetAt i) &&
    (List.range i).all (fun j =>
      separated (l.meetAt i) (l.meetAt j) ||
      earlier (l.meetAt i) (l.meetAt j) ||
      earlier (l.meetAt j) (l.meetAt i)) &&
    (l.req i).all (fun j =>
      decide (j < l.n) && precedes l.base (l.meetAt j) (l.meetAt i))

lemma Line.ordered_sound {l : Line} (h : l.ordered = true) (d : Frame) (hd : d.aligned) :
    (∀ i < l.n, across l.base (l.meetAt i) = true) ∧
    Set.InjOn (d.time l) (↑(Finset.range l.n) : Set ℕ) ∧
    (∀ i < l.n, ∀ j ∈ l.req i, j < l.n ∧ d.time l j < d.time l i) := by
  simp only [ordered,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at h
  have hc (i : ℕ) (hi : i < l.n) := (h i hi).1.1
  have he (i j : ℕ) (hi : i < l.n) (hj : j < i) : d.time l i ≠ d.time l j := by
    have hp := hc i hi
    have hq := hc j (hj.trans hi)
    rcases (h i hi).1.2 j hj with (hs|hs)|hs
    · exact d.separate_ne hp hq hs
    · exact (d.earlier_lt hp hq hs).ne
    · exact (d.earlier_lt hq hp hs).ne'
  refine ⟨hc,?_,?_⟩
  · intro i hi j hj hij
    apply le_antisymm
    · exact le_of_not_gt (fun hlt => he i j (Finset.mem_range.mp hi) hlt hij)
    · exact le_of_not_gt (fun hlt => he j i (Finset.mem_range.mp hj) hlt hij.symm)
  · intro i hi j hj
    obtain ⟨hj',hp⟩ := (h i hi).2 j hj
    exact ⟨hj',d.precedes_lt hd (hc j hj') (hc i hi) hp⟩

end Decagon

namespace Decagon

set_option maxHeartbeats 2000000 in
lemma ordered_all (i : Fin 15) : (board i).ordered = true := by
  revert i
  decide +kernel

end Decagon

namespace Decagon

def sameEdge (p q : Edge) : Bool := p == q || p == q.swap

def onPair (c p : Edge) (m : ℕ) : Bool :=
  across (diag m) (other m) &&
  ((sameEdge (diag m) c && sameEdge (other m) p) ||
   (sameEdge (diag m) p && sameEdge (other m) c))

def direct (c q : Edge) : Bool :=
  around q.1 q.2 c.1 && around q.1 q.2 c.2

def goodFlag (l : Line) (k r : ℕ) (u : Edge) : Bool :=
  if r < 16 then
    decide (r < l.n) && l.meetAt r == u.swap
  else if r < 32 then
    decide (r-16 < l.n ∧ r-16 ≠ k) && l.meetAt (r-16) == u
  else if r == 33 then direct l.base u
  else direct l.base u.swap

def name (t : ℕ) : ℕ := anchors ⟨(t / 2) % 70, Nat.mod_lt _ (by decide)⟩

def testCell (l : Line) (k : ℕ) : Bool :=
  if l.mark k < 140 then
    let m := name (l.mark k)
    onPair l.base (l.meetAt k) m &&
      (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
        decide (j ≤ i) || goodFlag l k (signal l k i j) (remPoint m i,remPoint m j)
  else true

def Line.test (l : Line) : Bool := (List.range l.n).all (testCell l)

noncomputable section
namespace Frame

variable (d : Frame) {c p q : Edge} {m : ℕ}

lemma follows {x : Pt} (h : sameEdge p q = true)
    (hx : x ∈ convexHull ℝ ({d.pt q.1, d.pt q.2} : Set Pt)) :
    x ∈ convexHull ℝ ({d.pt p.1, d.pt p.2} : Set Pt) := by
  simp only [sameEdge,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h|h
  · rwa [h]
  rw [h,Prod.fst_swap,Prod.snd_swap,Set.pair_comm]
  exact hx

lemma atCross_of_pair (hc : across c p = true) (h : onPair c p m = true) :
    d.atCross c p = d.atCross (diag m) (other m) := by
  simp only [onPair,Bool.and_eq_true,Bool.or_eq_true] at h
  have ha := d.quad hc
  apply (d.quad h.1).unique
  · rcases h.2 with ⟨a,_⟩|⟨a,_⟩
    · exact d.follows a ha.left
    · exact d.follows a ha.right
  · rcases h.2 with ⟨_,b⟩|⟨_,b⟩
    · exact d.follows b ha.right
    · exact d.follows b ha.left

lemma positive_flag (hc : across c p = true) (h : direct c q = true) :
    0 < orient (d.pt q.1) (d.pt q.2) (d.atCross c p) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact (d.quad hc).pos_of_same_left (d.pos ha) (d.pos hb)

lemma read_correct {l : Line} {k s r : ℕ}
    (ha : ∀ i < l.n, across l.base (l.meetAt i) = true)
    (hk : k < l.n)
    (hs : ∀ i < l.n, s.testBit i = true ↔ d.time l i < d.time l k)
    (hn : Set.InjOn (d.time l) (↑(Finset.range l.n) : Set ℕ))
    (h : goodFlag l k r q = true) :
    readFlag s r = true ↔
      0 < orient (d.pt q.1) (d.pt q.2) (d.atCross l.base (l.meetAt k)) := by
  unfold goodFlag at h
  unfold readFlag
  split at h
  next e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have h₁ := d.param_gt_iff_neg (p:=l.meetAt k) (ha r h.1)
    rw [h.2,Prod.fst_swap,Prod.snd_swap,orient_flip (d.pt q.2),neg_lt_zero] at h₁
    rw [ite_eq_left e,hs _ h.1]
    unfold time
    rw [h.2]
    exact h₁
  next e =>
    rw [ite_eq_right e]
    split at h
    next f =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      have h₁ := d.param_lt_iff_pos (p:=l.meetAt k) (ha (r-16) h.1.1)
      have h₂ : d.time l k ≠ d.time l (r-16) := fun he => h.1.2
        (hn (Finset.mem_range.mpr h.1.1) (Finset.mem_range.mpr hk) he.symm)
      rw [ite_eq_left f,Bool.not_eq_true',Bool.eq_false_iff,Ne,hs _ h.1.1,not_lt,
        show d.time l k ≤ d.time l (r-16) ↔ d.time l k < d.time l (r-16) from
          ⟨fun e' => lt_of_le_of_ne e' h₂,le_of_lt⟩]
      unfold time
      rw [h₁,h.2]
    next f =>
      rw [ite_eq_right f]
      split at h
      next hr =>
        exact iff_of_true hr (d.positive_flag (ha _ hk) h)
      next hr =>
        have h₁ := d.positive_flag (ha _ hk) h
        rw [Prod.fst_swap,Prod.snd_swap,orient_flip] at h₁
        exact iff_of_false hr (not_lt.mpr (neg_pos.mp h₁).le)

end Frame
end
end Decagon

namespace Decagon

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem tests_all (i : Fin 15) : (board i).test = true := by
  revert i
  decide +kernel

end Decagon

noncomputable section
namespace Decagon.Frame
open Finset

variable (d : Frame)

def price (t : ℕ) : ℤ := charge t (d.realMask (name t))

lemma price_extra (t : ℕ) (ht : 140 ≤ t) : d.price t = 0 := by
  simp only [price,charge,ite_eq_right (not_lt.mpr ht)]

set_option maxHeartbeats 1100000 in
lemma cost_le {l : Line} (ho : l.ordered = true) (hd : d.aligned)
    (h : l.test = true) (k : ℕ) (hk : k < l.n)
    (s : ℕ) (hs : ∀ j < l.n, s.testBit j = true ↔ d.time l j < d.time l k) :
    l.cost s k ≤ d.price (l.mark k) := by
  by_cases hm : l.mark k < 140
  · apply le_of_eq
    refine charge_congr (f:=flags l k s) (g:=d.realMask (name (l.mark k))) (l.mark k) ?_
    intro i j hij
    have hh := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    rw [testCell,ite_eq_left hm] at hh
    obtain ⟨hpair,hflag⟩ := Bool.and_eq_true_iff.mp hh
    have hg := List.all_eq_true.mp (List.all_eq_true.mp hflag i (List.mem_finRange _)) j
      (List.mem_finRange _)
    simp only [decide_eq_false (not_le.mpr hij),Bool.false_or] at hg
    obtain ⟨ha,hi,_⟩ := Line.ordered_sound ho d hd
    have he := d.atCross_of_pair (ha k hk) hpair
    rw [Bool.eq_iff_iff,realMask,decide_eq_true_eq,← he]
    exact d.read_correct (q:=(remPoint (name (l.mark k)) i,remPoint (name (l.mark k)) j))
      (r:=signal l k i j) ha hk hs hi hg
  simp only [price,Line.cost,charge,ite_eq_right hm,le_refl]

theorem line_bound (hd : d.aligned) {l : Line}
    (ho : l.ordered = true) (h : l.test = true) {b : ℤ} {t : Walk.Table}
    (hc : Walk.check l.n l.req l.cost b t = true) :
    b ≤ ∑ i ∈ range l.n, d.price (l.mark i) := by
  obtain ⟨_,hi,hr⟩ := Line.ordered_sound ho d hd
  exact Walk.sound hc (d.time l) (fun i => d.price (l.mark i)) hi hr (d.cost_le ho hd h)

lemma pair_price (i : Fin 70) :
    d.price (2*i.val) + d.price (2*i.val+1) =
      2 * (half (weight d.P (d.key (anchors i))) : ℤ) := by
  have he : name (2*i.val) = anchors i := by
    unfold name
    apply congrArg anchors
    apply Fin.ext
    simp only
    omega
  have he' : name (2*i.val+1) = anchors i := by
    unfold name
    apply congrArg anchors
    apply Fin.ext
    simp only
    omega
  rw [price,price,he,he',charge_pair,d.key_weight]

end Decagon.Frame
end

namespace Decagon
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound0 : Walk.check row0.n row0.req row0.cost 1 table0 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound1 : Walk.check row1.n row1.req row1.cost 1 table1 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound2 : Walk.check row2.n row2.req row2.cost 1 table2 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound3 : Walk.check row3.n row3.req row3.cost 0 table3 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound4 : Walk.check row4.n row4.req row4.cost 2 table4 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound5 : Walk.check row5.n row5.req row5.cost 1 table5 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound6 : Walk.check row6.n row6.req row6.cost 0 table6 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound7 : Walk.check row7.n row7.req row7.cost 2 table7 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound8 : Walk.check row8.n row8.req row8.cost 1 table8 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound9 : Walk.check row9.n row9.req row9.cost 1 table9 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound10 : Walk.check row10.n row10.req row10.cost 6 table10 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound11 : Walk.check row11.n row11.req row11.cost 4 table11 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound12 : Walk.check row12.n row12.req row12.cost 7 table12 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound13 : Walk.check row13.n row13.req row13.cost 5 table13 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bound14 : Walk.check row14.n row14.req row14.cost 4 table14 = true := by
  decide +kernel


lemma bounds_all (i : Fin 15) :
    Walk.check (board i).n (board i).req (board i).cost (target i) (certificate i) = true := by
  fin_cases i
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14

end Decagon

namespace Decagon

private lemma total_rows (n : Fin 15 → ℕ) (tag : Fin 15 → ℕ → ℕ) (price : ℕ → ℤ)
    (s : List (Fin 15)) :
    ((s.flatMap (fun l => (List.range (n l)).map (tag l))).map price).sum =
      (s.map (fun l => ∑ j ∈ Finset.range (n l), price (tag l j))).sum := by
  induction s with
  | nil => rfl
  | cons l s ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_map]
    congr 1

private lemma total_filter (s : List ℕ) (price : ℕ → ℤ)
    (hprice : ∀ i, 140 ≤ i → price i = 0) :
    (s.map price).sum = ((s.filter fun i => decide (i < 140)).map price).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    by_cases h : i < 140
    · simp [h,ih]
    · simp [h,hprice i (Nat.le_of_not_lt h),ih]

private lemma total_double (price : ℕ → ℤ) (m : ℕ) :
    ((List.range (2*m)).map price).sum =
      ∑ i : Fin m, (price (2*i.val) + price (2*i.val+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.sum_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Fin.val_castSucc,Fin.val_last,add_assoc]

private def board_tags : List ℕ :=
  ((List.finRange 15).flatMap fun l =>
    (List.range (board l).n).map (board l).mark).filter fun t => decide (t < 140)

set_option maxHeartbeats 3000000 in
private theorem board_tags_perm : board_tags.Perm (List.range 140) := by
  have h : List.insertionSort (· ≤ ·) board_tags = List.range 140 := by decide +kernel
  rw [← h]
  exact (List.perm_insertionSort _ _).symm

lemma sum_board (price : ℕ → ℤ) (hprice : ∀ i, 140 ≤ i → price i = 0) :
    (∑ l : Fin 15, ∑ j ∈ Finset.range (board l).n, price ((board l).mark j)) =
      ∑ i : Fin 70, (price (2*i.val) + price (2*i.val+1)) := by
  have e := total_rows (fun l => (board l).n) (fun l => (board l).mark) price (List.finRange 15)
  rw [← List.ofFn_eq_map, List.sum_ofFn] at e
  rw [← e,total_filter _ price hprice]
  exact (board_tags_perm.map price).sum_eq.trans (total_double price 70)

lemma sum_target : (∑ l : Fin 15, target l) = 36 := by
  rw [← List.sum_ofFn]
  decide +kernel

end Decagon

namespace Decagon.Frame
open Finset

lemma lower_bound (d : Frame) (hd : d.aligned) :
    18 ≤ numWeight d.P 2 + 2 * numWeight d.P 4 := by
  have hs : (∑ i : Fin 15, target i) ≤
      ∑ i : Fin 15, ∑ j ∈ range (board i).n, d.price ((board i).mark j) :=
    sum_le_sum fun i _ => d.line_bound hd (ordered_all i) (tests_all i) (bounds_all i)
  rw [sum_target, sum_board d.price d.price_extra] at hs
  simp_rw [d.pair_price] at hs
  rw [← Finset.mul_sum] at hs
  have hl : (18:ℤ) ≤ ∑ i : Fin 70, (half (weight d.P (d.key (anchors i))) : ℤ) := by
    omega
  have h : 18 ≤ ∑ i : Fin 70, half (weight d.P (d.key (anchors i))) := by
    exact_mod_cast hl
  exact h.trans (sum_weight_le d.P (d.key ∘ anchors) d.key_inj)

end Decagon.Frame

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.SierksmaWeightedCrossingsInConvexPosition : (by
  classical
  exact
    let valid := fun (P : Fin 10 → ℝ × ℝ) (F : Finset (Finset (Fin 10))) =>
      F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 10, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : ℝ × ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))
    ∀ P : Fin 10 → ℝ × ℝ, Function.Injective P →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i ∉ affineSpan ℝ ({P j, P k} : Set (ℝ × ℝ))) →
    (∀ σ : Fin 6 → Fin 10, Function.Injective σ →
      ¬ ∃ y : ℝ × ℝ, y ∈ affineSpan ℝ ({P (σ 0), P (σ 1)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 2), P (σ 3)} : Set (ℝ × ℝ)) ∧
        y ∈ affineSpan ℝ ({P (σ 4), P (σ 5)} : Set (ℝ × ℝ))) →
    (∀ i, P i ∉ convexHull ℝ (P '' {j | j ≠ i})) →
    let V := Finset.univ.filter (valid P)
    let anchor := fun F : Finset (Finset (Fin 10)) => F.filter (fun B => B.card = 2)
    let w := fun A => (V.filter (fun F => anchor F = A)).card
    let D := fun k : ℕ => ((V.image anchor).filter (fun A => w A = k)).card
    18 ≤ D 2 + 2 * D 4) := by
  classical
  intro valid P hinj hcol hconc hext V anchor w D
  obtain ⟨e,he⟩ := Decagon.cyclic_order P hinj hcol hext
  let d : Decagon.Frame := ⟨P,e,hinj,hcol,hconc,he⟩
  obtain ⟨f,hf,ha⟩ := d.align
  have h := f.lower_bound ha
  have hp : f.P = P := hf
  rw [hp] at h
  have hv : V = Decagon.allValid P := by
    ext F
    unfold V Decagon.allValid
    simp only [Finset.mem_filter, valid, Decagon.valid]
  have heq : anchor = Decagon.anchor := rfl
  have hw (A) : w A = Decagon.weight P A := by
    unfold w Decagon.weight
    apply congrArg Finset.card
    ext F
    simp only [Finset.mem_filter,hv,heq]
  have hd (k) : D k = Decagon.numWeight P k := by
    unfold D Decagon.numWeight
    apply congrArg Finset.card
    ext A
    simp only [Finset.mem_filter,hv,heq,hw]
  rw [hd,hd]
  exact h
