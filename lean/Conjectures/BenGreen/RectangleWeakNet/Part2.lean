import Mathlib
import Conjectures.BenGreen.RectangleWeakNet.Part1

/- ## 6. Dyadic labels, witnessed crossings and geometric transfer -/

/- Vertical predecessors at a fixed abscissa, including noncrossings. -/
namespace G76
def XIn (R : Rect) (x : ℝ) : Prop := R.1.1 ≤ x ∧ x ≤ R.2.1
def Taller (H T : Rect) : Prop := H.1.2 < T.1.2 ∧ T.2.2 < H.2.2
def VCross (H T : Rect) : Prop := Taller H T ∧ T.1.1 < H.1.1 ∧ H.2.1 < T.2.1

open scoped Classical in
noncomputable def col (F : Finset Rect) (l : Rect → ℕ) (T : Rect) (x : ℝ) (m : ℕ) : ℕ :=
  (F.filter (fun H => Taller H T ∧ XIn H x ∧ l H < m)).card

def GoodLabels (search : ℕ → (ℕ → ℕ) → ℕ) (F : Finset Rect) (d D : ℕ)
    (l : Rect → ℕ) (z : Rect → ℝ) : Prop :=
  ∀ T ∈ F, l T < D ∧ XIn T (z T) ∧ search d (col F l T (z T)) = l T ∧
    ∀ x : ℝ, XIn T x → col F l T x (2^d) < 2^d ∧ search d (col F l T x) ≤ l T
end G76

namespace G76

namespace Dyadic

/-- Search inside the block [b * 2^d, (b+1) * 2^d). -/
def search : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, b, _ => b
  | d+1, b, f =>
    if (2*b+1)*2^d ≤ f ((2*b+1)*2^d) then search d (2*b+1) f
    else search d (2*b) f

lemma left (d b : ℕ) : 2*b * 2^d = b * 2^(d+1) := by
  rw [pow_succ]
  ring

lemma right (d b : ℕ) : (2*b+1+1) * 2^d = (b+1) * 2^(d+1) := by
  rw [pow_succ]
  ring

lemma location (d b : ℕ) (f : ℕ → ℕ) :
    b * 2^d ≤ search d b f ∧ search d b f < (b+1)*2^d := by
  induction d generalizing b with
  | zero => simp [search]
  | succ d ih =>
    rw [search, ← left d b, ← right d b]
    split
    · exact ⟨(Nat.mul_le_mul_right _ (Nat.le_succ (2*b))).trans (ih (2*b+1)).1,
        (ih (2*b+1)).2⟩
    · exact ⟨(ih (2*b)).1, (ih (2*b)).2.trans_le
        (Nat.mul_le_mul_right _ (Nat.le_succ (2*b+1)))⟩

lemma same {x d a b : ℕ} (h₁ : a * 2^d ≤ x) (h₂ : x < (a+1) * 2^d)
    (h₃ : b * 2^d ≤ x) (h₄ : x < (b+1) * 2^d) : a = b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact (Nat.not_le_of_lt h₂) ((Nat.mul_le_mul_right (2^d) h).trans h₃)
  · exact (Nat.not_le_of_lt h₄) ((Nat.mul_le_mul_right (2^d) h).trans h₁)

lemma bounds (d b : ℕ) (f : ℕ → ℕ)
    (hl : b*2^d ≤ f (b*2^d)) (hu : f ((b+1)*2^d) < (b+1)*2^d)
    (k a : ℕ) (hk : k ≤ d) (ha : a*2^k ≤ search d b f)
    (hb : search d b f < (a+1)*2^k) :
    a*2^k ≤ f (a*2^k) ∧ f ((a+1)*2^k) < (a+1)*2^k := by
  induction d generalizing b with
  | zero =>
    have : k = 0 := by omega
    subst k
    have := same ha hb (location 0 b f).1 (location 0 b f).2
    subst a
    exact ⟨hl, hu⟩
  | succ d ih =>
    rcases hk.eq_or_lt with h|h
    · subst k
      have := same ha hb (location (d+1) b f).1 (location (d+1) b f).2
      subst a
      exact ⟨hl, hu⟩
    · rw [search] at ha hb
      rw [← left d b] at hl
      rw [← right d b] at hu
      split at ha
      · next hm =>
          rw [if_pos hm] at hb
          exact ih (2*b+1) hm hu (by omega) ha hb
      · next hm =>
          rw [if_neg hm] at hb
          exact ih (2*b) hl (lt_of_not_ge hm) (by omega) ha hb

lemma mono (d b : ℕ) (f g : ℕ → ℕ) (h : ∀ m, f m ≤ g m) :
    search d b f ≤ search d b g := by
  induction d generalizing b with
  | zero => simp [search]
  | succ d ih =>
    rw [search, search]
    by_cases hf : (2*b+1)*2^d ≤ f ((2*b+1)*2^d)
    · rw [if_pos hf, if_pos (hf.trans (h _))]
      exact ih _
    · rw [if_neg hf]
      split
      · exact ((location d (2*b) f).2.trans_le (location d (2*b+1) g).1).le
      · exact ih _

end Dyadic

def binLabel (d : ℕ) (f : ℕ → ℕ) : ℕ := Dyadic.search d 0 f

theorem binLabel_bounds (d : ℕ) (f : ℕ → ℕ) (hb : f (2^d) < 2^d) :
    binLabel d f < 2^d ∧ ∀ (k a : ℕ), k ≤ d → a*2^k ≤ binLabel d f →
      binLabel d f < (a+1)*2^k → a*2^k ≤ f (a*2^k) ∧ f ((a+1)*2^k) < (a+1)*2^k := by
  constructor
  · simpa [binLabel] using (Dyadic.location d 0 f).2
  · exact Dyadic.bounds d 0 f (by simp) (by simpa using hb)

theorem binLabel_mono (d : ℕ) (f g : ℕ → ℕ) (h : ∀ m, f m ≤ g m) :
    binLabel d f ≤ binLabel d g := Dyadic.mono d 0 f g h

theorem binLabel_unit (d : ℕ) (f : ℕ → ℕ) (hb : f (2^d) < 2^d) :
    binLabel d f ≤ f (binLabel d f) ∧ f (binLabel d f + 1) < binLabel d f + 1 := by
  simpa using (binLabel_bounds d f hb).2 0 (binLabel d f) (Nat.zero_le _) (by simp) (by simp)

end G76

namespace G76

/-- The rectangle itself contributes to the depth but never to its column. -/
theorem col_lt_depth {F : Finset Rect} {D : ℕ} {R : Rect} {x : ℝ}
    (hD : ∀ p : Pt, (F.filter (fun T => p ∈ Set.Icc T.1 T.2)).card ≤ D)
    (hR : R ∈ F) (hy : R.1.2 ≤ R.2.2) (hx : XIn R x)
    (l : Rect → ℕ) (m : ℕ) : col F l R x m < D := by
  classical
  unfold col
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hD (x,R.1.2))
  constructor
  · intro T hT
    obtain ⟨ht,⟨hb,ha⟩,⟨hl,hr⟩,_⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨ht,⟨hl,hb.le⟩,⟨hr,hy.trans ha.le⟩⟩
  · intro hs
    have hh := hs (Finset.mem_filter.mpr ⟨hR,⟨hx.1,le_rfl⟩,⟨hx.2,hy⟩⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp hh).2.1.1

/-- Updating the label of R cannot affect a column whose rectangle has a
bottom ordinate at most that of R. -/
private theorem col_update (F : Finset Rect) (l : Rect → ℕ) (u : ℕ)
    {R T : Rect} (h : T.1.2 ≤ R.1.2) :
    col F (Function.update l R u) T = col F l T := by
  classical
  funext x m
  unfold col
  congr 1
  ext S
  by_cases hs : S = R
  · subst S
    have hn : ¬ Taller R T := fun hh => h.not_gt hh.1
    simp [hn]
  · simp [Function.update_of_ne hs]

/-- Solve columns in increasing order of the bottom ordinate. Restricting
which labels have to be valid keeps the ambient family F fixed throughout. -/
theorem labels_search (search : ℕ → (ℕ → ℕ) → ℕ)
    (F : Finset Rect) (d D : ℕ) (hd : D ≤ 2^d)
    (hs : ∀ f : ℕ → ℕ, f (2^d) < 2^d → search d f ≤ f (search d f))
    (hx : AxisRegular F Prod.fst) (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ (l : Rect → ℕ) (z : Rect → ℝ), GoodLabels search F d D l z := by
  classical
  suffices h : ∀ K ⊆ F, ∃ (l : Rect → ℕ) (z : Rect → ℝ), ∀ T ∈ K,
      l T < D ∧ XIn T (z T) ∧ search d (col F l T (z T)) = l T ∧
      ∀ x : ℝ, XIn T x → col F l T x (2^d) < 2^d ∧ search d (col F l T x) ≤ l T from
    h F (Finset.Subset.refl _)
  intro K
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    intro hK
    by_cases hne : K.Nonempty
    case neg =>
      exact ⟨fun _ => 0,fun _ => 0,fun T ht => (hne ⟨T,ht⟩).elim⟩
    obtain ⟨R,hr,hmax⟩ := K.exists_max_image (fun R => R.1.2) hne
    obtain ⟨l,z,ih'⟩ := ih (K.erase R) (Finset.erase_ssubset hr)
      ((Finset.erase_subset R K).trans hK)
    have hR := hK hr
    have hb (x : ℝ) (h : XIn R x) (m : ℕ) : col F l R x m < D :=
      col_lt_depth hD hR (hy.1 R hR).le h l m
    let A := (Finset.range D).filter fun u => ∃ x, XIn R x ∧ search d (col F l R x) = u
    have mem (x : ℝ) (h : XIn R x) : search d (col F l R x) ∈ A := by
      have hd' := lt_of_lt_of_le (hb x h (2^d)) hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (hs _ hd') (hb x h _)),x,h,rfl⟩
    have hA : A.Nonempty := ⟨_,mem R.1.1 ⟨le_rfl,(hx.1 R hR).le⟩⟩
    obtain ⟨u,hu,hm⟩ := A.exists_max_image id hA
    obtain ⟨hud,x,hxR,he⟩ := Finset.mem_filter.mp hu
    refine ⟨Function.update l R u, Function.update z R x, ?_⟩
    intro T ht
    rw [col_update F l u (R := R) (T := T) (hmax T ht)]
    by_cases heq : T = R
    · subst T
      simp only [Function.update_self]
      exact ⟨Finset.mem_range.mp hud,hxR,he,
        fun y h => ⟨lt_of_lt_of_le (hb y h _) hd,hm _ (mem y h)⟩⟩
    · simp only [Function.update_of_ne heq]
      exact ih' T (Finset.mem_erase.mpr ⟨heq,ht⟩)

theorem labels_exist (F : Finset Rect) (d D : ℕ) (hd : D ≤ 2^d)
    (hx : AxisRegular F Prod.fst) (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ (l : Rect → ℕ) (z : Rect → ℝ), GoodLabels binLabel F d D l z :=
  labels_search binLabel F d D hd (fun f h => (binLabel_unit d f h).1) hx hy hD

end G76

/- Strict growth along vertical crossings and the column estimate (4). -/
namespace G76
open scoped Classical

variable {F : Finset Rect} {d D : ℕ} {l : Rect → ℕ} {z : Rect → ℝ}
  {H T : Rect} {x : ℝ}

lemma VCross.xin (hv : VCross H T) (hx : XIn H x) : XIn T x :=
  ⟨hv.2.1.le.trans hx.1,hx.2.trans hv.2.2.le⟩

namespace Column

lemma mono (h : Taller H T) (m : ℕ) : col F l H x m ≤ col F l T x m := by
  apply Finset.card_le_card
  intro U hu
  obtain ⟨hf,ht,hx,hm⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hf,⟨ht.1.trans h.1,h.2.trans ht.2⟩,hx,hm⟩

/-- The column of T counts the entire lower part of the column of H
and every rectangle in the new label interval. -/
lemma gap {a b c : ℕ} (h : Taller H T) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ≤ col F l H x a) (hc : col F l T x c < c) :
    (F.filter (fun U => Taller U T ∧ XIn U x ∧ a ≤ l U ∧ l U < b)).card + a < c := by
  let B := F.filter (fun U => Taller U T ∧ XIn U x ∧ a ≤ l U ∧ l U < b)
  let A := F.filter (fun U => Taller U H ∧ XIn U x ∧ l U < a)
  let C := F.filter (fun U => Taller U T ∧ XIn U x ∧ l U < c)
  have hd : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro U hb hu
    exact (not_lt_of_ge (Finset.mem_filter.mp hb).2.2.2.1) (Finset.mem_filter.mp hu).2.2.2
  have sub : B ∪ A ⊆ C := by
    intro U hu
    rcases Finset.mem_union.mp hu with hb|ha'
    · obtain ⟨hf,ht,hx,_,hm⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hf,ht,hx,hm.trans_le hbc⟩
    · obtain ⟨hf,ht,hx,hm⟩ := Finset.mem_filter.mp ha'
      exact Finset.mem_filter.mpr
        ⟨hf,⟨ht.1.trans h.1,h.2.trans ht.2⟩,hx,hm.trans_le (hab.trans hbc)⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd] at bound
  exact lt_of_le_of_lt ((Nat.add_le_add_left ha B.card).trans bound) hc

end Column

namespace GoodLabels

/-- Counting H itself prevents equality in monotonicity at its witness. -/
theorem witness_lt (h : GoodLabels binLabel F d D l z)
    (hH : H ∈ F) (hT : T ∈ F) (hv : VCross H T) :
    l H < binLabel d (col F l T (z H)) := by
  obtain ⟨_,hx,he,hh⟩ := h H hH
  have ht := (h T hT).2.2.2 (z H) (hv.xin hx)
  have hle : l H ≤ binLabel d (col F l T (z H)) := by
    rw [← he]
    exact binLabel_mono d _ _ (Column.mono hv.1)
  refine lt_of_le_of_ne hle ?_
  intro eq
  have ha := (binLabel_unit d _ (hh (z H) hx).1).1
  have hc := (binLabel_unit d _ ht.1).2
  rw [he] at ha
  rw [← eq] at hc
  have hgap := Column.gap hv.1 (Nat.le_succ _) le_rfl ha hc
  have hmem : H ∈ F.filter
      (fun U => Taller U T ∧ XIn U (z H) ∧ l H ≤ l U ∧ l U < l H + 1) :=
    Finset.mem_filter.mpr ⟨hH,hv.1,hx,le_rfl,Nat.lt_succ_self _⟩
  have hp := Finset.card_pos.mpr ⟨H,hmem⟩
  exact (Nat.not_le_of_lt hgap) ((Nat.add_comm (l H) 1).le.trans (Nat.add_le_add_right hp _))

theorem cross_lt (h : GoodLabels binLabel F d D l z)
    (hH : H ∈ F) (hT : T ∈ F) (hv : VCross H T) : l H < l T :=
  (h.witness_lt hH hT hv).trans_le
    ((h T hT).2.2.2 (z H) (hv.xin (h H hH).2.1)).2

/-- At the witness of H, the cell of the local label of T is either
the cell of H or its successor. Both upper endpoints give (4). -/
theorem column (h : GoodLabels binLabel F d D l z)
    (hH : H ∈ F) (hT : T ∈ F) (hv : VCross H T)
    (k a : ℕ) (hk : k ≤ d) (ha : a*2^k ≤ l H) (hb : l H < (a+1)*2^k)
    (ht : l T < (a+2)*2^k) :
    (F.filter (fun U => Taller U T ∧ XIn U (z H) ∧
      a*2^k ≤ l U ∧ l U < (a+1)*2^k)).card < 2*2^k := by
  obtain ⟨_,hx,he,hh⟩ := h H hH
  obtain ⟨hdepth,hmax⟩ := (h T hT).2.2.2 (z H) (hv.xin hx)
  have lo := (binLabel_bounds d _ (hh (z H) hx).1).2 k a hk
  rw [he] at lo
  have hlo := (lo ha hb).1
  have hloc := ha.trans (h.witness_lt hH hT hv).le
  have bd := (binLabel_bounds d _ hdepth).2 k
  have next : (a+1)*2^k ≤ (a+2)*2^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hu : ∃ c, (a+1)*2^k ≤ c ∧ c ≤ (a+2)*2^k ∧ col F l T (z H) c < c := by
    rcases lt_or_ge (binLabel d (col F l T (z H))) ((a+1)*2^k) with he'|he'
    · exact ⟨_,le_rfl,next,(bd a hk hloc he').2⟩
    · exact ⟨_,next,le_rfl,(bd (a+1) hk he' (hmax.trans_lt ht)).2⟩
  obtain ⟨c,hc1,hc2,hc3⟩ := hu
  have gap := Column.gap hv.1 (ha.trans hb.le) hc1 hlo hc3
  have hsum := gap.trans_le hc2
  rw [Nat.add_mul a 2] at hsum
  exact Nat.lt_of_add_lt_add_right (hsum.trans_eq (Nat.add_comm _ _))

end GoodLabels

end G76

namespace G76

/-- All elements with fewer than t weakly higher scores belong to a single
upper set of size at most t. Equal scores are allowed. -/
private theorem few_above (B : Finset Rect) (s : Rect → ℝ) (t : ℕ) :
    (B.filter (fun R => (B.filter (fun U => s R ≤ s U)).card < t)).card ≤ t := by
  let A := B.filter (fun R => (B.filter (fun U => s R ≤ s U)).card < t)
  change A.card ≤ t
  by_cases hn : A.Nonempty
  · obtain ⟨R,hr,hmin⟩ := A.exists_min_image s hn
    have hs : A ⊆ B.filter (fun U => s R ≤ s U) := by
      intro U hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hmin U hu⟩
    exact (Finset.card_le_card hs).trans (Finset.mem_filter.mp hr).2.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

/-- A rectangle outside both exceptional sets of extreme ordinates. -/
theorem survivor_rank (B : Finset Rect) (W : ℕ) (h : 16*W < B.card) :
    ∃ R ∈ B, 8*W ≤ (B.filter (fun U => R.2.2 ≤ U.2.2)).card ∧
             8*W ≤ (B.filter (fun U => U.1.2 ≤ R.1.2)).card := by
  let T := B.filter (fun R => (B.filter (fun U => R.2.2 ≤ U.2.2)).card < 8*W)
  let L := B.filter (fun R => (B.filter (fun U => U.1.2 ≤ R.1.2)).card < 8*W)
  have ht : T.card ≤ 8*W := few_above B (fun R => R.2.2) (8*W)
  have hl : L.card ≤ 8*W := by
    simpa only [L, neg_le_neg_iff] using few_above B (fun R => -R.1.2) (8*W)
  by_contra hn
  have hs : B ⊆ T ∪ L := by
    intro R hr
    apply Finset.mem_union.mpr
    by_cases hu : 8*W ≤ (B.filter (fun U => R.2.2 ≤ U.2.2)).card
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨hr, lt_of_not_ge (fun hd => hn ⟨R,hr,hu,hd⟩)⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hu⟩)
  have := (Finset.card_le_card hs).trans (Finset.card_union_le T L)
  omega

/-- For a family through p, extreme tops and bottoms supply the two groups
through the corresponding side points, on the vertical line through p. -/
theorem survivor_exists (B : Finset Rect) (p : Pt) (W : ℕ)
    (hp : ∀ R ∈ B, p ∈ Set.Icc R.1 R.2) (h : 16*W < B.card) :
    ∃ R ∈ B, 8*W ≤ (B.filter (fun U => (p.1,R.2.2) ∈ Set.Icc U.1 U.2)).card ∧
             8*W ≤ (B.filter (fun U => (p.1,R.1.2) ∈ Set.Icc U.1 U.2)).card := by
  obtain ⟨R,hr,ht,hl⟩ := survivor_rank B W h
  obtain ⟨⟨_,hb⟩,⟨_,ha⟩⟩ := hp R hr
  refine ⟨R,hr,ht.trans (Finset.card_le_card ?_),hl.trans (Finset.card_le_card ?_)⟩
  · intro U hu
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨⟨hx,hy⟩,⟨hz,_⟩⟩ := hp U hm
    exact Finset.mem_filter.mpr ⟨hm,⟨hx,hy.trans ha⟩,⟨hz,he⟩⟩
  · intro U hu
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨⟨hx,_⟩,⟨hz,hy⟩⟩ := hp U hm
    exact Finset.mem_filter.mpr ⟨hm,⟨hx,he⟩,⟨hz,hb.trans hy⟩⟩

/-- Local survivor bound in one cell of width 2W. -/
theorem survivor_bound (B : Finset Rect) (p : Pt) (W : ℕ)
    (hp : ∀ R ∈ B, p ∈ Set.Icc R.1 R.2)
    (hn : ∀ R ∈ B, ¬ (8*W ≤ (B.filter (fun U => (p.1,R.2.2) ∈ Set.Icc U.1 U.2)).card ∧
                     8*W ≤ (B.filter (fun U => (p.1,R.1.2) ∈ Set.Icc U.1 U.2)).card)) :
    B.card ≤ 16*W := by
  by_contra! h
  obtain ⟨R,hr,hs⟩ := survivor_exists B p W hp h
  exact hn R hr hs

end G76

namespace G76
open scoped Classical

/-- At a point between two witnesses, every interval through the point
contains the nearest witness on the left or the nearest one on the right. -/
theorem edge_witness_inside {B : Finset Rect} {E : Finset ℝ} {b : ℕ}
    (hE : ∀ U ∈ B, ∃ x ∈ E, XIn U x)
    (hsmall : ∀ x ∈ E, (B.filter (fun U => XIn U x)).card < b)
    {z : ℝ} (hl : ∃ x ∈ E, x ≤ z) (hr : ∃ x ∈ E, z ≤ x) :
    (B.filter (fun U => XIn U z)).card < 2*b := by
  let L := E.filter fun x => x ≤ z
  let R := E.filter fun x => z ≤ x
  have hl' : L.Nonempty := by
    obtain ⟨x,hx,h⟩ := hl
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
  have hr' : R.Nonempty := by
    obtain ⟨x,hx,h⟩ := hr
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨u,hu,hum⟩ := L.exists_max_image id hl'
  obtain ⟨v,hv,hvm⟩ := R.exists_min_image id hr'
  obtain ⟨hue,huz⟩ := Finset.mem_filter.mp hu
  obtain ⟨hve,hzv⟩ := Finset.mem_filter.mp hv
  have sub : B.filter (fun U => XIn U z) ⊆
      B.filter (fun U => XIn U u) ∪ B.filter (fun U => XIn U v) := by
    intro U hU
    obtain ⟨ht,h1,h2⟩ := Finset.mem_filter.mp hU
    obtain ⟨x,hx,hx1,hx2⟩ := hE U ht
    rcases le_total x z with hxz|hzx
    · have hxu : x ≤ u := hum x (Finset.mem_filter.mpr ⟨hx,hxz⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,hx1.trans hxu,huz.trans h2⟩)
    · have hvx : v ≤ x := hvm x (Finset.mem_filter.mpr ⟨hx,hzx⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,h1.trans hzv,hvx.trans hx2⟩)
  rw [two_mul]
  exact lt_of_le_of_lt ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
    (Nat.add_lt_add (hsmall u hue) (hsmall v hve))

/-- Every candidate must cover at least one of the two extreme witnesses.
The two extreme columns together account for all candidates. -/
theorem edge_witness_between (B C : Finset Rect) (E : Finset ℝ) (b : ℕ)
    (hE : ∀ U ∈ B, ∃ x ∈ E, XIn U x)
    (hsmall : ∀ x ∈ E, (B.filter (fun U => XIn U x)).card < b)
    (hC : C ⊆ B)
    (hbig : ∀ H ∈ C, ∃ z : ℝ, XIn H z ∧
      ∀ u ∈ E, ∀ v ∈ E, u ≤ z → z ≤ v → 2*b ≤ (B.filter (fun U => XIn U z)).card) :
    C.card ≤ 2*b := by
  by_cases hc : C.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hc,Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨T,hT⟩ := hc
  obtain ⟨x,hx,_⟩ := hE T (hC hT)
  have he : E.Nonempty := ⟨x,hx⟩
  obtain ⟨u,hu,hum⟩ := E.exists_min_image id he
  obtain ⟨v,hv,hvm⟩ := E.exists_max_image id he
  have sub : C ⊆ B.filter (fun U => XIn U u) ∪ B.filter (fun U => XIn U v) := by
    intro H hH
    have hm := hC hH
    obtain ⟨y,hy,hy1,hy2⟩ := hE H hm
    obtain ⟨z,⟨hz1,hz2⟩,hz⟩ := hbig H hH
    by_cases hl : u ≤ z
    · have hr : v ≤ z := le_of_not_ge (fun h =>
        (hz u hu v hv hl h).not_gt (edge_witness_inside hE hsmall ⟨u,hu,hl⟩ ⟨v,hv,h⟩))
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hm,hy1.trans (hvm y hy),hr.trans hz2⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hm,hz1.trans (le_of_not_ge hl),(hum y hy).trans hy2⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hsmall u hu).le (hsmall v hv).le))

theorem edge_witness (B C : Finset Rect) (E : Finset ℝ) (b : ℕ)
    (hE : ∀ U ∈ B, ∃ x ∈ E, XIn U x)
    (hsmall : ∀ x ∈ E, (B.filter (fun U => XIn U x)).card < b)
    (hC : C ⊆ B)
    (hbig : ∀ H ∈ C, ∃ z : ℝ, XIn H z ∧
      2*b ≤ (B.filter (fun U => XIn U z)).card) :
    C.card ≤ 2*b := by
  apply edge_witness_between B C E b hE hsmall hC
  intro H hm
  obtain ⟨z,hz,hd⟩ := hbig H hm
  exact ⟨z,hz,fun _ _ _ _ _ _ => hd⟩

/-- Use the witnesses of vertical crossings in B. A noncrossing U through
an interior point must reach one of the two bracketing witnesses. -/
theorem edge_cross (B C : Finset Rect) (T : Rect) (z : Rect → ℝ) (b : ℕ)
    (hB : ∀ U ∈ B, Taller U T)
    (hZ : ∀ H ∈ B, VCross H T → XIn H (z H))
    (hsmall : ∀ H ∈ B, VCross H T → (B.filter (fun U => XIn U (z H))).card < b)
    (hC : C ⊆ B) (hcross : ∀ H ∈ C, VCross H T)
    (hbig : ∀ H ∈ C, ∃ w : ℝ, XIn H w ∧
      2*b ≤ (B.filter (fun U => XIn U w)).card) :
    C.card ≤ 2*b := by
  let E := (B.filter (fun H => VCross H T)).image z
  let A := B.filter (fun U => ∃ x ∈ E, XIn U x)
  have mem (H : Rect) (hH : H ∈ B) (hv : VCross H T) : z H ∈ E :=
    Finset.mem_image_of_mem z (Finset.mem_filter.mpr ⟨hH,hv⟩)
  have inside (x : ℝ) (hx : x ∈ E) : XIn T x := by
    obtain ⟨H,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hb,hv⟩ := Finset.mem_filter.mp hm
    have hw := hZ H hb hv
    exact ⟨hv.2.1.le.trans hw.1,hw.2.trans hv.2.2.le⟩
  apply edge_witness_between A C E b (fun _ h => (Finset.mem_filter.mp h).2)
  · intro x hx
    obtain ⟨H,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hb,hv⟩ := Finset.mem_filter.mp hm
    exact lt_of_le_of_lt
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      (hsmall H hb hv)
  · intro H hm
    exact Finset.mem_filter.mpr ⟨hC hm,z H,mem H (hC hm) (hcross H hm),
      hZ H (hC hm) (hcross H hm)⟩
  · intro H hm
    obtain ⟨w,hw,hc⟩ := hbig H hm
    refine ⟨w,hw,?_⟩
    intro u hu v hv huw hwv
    refine hc.trans (Finset.card_le_card ?_)
    intro U hU
    obtain ⟨hUb,hx⟩ := Finset.mem_filter.mp hU
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hUb,?_⟩,hx⟩
    rcases le_or_gt U.1.1 T.1.1 with hl|hl
    · exact ⟨u,hu,hl.trans (inside u hu).1,huw.trans hx.2⟩
    rcases le_or_gt T.2.1 U.2.1 with hr|hr
    · exact ⟨v,hv,hx.1.trans hwv,(inside v hv).2.trans hr⟩
    have hv' : VCross U T := ⟨hB U hUb,hl,hr⟩
    exact ⟨z U,mem U hUb hv',hZ U hUb hv'⟩

end G76

namespace G76
open scoped Classical

/-- The point p witnessing removal from the label cell [aW,(a+1)W)
has its ordinate outside T. Every member of either group contains p.
This makes reaching the corresponding side equivalent to the endpoint
comparison appearing in the filter. -/
def MissMark (F : Finset Rect) (l : Rect → ℕ) (H T : Rect) (a W : ℕ) : Prop :=
  ∃ p ∈ Set.Icc H.1 H.2, p.2 ∉ Set.Icc T.1.2 T.2.2 ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ H.2.2 ≤ U.2.2)).card ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ U.1.2 ≤ H.1.2)).card

variable {F : Finset Rect} {d D : ℕ} {l : Rect → ℕ} {z : Rect → ℝ}
  {H T : Rect}

/-- If p is below T, the rectangles reaching the top of H strictly span T.
For p above T the group reaching the bottom has the same property. -/
theorem MissMark.tall_column {a W : ℕ} (hm : MissMark F l H T a W)
    (hv : VCross H T) :
    ∃ w : ℝ, XIn H w ∧ 4*W ≤
      ((F.filter (fun U => Taller U T ∧ a*W ≤ l U ∧ l U < (a+1)*W)).filter
        (fun U => XIn U w)).card := by
  obtain ⟨p,hp,hout,htop,hbot⟩ := hm
  refine ⟨p.1,⟨hp.1.1,hp.2.1⟩,?_⟩
  rcases lt_or_ge p.2 T.1.2 with hb|hb
  · refine htop.trans (Finset.card_le_card ?_)
    intro U hu
    obtain ⟨hf,ha,hc,hp',ht⟩ := Finset.mem_filter.mp hu
    have tall : Taller U T := ⟨hp'.1.2.trans_lt hb,hv.1.2.trans_le ht⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hf,tall,ha,hc⟩,hp'.1.1,hp'.2.1⟩
  · have hupp : T.2.2 < p.2 := lt_of_not_ge (fun h => hout ⟨hb,h⟩)
    refine hbot.trans (Finset.card_le_card ?_)
    intro U hu
    obtain ⟨hf,ha,hc,hp',ht⟩ := Finset.mem_filter.mp hu
    have tall : Taller U T := ⟨ht.trans_lt hv.1.1,hupp.trans_le hp'.2.2⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hf,tall,ha,hc⟩,hp'.1.1,hp'.2.1⟩

/-- The single-cell estimate in (6). -/
theorem GoodLabels.mark_cell (h : GoodLabels binLabel F d D l z)
    (hT : T ∈ F) (k a : ℕ) (hk : k ≤ d) (ht : l T < (a+2)*2^k)
    (C : Finset Rect) (hC : C ⊆ F) (hv : ∀ H ∈ C, VCross H T)
    (hl : ∀ H ∈ C, a*2^k ≤ l H ∧ l H < (a+1)*2^k)
    (hm : ∀ H ∈ C, MissMark F l H T a (2^k)) :
    C.card ≤ 4*2^k := by
  let B := F.filter (fun U => Taller U T ∧ a*2^k ≤ l U ∧ l U < (a+1)*2^k)
  have small (H : Rect) (hH : H ∈ B) (hc : VCross H T) :
      (B.filter (fun U => XIn U (z H))).card < 2*2^k := by
    obtain ⟨hf,_,ha,hb⟩ := Finset.mem_filter.mp hH
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (h.column hf hT hc k a hk ha hb ht)
    intro U hu
    obtain ⟨hm',hx⟩ := Finset.mem_filter.mp hu
    obtain ⟨hfu,htall,hcell⟩ := Finset.mem_filter.mp hm'
    exact Finset.mem_filter.mpr ⟨hfu,htall,hx,hcell⟩
  have he : 4*2^k = 2*(2*2^k) := by rw [← Nat.mul_assoc]
  rw [he]
  refine edge_cross B C T z (2*2^k) (fun _ hu => (Finset.mem_filter.mp hu).2.1)
    (fun H hH _ => (h H (Finset.mem_filter.mp hH).1).2.1) small ?_ hv ?_
  · exact fun H hH => Finset.mem_filter.mpr ⟨hC hH,(hv H hH).1,hl H hH⟩
  · intro H hH
    rw [← he]
    exact (hm H hH).tall_column (hv H hH)

/-- Estimate (6). All possible labels lie in two consecutive cells, the
first starting at the cell containing the truncated difference l T - W. -/
theorem GoodLabels.missed_crossings (h : GoodLabels binLabel F d D l z)
    (hT : T ∈ F) (k : ℕ) (hk : k ≤ d)
    (C : Finset Rect) (hC : C ⊆ F) (hv : ∀ H ∈ C, VCross H T)
    (hl : ∀ H ∈ C, l T < l H + 2^k)
    (hm : ∀ H ∈ C, MissMark F l H T (l H / 2^k) (2^k)) :
    C.card ≤ 8*2^k := by
  let W : ℕ := 2^k
  have hw : 0 < W := Nat.two_pow_pos _
  let a := (l T - W) / W
  let cell := fun j => C.filter (fun H => l H / W = j)
  have upper (x : ℕ) : x < (x / W + 1)*W :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have ht : l T < (a+2)*W := by
    have hu : l T - W < (a+1)*W := upper _
    rw [Nat.succ_mul (a+1) W]
    omega
  have bound (j : ℕ) (hj : a ≤ j) : (cell j).card ≤ 4*W := by
    have ht' : l T < (j+2)*W :=
      ht.trans_le (Nat.mul_le_mul_right W (Nat.add_le_add_right hj _))
    refine h.mark_cell hT k j hk ht' (cell j) ((Finset.filter_subset _ _).trans hC)
      (fun H hh => hv H (Finset.mem_filter.mp hh).1) ?_ ?_
    · intro H hh
      obtain ⟨_,he⟩ := Finset.mem_filter.mp hh
      rw [← he]
      exact ⟨Nat.div_mul_le_self _ _,upper _⟩
    · intro H hh
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp hh
      rw [← he]
      exact hm H hc
  have sub : C ⊆ cell a ∪ cell (a+1) := by
    intro H hh
    have lo : a ≤ l H / W := Nat.div_le_div_right
      (Nat.sub_le_iff_le_add.mpr (hl H hh).le)
    have hi : l H / W < a+2 := (Nat.div_lt_iff_lt_mul hw).mpr
      ((h.cross_lt (hC hh) hT (hv H hh)).trans ht)
    by_cases he : l H / W = a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh,by omega⟩)
  have total := ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (bound a le_rfl) (bound (a+1) (Nat.le_succ _)))
  rwa [← Nat.add_mul] at total

end G76

/- Passing a contribution through a vertical crossing, as in (9). -/
namespace G76
open scoped Classical

/-- A vertical predecessor of R is still a predecessor of T. -/
theorem transfer_arrow {S R T : Rect} (hv : VCross R T)
    (hs : Taller S R ∧ S.1.1 ≤ R.2.1 ∧ R.1.1 ≤ S.2.1) :
    Taller S T ∧ S.1.1 ≤ T.2.1 ∧ T.1.1 ≤ S.2.1 :=
  ⟨⟨hs.1.1.trans hv.1.1,hv.1.2.trans hs.1.2⟩,
    hs.2.1.trans hv.2.2.le,hv.2.1.le.trans hs.2.2⟩

theorem transfer_mark {R T : Rect} (hv : VCross R T) {y : ℝ}
    (hy : y ∉ Set.Icc R.1.2 R.2.2) : y ∉ Set.Icc T.1.2 T.2.2 :=
  fun h => hy ⟨hv.1.1.le.trans h.1,h.2.trans hv.1.2.le⟩

/-- The two signs in (8) remain in the open window (7) when the target
label changes by strictly less than one eighth of the larger width. -/
theorem transfer_band {s r t w W : ℕ} (e : Bool) (hW : W = 8*w)
    (hr : r < t+w) (ht : t < r+w)
    (hb : if e then 64*s+9*W ≤ 64*r ∧ 8*r < 8*s+7*W
          else 64*r+9*W ≤ 64*s ∧ 8*s < 8*r+7*W) :
    if e then s < t ∧ t < s+W else t < s ∧ s < t+W := by
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;> omega

/-- If R is an intermediate rectangle, it contains one of the same two
points determined by S and T, independently of the choice of R. -/
theorem transfer_point {S R T : Rect} (hv : VCross R T) (ht : T.1 ≤ T.2)
    (ha : Taller S R ∧ S.1.1 ≤ R.2.1 ∧ R.1.1 ≤ S.2.1 ∧ ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2)) :
    (S.1.1,T.1.2) ∈ Set.Icc R.1 R.2 ∨ (S.2.1,T.1.2) ∈ Set.Icc R.1 R.2 := by
  obtain ⟨hs,hl,hr,hn⟩ := ha
  have hy := ht.2.trans hv.1.2.le
  rcases le_total R.1.1 S.1.1 with h|h
  · exact .inl ⟨⟨h,hv.1.1.le⟩,⟨hl,hy⟩⟩
  · have hi : S.2.1 ≤ R.2.1 :=
      le_of_not_gt fun he => hn ⟨⟨h,hs.1.le⟩,⟨he.le,hs.2.le⟩⟩
    exact .inr ⟨⟨hr,hv.1.1.le⟩,⟨hi,hy⟩⟩

theorem transfer_multiplicity (C : Finset Rect) (T S : Rect) {b : ℕ}
    (hv : ∀ R ∈ C, VCross R T) (ht : T.1 ≤ T.2) (_hs : S.1 ≤ S.2)
    (ha : ∀ R ∈ C, Taller S R ∧ S.1.1 ≤ R.2.1 ∧ R.1.1 ≤ S.2.1 ∧
      ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2))
    (hdepth : ∀ p : Pt, (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ b) :
    C.card ≤ 2*b := by
  let atPt := fun p : Pt => C.filter (fun R => p ∈ Set.Icc R.1 R.2)
  have sub : C ⊆ atPt (S.1.1,T.1.2) ∪ atPt (S.2.1,T.1.2) := by
    intro R hR
    apply Finset.mem_union.mpr
    exact (transfer_point (hv R hR) ht (ha R hR)).imp
      (fun h => Finset.mem_filter.mpr ⟨hR,h⟩) (fun h => Finset.mem_filter.mpr ⟨hR,h⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hdepth _) (hdepth _)))

end G76

/- ## 7. Removal scales, local depth and the multiscale induction -/

/- Discrete scales for the geometric argument. A part at one scale consists of
a rectangle and either a base contribution or a signed transfer. -/
namespace G76.MS
open scoped Classical
noncomputable section

abbrev Kind := Option Bool
abbrev Part := Rect × Kind
abbrev Weight := Part → ℝ

def sign : Kind → Bool
  | none => true
  | some d => d

def scale (k : ℕ) : ℕ := 2^k
def width (k : ℕ) : ℝ := (scale k : ℝ)
theorem width_pos (k : ℕ) : 0 < width k := by unfold width scale; positivity
theorem scale_step (k : ℕ) : scale (k+3) = 8*scale k := by
  unfold scale
  rw [pow_add,Nat.mul_comm]; rfl
theorem width_step (k : ℕ) : width (k+3) = 8*width k := by
  unfold width
  rw [scale_step]
  push_cast
  rfl

def near (k x y : ℕ) : Prop := x < y + scale k ∧ y < x + scale k

def towards (e : Bool) (k x y : ℕ) : Prop :=
  if e then x < y ∧ y < x + scale k else y < x ∧ x < y + scale k

def arrow (d : Bool) (S T : Rect) : Prop :=
  if d then Taller S T ∧ S.1.1 ≤ T.2.1 ∧ T.1.1 ≤ S.2.1
  else (S.1.1 < T.1.1 ∧ T.2.1 < S.2.1) ∧ S.1.2 ≤ T.2.2 ∧ T.1.2 ≤ S.2.2

def cross (d : Bool) (S T : Rect) : Prop := if d then VCross S T else VCross T S

structure Scene where
  F : Finset Rect
  D : ℕ
  n : ℕ
  l : Rect → ℕ
  s : Rect → ℕ
  y : Rect → ℝ

namespace Scene
variable (g : Scene)

def pool : Finset Part := g.F ×ˢ (Finset.univ : Finset Kind)
def live (k : ℕ) (R : Rect) : Prop := R ∈ g.F ∧ g.s R ≤ k
def close (k : ℕ) (S T : Rect) : Prop := near k (g.l S) (g.l T)
def six (S : Rect) : Finset Pt :=
  insert (S.1.1,g.y S) (insert (S.2.1,g.y S) (corners S))
def marked (S T : Rect) : Prop := ∃ p ∈ g.six S, p ∈ Set.Icc T.1 T.2
def skipMark (d : Bool) (i : Part) (T : Rect) : Prop :=
  i.2 = none ∧ d = true ∧ g.y i.1 ∈ Set.Icc T.1.2 T.2.2
def rel (d : Bool) (i : Part) (T : Rect) : Prop := arrow d i.1 T ∧ ¬g.skipMark d i T
def wide (k : ℕ) (d : Bool) (i : Part) (T : Rect) : Prop :=
  g.rel d i T ∧ towards (sign i.2) k (g.l i.1) (g.l T)
def band (k : ℕ) (d : Bool) (i : Part) (T : Rect) : Prop :=
  g.rel d i T ∧ inBand (sign i.2) (g.l i.1) (g.l T) (scale k)
def links (k : ℕ) (d : Bool) (T : Rect) : Finset Rect :=
  g.F.filter (fun R => g.s R ≤ k ∧ cross d R T ∧ g.close k R T)
def L (k : ℕ) (a : Weight) (d : Bool) (T : Rect) : ℝ :=
  ∑ i ∈ g.pool, if g.wide k d i T then a i else 0
def B (k : ℕ) (a : Weight) (d : Bool) (T : Rect) : ℝ :=
  ∑ i ∈ g.pool, if g.band k d i T then a i else 0

structure Valid : Prop where
  cap : 4 * scale g.n ≤ g.D
  labels : ∀ R ∈ g.F, g.l R < g.D
  start : ∀ R ∈ g.F, g.s R ≤ g.n
  hx : AxisRegular g.F Prod.fst
  hy : AxisRegular g.F Prod.snd
  anti : AntiBoxes g.F
  order : ∀ H ∈ g.F, ∀ T ∈ g.F, VCross H T → g.l H < g.l T
  depth : ∀ k ≤ g.n, ∀ (c : ℕ) (p : Pt),
    (g.F.filter (fun R => g.s R ≤ k ∧ near k (g.l R) c ∧ p ∈ Set.Icc R.1 R.2)).card ≤ 32*scale k
  miss : ∀ k ≤ g.n, ∀ T ∈ g.F, (g.F.filter (fun H => g.s H = k ∧ VCross H T ∧
    g.close k H T ∧ g.y H ∉ Set.Icc T.1.2 T.2.2)).card ≤ 8*scale k

end Scene

def mass (a : Weight) (R : Rect) : ℝ := ∑ t : Kind, a (R,t)
def tail (a : ℕ → Weight) (k : ℕ) (R : Rect) : ℝ :=
  ∑ j ∈ Finset.range (k+1), mass (a j) R

namespace Scene
variable (g : Scene)

structure Basic (k : ℕ) (a : Weight) : Prop where
  nn : ∀ i ∈ g.pool, 0 ≤ a i
  one : ∀ R ∈ g.F, mass a R ≤ 1
  active : ∀ i ∈ g.pool, a i ≠ 0 → g.s i.1 ≤ k
  base : ∀ R ∈ g.F, a (R,none) ≠ 0 → g.s R = k

def Bound (k : ℕ) (a : Weight) : Prop :=
  ∀ d T, g.live k T → g.L k a d T ≤ 104 * width k

def Step : Prop :=
  ∀ (k : ℕ), k ≤ g.n → ∀ (a b : Weight), g.Basic k a →
    (k+3 ≤ g.n → g.Basic (k+3) b ∧ g.Bound (k+3) b) →
    (∀ R ∈ g.F, ∀ d : Bool, a (R,some d) ≤
      if k+3 ≤ g.n then g.B (k+3) b d R / (208 * width (k+3)) else 0) →
    g.Bound k a

structure Assigned (a : ℕ → Weight) : Prop where
  basic : ∀ k ≤ g.n, g.Basic k (a k)
  bound : ∀ k ≤ g.n, g.Bound k (a k)
  total : ∀ R ∈ g.F, tail a g.n R = 1
  pay : ∀ (k : ℕ), k+3 ≤ g.n → ∀ R ∈ g.F, ∀ d : Bool,
    tail a k R * g.B (k+3) (a (k+3)) d R / width (k+3) ≤ 208 * a k (R,some d)

end Scene
end
end G76.MS

namespace G76.MS
open scoped Classical
noncomputable section

theorem toward_close {d : Bool} {k x y : ℕ} (h : towards d k x y) :
    near k x y := by
  unfold towards at h
  unfold near
  split at h <;> omega

theorem band_towards {d : Bool} {k x y : ℕ} (h : inBand d x y (scale k)) :
    towards d k x y := by
  have hp : 0 < scale k := Nat.two_pow_pos _
  unfold towards
  unfold inBand at h
  cases d <;> simp only [Bool.false_eq_true,if_true,if_false] at * <;> omega

namespace Scene
variable (g : Scene)

theorem mem_pool {i : Part} : i ∈ g.pool ↔ i.1 ∈ g.F := by simp [pool]

theorem sum_pool (f : Part → ℝ) :
    (∑ i ∈ g.pool, f i) = ∑ R ∈ g.F, ∑ t : Kind, f (R,t) :=
  Finset.sum_product _ _ _

theorem B_nonneg {k : ℕ} {a : Weight} (h : g.Basic k a) (d : Bool) (T : Rect) :
    0 ≤ g.B k a d T := by
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact h.nn i hi
  · exact le_rfl

theorem B_le_L {k : ℕ} {a : Weight} (h : g.Basic k a) (d : Bool) (T : Rect) :
    g.B k a d T ≤ g.L k a d T := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hb : g.band k d i T
  · have hw : g.wide k d i T := ⟨hb.1,band_towards hb.2⟩
    rw [if_pos hb,if_pos hw]
  · rw [if_neg hb]
    split
    · exact h.nn i hi
    · exact le_rfl

theorem cross_sign {g : Scene} (v : g.Valid) {S T : Rect} (hs : S ∈ g.F)
    (ht : T ∈ g.F) {d e : Bool} {k : ℕ} (hc : cross d S T)
    (h : towards e k (g.l S) (g.l T)) : e = d := by
  cases d <;> cases e <;> try rfl
  · exact ((v.order T ht S hs hc).not_gt h.1).elim
  · exact ((v.order S hs T ht hc).not_gt h.1).elim

end Scene
end
end G76.MS

namespace G76.MS
open scoped Classical

namespace Prune

/-- Test the two groups on the full family at each scale. Smaller active
families will only be used to provide sufficient witnesses. -/
def Witness (F : Finset Rect) (l : Rect → ℕ) (R : Rect) (k : ℕ) (p : Pt) : Prop :=
  let W := 2^k
  let a := l R / W
  p ∈ Set.Icc R.1 R.2 ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ R.2.2 ≤ U.2.2)).card ∧
    4*W ≤ (F.filter (fun U => a*W ≤ l U ∧ l U < (a+1)*W ∧
      p ∈ Set.Icc U.1 U.2 ∧ U.1.2 ≤ R.1.2)).card

variable {F : Finset Rect} {l s : Rect → ℕ} {y : Rect → ℝ}
  {R T : Rect} {D k : ℕ} {p : Pt}

theorem Witness.depth (hw : Witness F l R k p)
    (hD : ∀ q : Pt, (F.filter (fun U => q ∈ Set.Icc U.1 U.2)).card ≤ D) :
    4*2^k ≤ D := by
  refine hw.2.1.trans ((Finset.card_le_card ?_).trans (hD p))
  intro U hu
  obtain ⟨hm,_,_,hp,_⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hm,hp⟩

/-- The largest witnessing scale exists, with zero as a fallback. -/
def Chosen (F : Finset Rect) (l : Rect → ℕ) (R : Rect) (i : ℕ) (t : ℝ) : Prop :=
  (i = 0 ∨ ∃ p : Pt, Witness F l R i p ∧ p.2 = t) ∧
  ∀ k p, Witness F l R k p → k ≤ i

theorem select (l : Rect → ℕ)
    (hD : ∀ q : Pt, (F.filter (fun U => q ∈ Set.Icc U.1 U.2)).card ≤ D) (R : Rect) :
    ∃ i t, Chosen F l R i t := by
  let A := (Finset.range (D+1)).filter (fun i => i = 0 ∨ ∃ p, Witness F l R i p)
  have h0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inl rfl⟩
  obtain ⟨i,hi,hmax⟩ := A.exists_max_image id ⟨0,h0⟩
  have hle (k : ℕ) (p : Pt) (hw : Witness F l R k p) : k ≤ i := by
    have hk : k < 2^k := Nat.lt_two_pow_self
    have := hw.depth hD
    exact hmax k (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),Or.inr ⟨p,hw⟩⟩)
  rcases (Finset.mem_filter.mp hi).2 with h|⟨p,h⟩
  · exact ⟨i,R.1.2,Or.inl h,hle⟩
  · exact ⟨i,p.2,Or.inr ⟨p,h,rfl⟩,hle⟩

theorem Chosen.depth {i : ℕ} {t : ℝ} (h : Chosen F l R i t) (h4 : 4 ≤ D)
    (hD : ∀ q : Pt, (F.filter (fun U => q ∈ Set.Icc U.1 U.2)).card ≤ D) :
    4*2^i ≤ D := by
  rcases h.1 with rfl|⟨p,hw,_⟩
  · simpa using h4
  · exact hw.depth hD

/-- A parent cell cannot contain too many active rectangles through p:
otherwise the full family would already witness removal at that parent. -/
theorem parent_cell (hs : ∀ U ∈ F, Chosen F l U (s U) (y U))
    (k a : ℕ) (p : Pt) (B : Finset Rect) (hB : B ⊆ F)
    (ha : ∀ U ∈ B, s U ≤ k ∧ l U / 2^(k+1) = a ∧ p ∈ Set.Icc U.1 U.2) :
    B.card ≤ 16*2^k := by
  by_contra! hn
  obtain ⟨R,hr,ht,hb⟩ := survivor_rank B (2^k) hn
  obtain ⟨hi,hc,hp⟩ := ha R hr
  have sub (U : Rect) (hu : U ∈ B) :
      U ∈ F ∧ a*2^(k+1) ≤ l U ∧ l U < (a+1)*2^(k+1) ∧ p ∈ Set.Icc U.1 U.2 := by
    obtain ⟨_,he,hq⟩ := ha U hu
    rw [← he]
    exact ⟨hB hu,Nat.div_mul_le_self _ _,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _),hq⟩
  have hw : Witness F l R (k+1) p := by
    have he : 4 * 2^(k+1) = 8 * 2^k := by rw [pow_succ]; omega
    unfold Witness
    dsimp only
    rw [hc,he]
    refine ⟨hp,ht.trans (Finset.card_le_card ?_),hb.trans (Finset.card_le_card ?_)⟩
    · intro U hu
      obtain ⟨hm,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hf,hl,hr',hq⟩ := sub U hm
      exact Finset.mem_filter.mpr ⟨hf,hl,hr',hq,hu'⟩
    · intro U hu
      obtain ⟨hm,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hf,hl,hr',hq⟩ := sub U hm
      exact Finset.mem_filter.mpr ⟨hf,hl,hr',hq,hu'⟩
  exact (Nat.not_succ_le_self k) (((hs R (hB hr)).2 _ _ hw).trans hi)

/-- A label window of radius 2^k meets at most two parent cells. -/
theorem local_depth (hs : ∀ U ∈ F, Chosen F l U (s U) (y U)) (k c : ℕ) (p : Pt) :
    (F.filter (fun R => s R ≤ k ∧ near k (l R) c ∧ p ∈ Set.Icc R.1 R.2)).card ≤
      32*scale k := by
  let A := F.filter (fun R => s R ≤ k ∧ near k (l R) c ∧ p ∈ Set.Icc R.1 R.2)
  let W := 2^(k+1)
  have hw : 0 < W := Nat.two_pow_pos _
  have he : W = scale k * 2 := pow_succ _ _
  let a := (c - scale k) / W
  let cell := fun j => A.filter (fun R => l R / W = j)
  have bound (j : ℕ) : (cell j).card ≤ 16*scale k := by
    refine parent_cell hs k j p (cell j)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_
    intro U hu
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,hi,_,hp⟩ := Finset.mem_filter.mp hm
    exact ⟨hi,hc,hp⟩
  have upper : c - scale k < (a+1)*W :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have sub : A ⊆ cell a ∪ cell (a+1) := by
    intro R hr
    obtain ⟨_,_,⟨hl,hu⟩,_⟩ := Finset.mem_filter.mp hr
    have lo : a ≤ l R / W := Nat.div_le_div_right (Nat.sub_le_iff_le_add.mpr hu.le)
    have hi : l R / W < a+2 := by
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      rw [Nat.succ_mul (a+1) W]
      omega
    by_cases hh : l R / W = a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,by omega⟩)
  have := ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (bound a) (bound (a+1)))
  rwa [← Nat.add_mul] at this

/-- At scale zero a crossing cannot have close labels. At positive
scales the chosen point and its two groups give a missed mark. -/
theorem missed {z : Rect → ℝ} {d : ℕ} (h : GoodLabels binLabel F d D l z)
    (hs : ∀ U ∈ F, Chosen F l U (s U) (y U)) (hk : k ≤ d) (ht : T ∈ F) :
    (F.filter (fun H => s H = k ∧ VCross H T ∧ near k (l H) (l T) ∧
      y H ∉ Set.Icc T.1.2 T.2.2)).card ≤ 8*scale k := by
  refine h.missed_crossings ht k hk _ (Finset.filter_subset _ _)
    (fun _ hu => (Finset.mem_filter.mp hu).2.2.1)
    (fun _ hu => (Finset.mem_filter.mp hu).2.2.2.1.2) ?_
  intro H hu
  obtain ⟨hf,hi,hv,hc,ho⟩ := Finset.mem_filter.mp hu
  have hc' : l T < l H + 2^k := hc.2
  rcases (hs H hf).1 with he|⟨p,hw,hp⟩
  · have := h.cross_lt hf ht hv
    rw [← hi,he,pow_zero] at hc'
    omega
  · rw [hi] at hw
    rw [← hp] at ho
    exact ⟨p,hw.1,ho,hw.2⟩

/-- Select the largest admissible dyadic exponent. -/
theorem last_scale (h4 : 4 ≤ D) :
    ∃ n : ℕ, 4*2^n ≤ D ∧ n ≤ D ∧ ∀ i : ℕ, 4*2^i ≤ D → i ≤ n := by
  let A := (Finset.range (D+1)).filter (fun i => 4*2^i ≤ D)
  have h0 : 0 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by simpa using h4⟩
  obtain ⟨n,hn,hmax⟩ := A.exists_max_image id ⟨0,h0⟩
  obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hn
  refine ⟨n,ht,Nat.le_of_lt_succ (Finset.mem_range.mp hu),?_⟩
  intro i hi
  have : i < 2^i := Nat.lt_two_pow_self
  exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi⟩)

end Prune

theorem scene_exists (F : Finset Rect) (D : ℕ) (hd : 1514 ≤ D)
    (hx : AxisRegular F Prod.fst) (hy : AxisRegular F Prod.snd) (ha : AntiBoxes F)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ g : Scene, g.F = F ∧ g.D = D ∧ g.Valid := by
  have h4 : 4 ≤ D := by omega
  obtain ⟨n,hcap,hn,hmax⟩ := Prune.last_scale h4
  obtain ⟨l,z,h⟩ := labels_exist F D D (show D < 2^D from Nat.lt_two_pow_self).le hx hy hD
  choose s y hs using Prune.select l hD
  have hb : ∀ R ∈ F, Prune.Chosen F l R (s R) (y R) := fun R _ => hs R
  refine ⟨⟨F,D,n,l,s,y⟩,rfl,rfl,hcap,fun R hr => (h R hr).1,?_,hx,hy,ha,?_,?_,?_⟩
  · exact fun R _ => hmax (s R) ((hs R).depth h4 hD)
  · exact fun _ hH _ hT hv => h.cross_lt hH hT hv
  · exact fun k _ c p => Prune.local_depth hb k c p
  · exact fun _ hk _ ht => Prune.missed h hb (hk.trans hn) ht

end G76.MS

/- The two directions of the geometric incidence estimates. -/
namespace G76.MS.Scene.Valid
open scoped Classical

variable {g : Scene} (v : g.Valid)

/-- A family hit by n fixed witnesses, each at depth at most b. -/
private lemma points_count {B : Finset Rect} {n b : ℕ} (P : Finset Pt)
    (hp : P.card ≤ n) (hd : ∀ p : Pt, (B.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ b)
    (h : ∀ R ∈ B, ∃ p ∈ P, p ∈ Set.Icc R.1 R.2) : B.card ≤ n*b := by
  let atPt := fun p : Pt => B.filter (fun R => p ∈ Set.Icc R.1 R.2)
  have sub : B ⊆ P.biUnion atPt := by
    intro R hR
    obtain ⟨p,hp',hm⟩ := h R hR
    exact Finset.mem_biUnion.mpr ⟨p,hp',Finset.mem_filter.mpr ⟨hR,hm⟩⟩
  exact (Finset.card_le_card sub).trans
    ((Finset.card_biUnion_le_card_mul _ _ b (fun p _ => hd p)).trans
      (Nat.mul_le_mul_right b hp))

private lemma two_points {B : Finset Rect} {w : ℕ} (p q : Pt)
    (hd : ∀ z : Pt, (B.filter (fun R => z ∈ Set.Icc R.1 R.2)).card ≤ 32*w)
    (h : ∀ R ∈ B, p ∈ Set.Icc R.1 R.2 ∨ q ∈ Set.Icc R.1 R.2) :
    B.card ≤ 64*w := by
  rw [show 64 = 2 * 32 by rfl, Nat.mul_assoc]
  refine points_count {p,q} (by simpa using Finset.card_insert_le p ({q} : Finset Pt)) hd ?_
  intro R hR
  rcases h R hR with h|h
  · exact ⟨p,by simp,h⟩
  · exact ⟨q,by simp,h⟩

private lemma horizontal_point {S R T : Rect} (hv : VCross T R) (ht : T.1 ≤ T.2)
    (ha : S.1.1 < R.1.1 ∧ R.2.1 < S.2.1 ∧ S.1.2 ≤ R.2.2 ∧ R.1.2 ≤ S.2.2)
    (hn : ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2)) :
    (T.1.1,S.1.2) ∈ Set.Icc R.1 R.2 ∨ (T.1.1,S.2.2) ∈ Set.Icc R.1 R.2 := by
  obtain ⟨hl,hr,hb,ha'⟩ := ha
  have hx := ht.1.trans hv.2.2.le
  rcases le_total R.1.2 S.1.2 with h|h
  · exact .inl ⟨⟨hv.2.1.le,h⟩,⟨hx,hb⟩⟩
  · have hi : S.2.2 ≤ R.2.2 :=
      le_of_not_gt fun he => hn ⟨⟨hl.le,h⟩,⟨hr.le,he.le⟩⟩
    exact .inr ⟨⟨hv.2.1.le,ha'⟩,⟨hx,hi⟩⟩

include v in
private lemma local_depth {k : ℕ} (hk : k ≤ g.n) (T : Rect) {C : Finset Rect}
    (hc : ∀ R ∈ C, R ∈ g.F ∧ g.s R ≤ k ∧ g.close k R T) (p : Pt) :
    (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ 32 * scale k := by
  refine (Finset.card_le_card ?_).trans (v.depth k hk (g.l T) p)
  intro R hr
  obtain ⟨hR,hp⟩ := Finset.mem_filter.mp hr
  obtain ⟨hf,hs,hl⟩ := hc R hR
  exact Finset.mem_filter.mpr ⟨hf,hs,hl,hp⟩

include v in
theorem marked_count (k : ℕ) (hk : k ≤ g.n) (S : Rect) :
    (g.F.filter (fun T => g.s T ≤ k ∧ g.close k T S ∧ g.marked S T)).card ≤
    192 * scale k := by
  have h6 : (g.six S).card ≤ 6 := by
    unfold six
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (corners_le S))
  rw [show 192 = 6 * 32 by rfl, Nat.mul_assoc]
  refine points_count (g.six S) h6 (v.local_depth hk S ?_) ?_
  · intro R hr
    obtain ⟨hf,hs,hc,_⟩ := Finset.mem_filter.mp hr
    exact ⟨hf,hs,hc⟩
  · exact fun R hr => (Finset.mem_filter.mp hr).2.2.2

include v in
theorem noncross_count (k : ℕ) (hk : k ≤ g.n) (d : Bool) (T : Rect) (hT : T ∈ g.F) :
    (g.F.filter (fun S => g.s S ≤ k ∧ g.close k S T ∧ arrow d S T ∧ ¬cross d S T)).card ≤
    64 * scale k := by
  let C := g.F.filter (fun S => g.s S ≤ k ∧ g.close k S T ∧ arrow d S T ∧ ¬cross d S T)
  have hd : ∀ p : Pt, (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ 32 * scale k := by
    refine v.local_depth hk T ?_
    intro R hr
    obtain ⟨hf,hs,hc,_⟩ := Finset.mem_filter.mp hr
    exact ⟨hf,hs,hc⟩
  cases d
  · refine two_points T.1 (T.1.1,T.2.2) hd ?_
    intro S hs
    obtain ⟨_,_,_,ha,hn⟩ := Finset.mem_filter.mp hs
    change (S.1.1 < T.1.1 ∧ T.2.1 < S.2.1) ∧ S.1.2 ≤ T.2.2 ∧ T.1.2 ≤ S.2.2 at ha
    change ¬ VCross T S at hn
    have hx := (v.hx.1 T hT).le.trans ha.1.2.le
    rcases le_or_gt S.1.2 T.1.2 with h|h
    · exact .inl ⟨⟨ha.1.1.le,h⟩,⟨hx,ha.2.2⟩⟩
    · have hy : T.2.2 ≤ S.2.2 := le_of_not_gt (fun he => hn ⟨⟨h,he⟩,ha.1⟩)
      exact .inr ⟨⟨ha.1.1.le,ha.2.1⟩,⟨hx,hy⟩⟩
  · refine two_points T.1 (T.2.1,T.1.2) hd ?_
    intro S hs
    obtain ⟨_,_,_,ha,hn⟩ := Finset.mem_filter.mp hs
    change Taller S T ∧ S.1.1 ≤ T.2.1 ∧ T.1.1 ≤ S.2.1 at ha
    change ¬ VCross S T at hn
    have hy := (v.hy.1 T hT).le.trans ha.1.2.le
    rcases le_or_gt S.1.1 T.1.1 with h|h
    · exact .inl ⟨⟨h,ha.1.1.le⟩,⟨ha.2.2,hy⟩⟩
    · have hx : T.2.1 ≤ S.2.1 := le_of_not_gt (fun he => hn ⟨ha.1,h,he⟩)
      exact .inr ⟨⟨ha.2.1,ha.1.1.le⟩,⟨hx,hy⟩⟩

include v in
lemma arrow_anti {S R : Rect} {d : Bool} (hS : S ∈ g.F) (hR : R ∈ g.F)
    (ha : arrow d S R) : ¬(S.1 ≤ R.1 ∧ R.2 ≤ S.2) := by
  intro hn
  have eq := v.anti S hS R hR hn.1 hn.2
  subst S
  cases d <;> simp [arrow,Taller] at ha

include v in
theorem transfer_count (k : ℕ) (hk : k ≤ g.n) (d : Bool) (T : Rect) (hT : T ∈ g.F)
    (i : Part) (hi : i ∈ g.pool) :
    ((g.links k d T).filter (fun R => g.band (k+3) d i R)).card ≤ 64 * scale k := by
  let C := (g.links k d T).filter (fun R => g.band (k+3) d i R)
  have info (R : Rect) (hr : R ∈ C) : R ∈ g.F ∧ g.s R ≤ k ∧ g.close k R T ∧
      cross d R T ∧ arrow d i.1 R ∧ ¬ (i.1.1 ≤ R.1 ∧ R.2 ≤ i.1.2) := by
    obtain ⟨hl,hb⟩ := Finset.mem_filter.mp hr
    obtain ⟨hf,hs,hc,hcl⟩ := Finset.mem_filter.mp hl
    have ha := hb.1.1
    exact ⟨hf,hs,hcl,hc,ha,v.arrow_anti (Finset.mem_product.mp hi).1 hf ha⟩
  have hd : ∀ p : Pt, (C.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ 32 * scale k := by
    refine v.local_depth hk T ?_
    intro R hr
    obtain ⟨hf,hs,hc,_⟩ := info R hr
    exact ⟨hf,hs,hc⟩
  have ht : T.1 ≤ T.2 := ⟨(v.hx.1 T hT).le,(v.hy.1 T hT).le⟩
  cases d
  · refine two_points (T.1.1,i.1.1.2) (T.1.1,i.1.2.2) hd ?_
    intro R hr
    obtain ⟨_,_,_,hc,ha,hn⟩ := info R hr
    change (_ ∧ _) ∧ _ ∧ _ at ha
    exact horizontal_point (S := i.1) hc ht ⟨ha.1.1,ha.1.2,ha.2⟩ hn
  · refine two_points (i.1.1.1,T.1.2) (i.1.2.1,T.1.2) hd ?_
    intro R hr
    obtain ⟨_,_,_,hc,ha,hn⟩ := info R hr
    change Taller i.1 R ∧ _ ∧ _ at ha
    exact transfer_point (S := i.1) hc ht ⟨ha.1,ha.2.1,ha.2.2,hn⟩

theorem transfer_wide {k : ℕ} {d : Bool} {T R : Rect} {i : Part}
    (hR : R ∈ g.links k d T) (hb : g.band (k+3) d i R) : g.wide (k+3) d i T := by
  obtain ⟨_,_,hc,hcl⟩ := Finset.mem_filter.mp hR
  obtain ⟨⟨ha,hn⟩,hband⟩ := hb
  refine ⟨⟨?_,?_⟩,transfer_band (sign i.2) (scale_step k) hcl.1 hcl.2 hband⟩
  · cases d
    · change VCross T R at hc
      change (i.1.1.1 < R.1.1 ∧ R.2.1 < i.1.2.1) ∧ i.1.1.2 ≤ R.2.2 ∧ R.1.2 ≤ i.1.2.2 at ha
      exact ⟨⟨ha.1.1.trans hc.2.1,hc.2.2.trans ha.1.2⟩,
        ha.2.1.trans hc.1.2.le,hc.1.1.le.trans ha.2.2⟩
    · exact transfer_arrow hc ha
  · rintro ⟨hi,rfl,hy⟩
    exact transfer_mark hc (fun h => hn ⟨hi,rfl,h⟩) hy

end G76.MS.Scene.Valid

/- Classification of intersecting pairs at equal and unequal scales. -/
namespace G76.MS.Scene.Valid
open scoped Classical

variable {g : Scene} (v : g.Valid)

/-- For intersecting intervals, the absence of a strict enclosure gives
an endpoint of the first interval in the second. -/
private theorem endpoint {a b c d : ℝ} (hl : a ≤ d) (hr : c ≤ b)
    (hn : ¬ (a < c ∧ d < b)) :
    ∃ x, (x = a ∨ x = b) ∧ c ≤ x ∧ x ≤ d := by
  rcases le_or_gt c a with h|h
  · exact ⟨a,.inl rfl,h,hl⟩
  · exact ⟨b,.inr rfl,hr,le_of_not_gt (fun he => hn ⟨h,he⟩)⟩

private theorem unmarked_arrow {S T : Rect}
    (h : ¬Disjoint (Set.Icc S.1 S.2) (Set.Icc T.1 T.2)) (hn : ¬g.marked S T) :
    arrow true S T ∨ arrow false S T := by
  obtain ⟨p,hp,hq⟩ := Set.not_disjoint_iff.mp h
  have xl := hp.1.1.trans hq.2.1
  have xr := hq.1.1.trans hp.2.1
  have yl := hp.1.2.trans hq.2.2
  have yr := hq.1.2.trans hp.2.2
  by_cases hv : Taller S T
  · exact .inl ⟨hv,xl,xr⟩
  by_cases hw : S.1.1 < T.1.1 ∧ T.2.1 < S.2.1
  · exact .inr ⟨hw,yl,yr⟩
  obtain ⟨x,hx,hxl,hxr⟩ := endpoint xl xr hw
  obtain ⟨y,hy,hyl,hyr⟩ := endpoint yl yr hv
  apply False.elim
  apply hn
  refine ⟨(x,y),?_,⟨hxl,hyl⟩,⟨hxr,hyr⟩⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [six,corners]

include v in
private theorem unmarked_rel {i : Part} {T : Rect} {d : Bool} (hi : i ∈ g.pool)
    (ht : T ∈ g.F) (hn : ¬g.marked i.1 T) (ha : arrow d i.1 T) : g.rel d i T := by
  refine ⟨ha,?_⟩
  rintro ⟨_,rfl,hy⟩
  have hnc := v.arrow_anti (Finset.mem_product.mp hi).1 ht ha
  change Taller i.1 T ∧ i.1.1.1 ≤ T.2.1 ∧ T.1.1 ≤ i.1.2.1 at ha
  apply hn
  rcases le_or_gt T.1.1 i.1.1.1 with h|h
  · exact ⟨(i.1.1.1,g.y i.1),by simp [six],⟨h,hy.1⟩,⟨ha.2.1,hy.2⟩⟩
  · have he : i.1.2.1 ≤ T.2.1 :=
      le_of_not_gt fun hh => hnc ⟨⟨h.le,ha.1.1.le⟩,⟨hh.le,ha.1.2.le⟩⟩
    exact ⟨(i.1.2.1,g.y i.1),by simp [six],⟨ha.2.2,hy.1⟩,⟨he,hy.2⟩⟩

include v in
private theorem unmarked_incidence {i : Part} {T : Rect} (hi : i ∈ g.pool)
    (ht : T ∈ g.F) (h : ¬Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc T.1 T.2))
    (hn : ¬g.marked i.1 T) : g.rel true i T ∨ g.rel false i T :=
  (unmarked_arrow h hn).imp (v.unmarked_rel hi ht hn) (v.unmarked_rel hi ht hn)

include v in
private theorem orient {k : ℕ} {i j : Part} (hi : i ∈ g.pool) (hj : j ∈ g.pool)
    (hs : sign i.2 = sign j.2) (hc : g.close k i.1 j.1)
    (ha : g.rel true i j.1) (hb : g.rel false j i.1) :
    g.wide k (sign j.2) i j.1 ∨ g.wide k (sign i.2) j i.1 := by
  have hv : VCross i.1 j.1 := ⟨ha.1.1,hb.1.1⟩
  have hlt := v.order _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hj).1 hv
  cases he : sign i.2
  · refine .inr ⟨hb,?_⟩
    rw [← hs,he]
    exact ⟨hlt,hc.2⟩
  · rw [← hs,he]
    refine .inl ⟨ha,?_⟩
    rw [he]
    exact ⟨hlt,hc.2⟩

include v in
theorem class_equal {k : ℕ} {i j : Part} (hi : i ∈ g.pool) (hj : j ∈ g.pool)
    (h : ¬Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc j.1.1 j.1.2))
    (hs : sign i.2 = sign j.2) (hc : g.close k i.1 j.1) :
    g.marked i.1 j.1 ∨ g.marked j.1 i.1 ∨
      g.wide k (sign j.2) i j.1 ∨ g.wide k (sign i.2) j i.1 := by
  by_cases hn : g.marked i.1 j.1
  · exact .inl hn
  by_cases hm : g.marked j.1 i.1
  · exact .inr (.inl hm)
  refine .inr (.inr ?_)
  have a := v.unmarked_incidence hi (Finset.mem_product.mp hj).1 h hn
  have b := v.unmarked_incidence hj (Finset.mem_product.mp hi).1 (fun hd => h hd.symm) hm
  rcases a with a|a <;> rcases b with b|b
  · exact (lt_asymm a.1.1.1 b.1.1.1).elim
  · exact v.orient hi hj hs hc a b
  · exact (v.orient hj hi hs.symm (k := k) ⟨hc.2,hc.1⟩ b a).symm
  · exact (lt_asymm a.1.1.1 b.1.1.1).elim

include v in
theorem class_diff {k : ℕ} {i : Part} {T : Rect} (hi : i ∈ g.pool) (ht : T ∈ g.F)
    (h : ¬Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc T.1 T.2))
    (hb : inBand (sign i.2) (g.l i.1) (g.l T) (scale k)) :
    g.marked i.1 T ∨ g.band k true i T ∨ g.band k false i T := by
  by_cases hn : g.marked i.1 T
  · exact .inl hn
  exact .inr ((v.unmarked_incidence hi ht h hn).imp (fun ha => ⟨ha,hb⟩) (fun ha => ⟨ha,hb⟩))

end G76.MS.Scene.Valid

/- Bounds for one step of the multiscale recursion. -/
namespace G76.MS.Scene
open scoped Classical
noncomputable section
namespace LocalSum

variable {g : Scene} {k : ℕ} {a : Weight}

def side (g : Scene) (k : ℕ) (d : Bool) (T R : Rect) : Prop :=
  g.s R ≤ k ∧ g.close k R T ∧ arrow d R T ∧ ¬cross d R T
def miss (g : Scene) (k : ℕ) (T R : Rect) : Prop :=
  g.s R = k ∧ VCross R T ∧ g.close k R T ∧ g.y R ∉ Set.Icc T.1.2 T.2.2

theorem one_kind (h : g.Basic k a) {R : Rect} (hR : R ∈ g.F) (t : Kind) :
    a (R,t) ≤ 1 := by
  apply le_trans _ (h.one R hR)
  exact Finset.single_le_sum (f := fun u : Kind => a (R,u))
    (fun u _ => h.nn (R,u) (g.mem_pool.mpr hR)) (Finset.mem_univ t)

theorem local_row (v : g.Valid) (h : g.Basic k a) (d : Bool) (T : Rect)
    (ht : T ∈ g.F) (R : Rect) (hr : R ∈ g.F) :
    (∑ t : Kind, if g.wide k d (R,t) T then a (R,t) else 0) ≤
      (if side g k d T R then (1:ℝ) else 0) + (if miss g k T R then 1 else 0) +
      (if R ∈ g.links k d T then a (R,some d) else 0) := by
  have hn (t : Kind) := h.nn (R,t) (g.mem_pool.mpr hr)
  have hn₁ : 0 ≤ (if miss g k T R then (1:ℝ) else 0) := by split <;> norm_num
  have hn₂ : 0 ≤ (if R ∈ g.links k d T then a (R,some d) else 0) := by
    split
    · exact hn _
    · exact le_rfl
  by_cases hs : side g k d T R
  · rw [if_pos hs]
    have hh : (∑ t : Kind, if g.wide k d (R,t) T then a (R,t) else 0) ≤ 1 := by
      refine le_trans ?_ (h.one R hr)
      apply Finset.sum_le_sum
      intro t _
      split
      · exact le_rfl
      · exact hn _
    exact hh.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right hn₁) hn₂)
  rw [if_neg hs,zero_add]
  let m := if miss g k T R then (1:ℝ) else 0
  let z := if R ∈ g.links k d T then a (R,some d) else 0
  have b (t : Kind) :
      (if g.wide k d (R,t) T then a (R,t) else 0) ≤
        (if t = none then m else 0) + (if t = some d then z else 0) := by
    have hnz : 0 ≤ (if t = none then m else 0) + (if t = some d then z else 0) := add_nonneg (by split; exact hn₁; exact le_rfl) (by split; exact hn₂; exact le_rfl)
    by_cases hw : g.wide k d (R,t) T
    · rw [if_pos hw]
      by_cases hz : a (R,t) = 0
      · exact hz.le.trans hnz
      have hl : g.s R ≤ k := h.active (R,t) (g.mem_pool.mpr hr) hz
      have hc : g.close k R T := toward_close hw.2
      have hx : cross d R T := by
        by_contra hno
        exact hs ⟨hl,hc,hw.1.1,hno⟩
      have he : sign t = d := cross_sign v hr ht hx hw.2
      cases t with
      | none =>
        change true = d at he
        subst d
        have hmiss : miss g k T R :=
          ⟨h.base R hr hz,hx,hc,fun hy => hw.1.2 ⟨rfl,rfl,hy⟩⟩
        simpa [m,hmiss] using one_kind h hr none
      | some e =>
        change e = d at he
        subst e
        have hmem : R ∈ g.links k d T := Finset.mem_filter.mpr ⟨hr,hl,hx,hc⟩
        simp [z,hmem]
    · rw [if_neg hw]; exact hnz
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,m,z]
    using (Finset.sum_le_sum (s := Finset.univ) (fun t _ => b t))

theorem local_L (v : g.Valid) (hk : k ≤ g.n) (h : g.Basic k a) (d : Bool)
    (T : Rect) (ht : T ∈ g.F) :
    g.L k a d T ≤ 72 * width k + ∑ R ∈ g.links k d T, a (R,some d) := by
  have hside : ((g.F.filter (side g k d T)).card : ℝ) ≤ 64 * width k := by
    have he : g.F.filter (side g k d T) =
        g.F.filter (fun S => g.s S ≤ k ∧ g.close k S T ∧ arrow d S T ∧ ¬cross d S T) := by
      ext; simp only [Finset.mem_filter,side]
    rw [he]
    unfold width
    exact_mod_cast v.noncross_count k hk d T ht
  have hmiss : ((g.F.filter (miss g k T)).card : ℝ) ≤ 8 * width k := by
    have he : g.F.filter (miss g k T) =
        g.F.filter (fun H => g.s H = k ∧ VCross H T ∧ g.close k H T ∧
          g.y H ∉ Set.Icc T.1.2 T.2.2) := by
      ext; simp only [Finset.mem_filter,miss]
    rw [he]
    unfold width
    exact_mod_cast v.miss k hk T ht
  have he : g.F.filter (fun R => R ∈ g.links k d T) = g.links k d T := by
    ext R
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => (Finset.mem_filter.mp h).1))
  unfold L
  rw [g.sum_pool]
  apply le_trans (Finset.sum_le_sum (fun R hr => local_row v h d T ht R hr))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.sum_filter,he,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one]
  linarith

end LocalSum
end
end G76.MS.Scene

/- One larger scale pays for all crossing terms at the smaller scale. -/
namespace G76.MS.Scene
open scoped Classical
noncomputable section

theorem transfer_sum {g : Scene} (v : g.Valid) {k : ℕ} (hk : k ≤ g.n)
    (d : Bool) (T : Rect) (ht : T ∈ g.F) {b : Weight} (hb : g.Basic (k+3) b) :
    (∑ R ∈ g.links k d T, g.B (k+3) b d R) ≤
      (64 * width k) * g.L (k+3) b d T := by
  unfold B L
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : g.wide (k+3) d i T
  · rw [if_pos hw, ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hb.nn i hi)
    unfold width
    exact_mod_cast (v.transfer_count k hk d T ht i hi)
  · rw [if_neg hw, mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro R hr
    exact if_neg (fun h => hw (Valid.transfer_wide hr h))

theorem link_sum {g : Scene} (v : g.Valid) {k : ℕ} (hk : k ≤ g.n)
    (d : Bool) (T : Rect) (ht : g.live k T) (a b : Weight)
    (hpar : k+3 ≤ g.n → g.Basic (k+3) b ∧ g.Bound (k+3) b)
    (hq : ∀ R ∈ g.F, ∀ e : Bool, a (R,some e) ≤
      if k+3 ≤ g.n then g.B (k+3) b e R / (208 * width (k+3)) else 0) :
    (∑ R ∈ g.links k d T, a (R,some d)) ≤ 32 * width k := by
  refine le_trans (Finset.sum_le_sum (fun R hr => hq R (Finset.mem_filter.mp hr).1 d)) ?_
  by_cases hp : k+3 ≤ g.n
  · obtain ⟨hb,hl⟩ := hpar hp
    have hL := hl d T ⟨ht.1,ht.2.trans (Nat.le_add_right _ _)⟩
    simp only [if_pos hp,div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    have hw := width_pos k
    have hw' := width_pos (k+3)
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 208 * width (k+3))).mpr
    calc
      _ ≤ (64 * width k) * g.L (k+3) b d T := transfer_sum v hk d T ht.1 hb
      _ ≤ (64 * width k) * (104 * width (k+3)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  · have hw := width_pos k
    simp only [if_neg hp,Finset.sum_const_zero]
    positivity

theorem step {g : Scene} (v : g.Valid) : g.Step := by
  intro k hk a b ha hp hq d T ht
  apply (LocalSum.local_L v hk ha d T ht.1).trans
  linarith [link_sum v hk d T ht a b hp hq]

end
end G76.MS.Scene

namespace G76.MS
open scoped Classical

namespace Assignment

/-- Extend the assignment downwards. Each step only looks at the state just
above its own level and the slice three levels above. Both are unchanged
when lower levels are filled in. -/
private theorem fill_slices {A B : Type} [Inhabited A] {n : ℕ}
    (ready : ℕ → B → Prop) (valid : ℕ → A → Prop)
    (step : ℕ → A → A → B → B → Prop) (start : B)
    (init : ready (n+1) start)
    (advance : ∀ k ≤ n, ∀ p : A, (k+3 ≤ n → valid (k+3) p) →
      ∀ r, ready (k+1) r → ∃ a s, ready k s ∧ valid k a ∧ step k a p r s) :
    ∃ (a : ℕ → A) (r : ℕ → B), r (n+1) = start ∧ ready 0 (r 0) ∧
      ∀ k ≤ n, valid k (a k) ∧ step k (a k) (a (k+3)) (r (k+1)) (r k) := by
  suffices h : ∀ m ≤ n+1, ∃ (a : ℕ → A) (r : ℕ → B),
      r (n+1) = start ∧ ready m (r m) ∧ ∀ k, m ≤ k → k ≤ n →
      valid k (a k) ∧ step k (a k) (a (k+3)) (r (k+1)) (r k) by
    obtain ⟨a,r,hs,hr,hk⟩ := h 0 (Nat.zero_le _)
    exact ⟨a,r,hs,hr,fun k => hk k (Nat.zero_le _)⟩
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    exact ⟨fun _ => default,fun _ => start,rfl,init,fun k hk hu => False.elim (by omega)⟩
  | of_succ m hm ih =>
    obtain ⟨a,r,hs,hr,hk⟩ := ih
    obtain ⟨b,t,ht,hb,he⟩ := advance m (by omega) (a (m+3))
      (fun hu => (hk (m+3) (by omega) hu).1) (r (m+1)) hr
    refine ⟨Function.update a m b,Function.update r m t,?_,?_,?_⟩
    · rwa [Function.update_of_ne (show n+1 ≠ m by omega)]
    · rwa [Function.update_self]
    · intro k hmk hkn
      rw [Function.update_of_ne (show k+3 ≠ m by omega),
        Function.update_of_ne (show k+1 ≠ m by omega)]
      by_cases h : k = m
      · subst k
        simp only [Function.update_self]
        exact ⟨hb,he⟩
      · simp only [Function.update_of_ne h]
        exact hk k (by omega) hkn

/-- At the start of level k the state has index k+1. Inactive rectangles
have exhausted their budgets. -/
private def Ready (g : Scene) (k : ℕ) (r : Rect → ℝ) : Prop :=
  ∀ R ∈ g.F, 0 ≤ r R ∧ r R ≤ 1 ∧ (k ≤ g.s R → r R = 0)

private def Flow (g : Scene) (k : ℕ) (a b : Weight) (r t : Rect → ℝ) : Prop :=
  (∀ R ∈ g.F, t R + mass a R = r R) ∧
  (k+3 ≤ g.n → ∀ R ∈ g.F, ∀ d : Bool,
    r R * g.B (k+3) b d R / width (k+3) = 208 * a (R,some d))

private theorem advance (g : Scene) (hs : g.Step) (k : ℕ) (hk : k ≤ g.n)
    (b : Weight) (hb : k+3 ≤ g.n → g.Basic (k+3) b ∧ g.Bound (k+3) b)
    (r : Rect → ℝ) (hr : Ready g (k+1) r) :
    ∃ (a : Weight) (t : Rect → ℝ), Ready g k t ∧
      (g.Basic k a ∧ g.Bound k a) ∧ Flow g k a b r t := by
  let c := fun (R : Rect) (d : Bool) =>
    if k+3 ≤ g.n then g.B (k+3) b d R / (208 * width (k+3)) else 0
  let q := fun (R : Rect) (d : Bool) => r R * c R d
  let rest := fun R => r R - (q R true + q R false)
  let t := fun R => if g.s R = k then 0 else rest R
  let a : Weight := fun i => match i.2 with
    | some d => q i.1 d
    | none => if g.s i.1 = k then rest i.1 else 0
  have hw := width_pos (k+3)
  have cn (R : Rect) (d : Bool) : 0 ≤ c R d := by
    unfold c
    split
    · next hp => exact div_nonneg (g.B_nonneg (hb hp).1 d R) (by positivity)
    · exact le_rfl
  have qn (R : Rect) (hR : R ∈ g.F) (d : Bool) : 0 ≤ q R d :=
    mul_nonneg (hr R hR).1 (cn R d)
  have cheap (R : Rect) (hR : R ∈ g.F) (d : Bool) : q R d ≤ r R * (1 / 2) := by
    by_cases ha : g.s R ≤ k
    · apply mul_le_mul_of_nonneg_left _ (hr R hR).1
      unfold c
      split
      · next hp =>
        have hh := (g.B_le_L (hb hp).1 d R).trans
          ((hb hp).2 d R ⟨hR,by omega⟩)
        exact (div_le_iff₀ (by positivity : 0 < 208 * width (k+3))).mpr (by linarith)
      · norm_num
    · have hz := (hr R hR).2.2 (by omega)
      simp [q,hz]
  have rest_bounds (R : Rect) (hR : R ∈ g.F) : 0 ≤ rest R ∧ rest R ≤ r R := by
    unfold rest
    exact ⟨sub_nonneg.mpr (by linarith [cheap R hR true,cheap R hR false]),
      sub_le_self _ (add_nonneg (qn R hR true) (qn R hR false))⟩
  have ready : Ready g k t := by
    intro R hR
    unfold t
    split
    · exact ⟨le_rfl,zero_le_one,fun _ => rfl⟩
    · next hne =>
      obtain ⟨hl,hu⟩ := rest_bounds R hR
      refine ⟨hl,hu.trans (hr R hR).2.1,fun h => ?_⟩
      exact le_antisymm (hu.trans_eq ((hr R hR).2.2 (by omega))) hl
  have balance (R : Rect) : t R + mass a R = r R := by
    unfold mass
    rw [Fintype.sum_option,Fintype.sum_bool]
    change t R + ((if g.s R = k then rest R else 0) + (q R true + q R false)) = r R
    unfold t
    split <;> simp [rest]
  have basic : g.Basic k a := by
    constructor
    · rintro ⟨R,u⟩ hi
      have hR : R ∈ g.F := g.mem_pool.mp hi
      cases u with
      | none =>
        change 0 ≤ if g.s R = k then rest R else 0
        exact ite_nonneg (rest_bounds R hR).1 le_rfl
      | some d => exact qn R hR d
    · intro R hR
      exact (le_add_of_nonneg_left (ready R hR).1).trans
        ((balance R).le.trans (hr R hR).2.1)
    · rintro ⟨R,u⟩ hi hn
      change g.s R ≤ k
      by_contra h
      have hz := (hr R (g.mem_pool.mp hi)).2.2 (by omega)
      have ne : g.s R ≠ k := by omega
      apply hn
      cases u <;> simp [a,q,hz,ne]
    · intro R _ hn
      by_contra h
      exact hn (by simp [a,h])
  have bound : g.Bound k a := by
    apply hs k hk a b basic hb
    intro R hR d
    change r R * c R d ≤ c R d
    exact mul_le_of_le_one_left (cn R d) (hr R hR).2.1
  refine ⟨a,t,ready,⟨basic,bound⟩,fun R _ => balance R,?_⟩
  intro hp R _ d
  change _ = 208 * (r R * c R d)
  unfold c
  rw [if_pos hp]
  field_simp

end Assignment

open Assignment in
/-- Budget conservation identifies the remaining mass before layer k with
the final mass at all layers up to and including k. -/
theorem assign (g : Scene) (hg : g.Valid) (hs : g.Step) :
    ∃ a : ℕ → Weight, g.Assigned a := by
  have init : Ready g (g.n+1) (fun _ => 1) := by
    intro R hR
    exact ⟨zero_le_one,le_rfl,fun h => False.elim ((hg.start R hR).not_gt h)⟩
  obtain ⟨a,r,hs',hr,h⟩ := fill_slices (Ready g)
    (fun k b => g.Basic k b ∧ g.Bound k b) (Flow g) _ init (advance g hs)
  have eq (R : Rect) (hR : R ∈ g.F) (k : ℕ) (hk : k ≤ g.n+1) :
      (∑ j ∈ Finset.range k, mass (a j) R) = r k R := by
    induction k with
    | zero => simpa using ((hr R hR).2.2 (Nat.zero_le _)).symm
    | succ k ih =>
      rw [Finset.sum_range_succ,ih (by omega)]
      exact (h k (by omega)).2.1 R hR
  refine ⟨a,fun k hk => (h k hk).1.1,fun k hk => (h k hk).1.2,?_,?_⟩
  · intro R hR
    unfold tail
    rw [eq R hR _ le_rfl,hs']
  · intro k hp R hR d
    unfold tail
    rw [eq R hR _ (by omega)]
    exact ((h k (by omega)).2.2 hp R hR d).le

end G76.MS

/- ## 8. Counting ordered pairs and summing all scales -/

namespace G76.MS
open scoped Classical
noncomputable section

abbrev Chunk := ℕ × Part
abbrev Plan := ℕ → Weight

def boxOf (i : Chunk) : Rect := i.2.1
def sizeOfPart (i : Chunk) : ℕ := scale i.1
def dirOf (i : Chunk) : Bool := sign i.2.2
def resOf (i : Chunk) : ℕ := i.1 % 3
def wt (a : Plan) (i : Chunk) := a i.1 i.2

namespace Scene
variable (g : Scene)
def pieces : Finset Chunk := Finset.range (g.n+1) ×ˢ g.pool
def labOf (i : Chunk) := g.l (boxOf i)
def fits := compatible dirOf resOf g.labOf sizeOfPart
def charge (a : Plan) (i j : Chunk) :=
  pairCharge boxOf sizeOfPart (wt a) g.fits i j

def cornerFee (a : Plan) (i j : Chunk) : ℝ :=
  if j.1 ≤ i.1 ∧ g.close i.1 j.2.1 i.2.1 ∧ g.marked i.2.1 j.2.1
  then wt a i * wt a j / width i.1 else 0

def sameFee (a : Plan) (i j : Chunk) : ℝ :=
  if i.1 = j.1 ∧ g.wide j.1 (sign j.2.2) i.2 j.2.1
  then wt a i * wt a j / width j.1 else 0

def deepFee (a : Plan) (d : Bool) (i j : Chunk) : ℝ :=
  if j.1 + 3 ≤ i.1 ∧ g.band i.1 d i.2 j.2.1
  then wt a i * wt a j / width i.1 else 0

theorem mem_pieces {i : Chunk} :
    i ∈ g.pieces ↔ i.1 ≤ g.n ∧ i.2 ∈ g.pool := by
  simp [pieces]

theorem sum_pieces (f : Chunk → ℝ) :
    (∑ i ∈ g.pieces, f i) = ∑ k ∈ Finset.range (g.n+1), ∑ u ∈ g.pool, f (k,u) :=
  Finset.sum_product _ _ _

theorem wt_nn {g : Scene} {a : Plan} (h : g.Assigned a) {i : Chunk} (hi : i ∈ g.pieces) :
    0 ≤ wt a i := by
  obtain ⟨hk,hu⟩ := g.mem_pieces.mp hi
  exact (h.basic i.1 hk).nn i.2 hu

theorem wt_live {g : Scene} {a : Plan} (h : g.Assigned a) {i : Chunk} (hi : i ∈ g.pieces)
    (hn : wt a i ≠ 0) : g.live i.1 i.2.1 := by
  obtain ⟨hk,hu⟩ := g.mem_pieces.mp hi
  exact ⟨g.mem_pool.mp hu,(h.basic i.1 hk).active i.2 hu hn⟩
end Scene
end
end G76.MS

namespace G76.MS.Scene
open scoped Classical

namespace LevelSum

lemma div_out {ι : Type} (s : Finset ι) (f : ι → ℝ) (x : ℝ) :
    (∑ i ∈ s, f i) / x = ∑ i ∈ s, f i / x := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

/-- Only the level of the receiving part contributes to the equal-scale fee. -/
lemma same_column {g : Scene} (a : Plan) (j : Chunk) (hj : j ∈ g.pieces) :
    (∑ i ∈ g.pieces, g.sameFee a i j) =
      g.L j.1 (a j.1) (sign j.2.2) j.2.1 * wt a j / width j.1 := by
  have hk : j.1 ∈ Finset.range (g.n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (g.mem_pieces.mp hj).1)
  rw [g.sum_pieces,Finset.sum_eq_single_of_mem j.1 hk]
  · unfold L
    rw [Finset.sum_mul,div_out]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : g.wide j.1 (sign j.2.2) u j.2.1 <;> simp [sameFee,wt,hu]
  · intro k _ hn
    simp [sameFee,hn]

/-- Collecting all parts supported on B counts each rectangle exactly once. -/
lemma mass_on {g : Scene} {a : Plan} (h : g.Assigned a)
    (B : Finset Rect) (hb : B ⊆ g.F) :
    (∑ j ∈ g.pieces, if j.2.1 ∈ B then wt a j else 0) = B.card := by
  rw [g.sum_pieces]
  simp_rw [g.sum_pool]
  rw [Finset.sum_comm]
  have he : (∑ T ∈ g.F, if T ∈ B then (1:ℝ) else 0) = B.card := by
    have hh : g.F.filter (fun T => T ∈ B) = B := by
      exact Finset.ext (fun T => Finset.mem_filter.trans
        ⟨fun h' => h'.2,fun h' => ⟨hb h',h'⟩⟩)
    rw [← Finset.sum_filter,hh]
    simp
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro T ht
  by_cases hm : T ∈ B
  · simp only [hm,if_true]
    exact h.total T ht
  · simp [hm]

lemma corner_row {g : Scene} {a : Plan} (h : g.Assigned a)
    (i : Chunk) (hi : i ∈ g.pieces)
    (hc : (g.F.filter (fun T => g.s T ≤ i.1 ∧ g.close i.1 T i.2.1 ∧
      g.marked i.2.1 T)).card ≤ 192 * scale i.1) :
    (∑ j ∈ g.pieces, g.cornerFee a i j) ≤ 192 * wt a i := by
  let B := g.F.filter (fun T =>
    g.s T ≤ i.1 ∧ g.close i.1 T i.2.1 ∧ g.marked i.2.1 T)
  have hc' : (B.card : ℝ) ≤ 192 * width i.1 := by
    unfold width
    exact_mod_cast hc
  have hw := width_pos i.1
  have hn := wt_nn h hi
  calc
    _ ≤ wt a i * (∑ j ∈ g.pieces, if j.2.1 ∈ B then wt a j else 0) / width i.1 := by
      rw [Finset.mul_sum,div_out]
      apply Finset.sum_le_sum
      intro j hj
      by_cases hz : wt a j = 0
      · simp [cornerFee,hz]
      have hl := wt_live h hj hz
      unfold cornerFee
      split
      · next hfit =>
        have hb : j.2.1 ∈ B := Finset.mem_filter.mpr
          ⟨hl.1,hl.2.trans hfit.1,hfit.2⟩
        rw [if_pos hb]
      · exact div_nonneg (mul_nonneg hn (ite_nonneg (wt_nn h hj) le_rfl)) hw.le
    _ ≤ _ := by
      rw [mass_on h B (Finset.filter_subset _ _)]
      apply (div_le_iff₀ hw).mpr
      exact (mul_le_mul_of_nonneg_left hc' hn).trans_eq (by ring)

end LevelSum

theorem same_total {g : Scene} {a : Plan} (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.sameFee a i j) ≤
      104 * ∑ i ∈ g.pieces, wt a i := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [LevelSum.same_column a j hj]
  by_cases hz : wt a j = 0
  · simp [hz]
  have hb := h.bound j.1 (g.mem_pieces.mp hj).1 (sign j.2.2) j.2.1 (wt_live h hj hz)
  apply (div_le_iff₀ (width_pos _)).mpr
  exact (mul_le_mul_of_nonneg_right hb (wt_nn h hj)).trans_eq (by ring)

theorem corner_total {g : Scene} {a : Plan} (h : g.Assigned a)
    (hc : ∀ (k : ℕ), k ≤ g.n → ∀ S : Rect, (g.F.filter (fun T =>
      g.s T ≤ k ∧ g.close k T S ∧ g.marked S T)).card ≤ 192*scale k) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.cornerFee a i j) ≤
      192 * ∑ i ∈ g.pieces, wt a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi =>
    LevelSum.corner_row h i hi (hc _ (g.mem_pieces.mp hi).1 _))

end G76.MS.Scene

namespace G76.MS.Scene
open scoped Classical

namespace DeepSum

/-- Fix the larger exponent m and one receiving piece. -/
lemma collect (g : Scene) (a : Plan) (d : Bool) (m : ℕ) (j : Chunk) :
    (∑ u ∈ g.pool, g.deepFee a d (m,u) j) =
      if j.1 + 3 ≤ m then wt a j * g.B m (a m) d j.2.1 / width m else 0 := by
  by_cases h : j.1 + 3 ≤ m
  · rw [if_pos h]
    unfold B
    rw [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hb : g.band m d u j.2.1 <;> simp [deepFee,h,hb,wt,div_eq_mul_inv,mul_comm]
  · simp [deepFee,h]

/-- Collect all receiving pieces. Each receiving rectangle contributes its
entire mass up to exponent k, exactly the tail in the payment inequality. -/
lemma row (g : Scene) (a : Plan) (d : Bool) (k : ℕ) (hk : k+3 ≤ g.n) :
    (∑ u ∈ g.pool, ∑ j ∈ g.pieces, g.deepFee a d (k+3,u) j) =
    ∑ T ∈ g.F, tail a k T * g.B (k+3) (a (k+3)) d T / width (k+3) := by
  rw [Finset.sum_comm]
  simp_rw [collect]
  rw [g.sum_pieces]
  simp_rw [g.sum_pool]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  let b := g.B (k+3) (a (k+3)) d T
  have hf : (Finset.range (g.n+1)).filter (fun j => j+3 ≤ k+3) = Finset.range (k+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  calc
    _ = ∑ j ∈ Finset.range (g.n+1), if j+3 ≤ k+3 then
          (∑ t : Kind, a j (T,t) * b / width (k+3)) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j+3 ≤ k+3 <;> simp only [wt,b,hj,if_true,if_false,Finset.sum_const_zero]
    _ = _ := by
      rw [← Finset.sum_filter,hf]
      simp only [b,tail,mass,div_eq_mul_inv,Finset.sum_mul]

/-- Sum the two signs at a fixed larger exponent. -/
lemma row_bound {g : Scene} {a : Plan} (h : g.Assigned a) (k : ℕ) (hk : k+3 ≤ g.n) :
    (∑ u ∈ g.pool, ∑ j ∈ g.pieces,
      (g.deepFee a true (k+3,u) j + g.deepFee a false (k+3,u) j)) ≤
        208 * ∑ u ∈ g.pool, a k u := by
  simp_rw [Finset.sum_add_distrib]
  rw [row g a true k hk,row g a false k hk,← Finset.sum_add_distrib,
      g.sum_pool,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T ht
  refine (add_le_add (h.pay k hk T ht true) (h.pay k hk T ht false)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have sub : ({some true,some false} : Finset Kind) ⊆ Finset.univ := Finset.subset_univ _
  have hle : (∑ t ∈ ({some true,some false} : Finset Kind), a k (T,t)) ≤
      ∑ t : Kind, a k (T,t) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg sub ?_
    exact fun t _ _ => (h.basic k (by omega)).nn (T,t) (g.mem_pool.mpr ht)
  simpa using hle

/-- An exponent below three has no smaller partner. Above that threshold
each exponent charges a different exponent three steps below it. -/
lemma shift (n : ℕ) (r c : ℕ → ℝ) (hz : ∀ m, m < 3 → r m = 0)
    (hc : ∀ k, k ≤ n → 0 ≤ c k) (hr : ∀ k, k+3 ≤ n → r (k+3) ≤ c k) :
    (∑ m ∈ Finset.range (n+1), r m) ≤ ∑ k ∈ Finset.range (n+1), c k := by
  by_cases h : n+1 ≤ 3
  · rw [Finset.sum_eq_zero (fun m hm => hz m ((Finset.mem_range.mp hm).trans_le h))]
    exact Finset.sum_nonneg (fun k hk => hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have he : n+1 = 3 + (n+1-3) := by omega
  conv_lhs => rw [he,Finset.sum_range_add]
  have hz' : (∑ m ∈ Finset.range 3, r m) = 0 :=
    Finset.sum_eq_zero (fun m hm => hz m (Finset.mem_range.mp hm))
  rw [hz',zero_add]
  have hs : Finset.range (n+1-3) ⊆ Finset.range (n+1) :=
    Finset.range_mono (Nat.sub_le _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun k hk _ => hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  apply Finset.sum_le_sum
  intro k hk
  rw [Nat.add_comm 3 k]
  have := Finset.mem_range.mp hk
  exact hr k (by omega)

end DeepSum

theorem deep_total {g : Scene} {a : Plan} (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces,
      (g.deepFee a true i j + g.deepFee a false i j)) ≤ 208 * ∑ i ∈ g.pieces, wt a i := by
  rw [g.sum_pieces,g.sum_pieces (wt a),Finset.mul_sum]
  refine DeepSum.shift g.n _ _ ?_ ?_ (DeepSum.row_bound h)
  · intro m hm
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬ j.1 + 3 ≤ m := by omega
    simp [deepFee,hn]
  · intro k hk
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (h.basic k hk).nn)

end G76.MS.Scene

/- Each intersecting compatible pair is paid for in at least one orientation. -/
namespace G76.MS.Scene
open scoped Classical

noncomputable def fee (g : Scene) (a : Plan) (i j : Chunk) : ℝ :=
  g.cornerFee a i j + g.sameFee a i j + (g.deepFee a true i j + g.deepFee a false i j)

private def covered (g : Scene) (i j : Chunk) : Prop :=
  (j.1 ≤ i.1 ∧ g.close i.1 j.2.1 i.2.1 ∧ g.marked i.2.1 j.2.1) ∨
  (i.1 = j.1 ∧ g.wide j.1 (sign j.2.2) i.2 j.2.1) ∨
  (j.1 + 3 ≤ i.1 ∧ g.band i.1 true i.2 j.2.1) ∨
  (j.1 + 3 ≤ i.1 ∧ g.band i.1 false i.2 j.2.1)

variable {g : Scene} {a : Plan} {i j : Chunk}

private theorem level_le {k l : ℕ} (h : scale k ≤ scale l) : k ≤ l :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

private theorem cover_diff (v : g.Valid) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces)
    (h : ¬Disjoint (Set.Icc i.2.1.1 i.2.1.2) (Set.Icc j.2.1.1 j.2.1.2))
    (hw : 8 * sizeOfPart j ≤ sizeOfPart i)
    (hb : inBand (dirOf i) (g.labOf i) (g.labOf j) (sizeOfPart i)) : g.covered i j := by
  have hk : j.1 + 3 ≤ i.1 := level_le (by rw [scale_step]; exact hw)
  rcases v.class_diff (k := i.1) (g.mem_pieces.mp hi).2
      (g.mem_pool.mp (g.mem_pieces.mp hj).2) h hb with hm|hp|hm
  · have hn : g.close i.1 i.2.1 j.2.1 := toward_close (band_towards hb)
    exact .inl ⟨(Nat.le_add_right j.1 3).trans hk,⟨hn.2,hn.1⟩,hm⟩
  · exact .inr (.inr (.inl ⟨hk,hp⟩))
  · exact .inr (.inr (.inr ⟨hk,hm⟩))

private theorem cover_pair (v : g.Valid) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces)
    (h : ¬Disjoint (Set.Icc i.2.1.1 i.2.1.2) (Set.Icc j.2.1.1 j.2.1.2))
    (hf : g.fits i j) : g.covered i j ∨ g.covered j i := by
  obtain ⟨hs,_,he|hl|hr⟩ := hf
  · obtain ⟨hw,hx,hy⟩ := he
    have eq : i.1 = j.1 := le_antisymm (level_le hw.le) (level_le hw.ge)
    have hc : g.close i.1 i.2.1 j.2.1 := ⟨hx,hy⟩
    rcases v.class_equal (g.mem_pieces.mp hi).2 (g.mem_pieces.mp hj).2 h hs hc with hm|hm|ha|ha
    · exact .inl (.inl ⟨eq.ge,⟨hc.2,hc.1⟩,hm⟩)
    · exact .inr (.inl ⟨eq.le,eq ▸ hc,hm⟩)
    · exact .inl (.inr (.inl ⟨eq,eq ▸ ha⟩))
    · exact .inr (.inr (.inl ⟨eq.symm,ha⟩))
  · exact .inl (cover_diff v hi hj h hl.1 hl.2)
  · exact .inr (cover_diff v hj hi (fun hd => h hd.symm) hr.1 hr.2)

private theorem fees_nn (h : g.Assigned a) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces) :
    0 ≤ g.cornerFee a i j ∧ 0 ≤ g.sameFee a i j ∧ ∀ d, 0 ≤ g.deepFee a d i j := by
  have hn := mul_nonneg (wt_nn h hi) (wt_nn h hj)
  refine ⟨?_,?_,fun d => ?_⟩
  · unfold cornerFee
    split
    · exact div_nonneg hn (width_pos _).le
    · exact le_rfl
  · unfold sameFee
    split
    · exact div_nonneg hn (width_pos _).le
    · exact le_rfl
  · unfold deepFee
    split
    · exact div_nonneg hn (width_pos _).le
    · exact le_rfl

theorem fee_nn (h : g.Assigned a) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces) :
    0 ≤ g.fee a i j := by
  obtain ⟨hc,hs,hd⟩ := fees_nn h hi hj
  exact add_nonneg (add_nonneg hc hs) (add_nonneg (hd true) (hd false))

private theorem pay_covered (h : g.Assigned a) (hi : i ∈ g.pieces) (hj : j ∈ g.pieces)
    (hc : g.covered i j) :
    wt a i * wt a j / (max (sizeOfPart i) (sizeOfPart j) : ℕ) ≤ g.fee a i j := by
  have hn := mul_nonneg (wt_nn h hi) (wt_nn h hj)
  have li : wt a i * wt a j / (max (sizeOfPart i) (sizeOfPart j) : ℕ) ≤
      wt a i * wt a j / width i.1 :=
    div_le_div_of_nonneg_left hn (width_pos _) (Nat.cast_le.mpr (le_max_left _ _))
  have lj : wt a i * wt a j / (max (sizeOfPart i) (sizeOfPart j) : ℕ) ≤
      wt a i * wt a j / width j.1 :=
    div_le_div_of_nonneg_left hn (width_pos _) (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨hnc,hns,hnd⟩ := fees_nn h hi hj
  have left := add_nonneg hnc hns
  have right := add_nonneg (hnd true) (hnd false)
  unfold fee
  rcases hc with hm|hs|hd|hd
  · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hns) right
    rw [cornerFee,if_pos hm]
    exact li
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hnc ?_) right
    rw [sameFee,if_pos hs]
    exact lj
  · refine le_add_of_nonneg_of_le left (le_add_of_le_of_nonneg ?_ (hnd false))
    rw [deepFee,if_pos hd]
    exact li
  · refine le_add_of_nonneg_of_le left (le_add_of_nonneg_of_le (hnd true) ?_)
    rw [deepFee,if_pos hd]
    exact li

theorem charge_le {g : Scene} {a : Plan} (v : g.Valid) (h : g.Assigned a)
    {i j : Chunk} (hi : i ∈ g.pieces) (hj : j ∈ g.pieces) :
    g.charge a i j ≤ g.fee a i j + g.fee a j i := by
  unfold charge pairCharge
  split
  · next hp =>
    rcases cover_pair v hi hj hp.1 hp.2 with hf|hf
    · exact le_add_of_le_of_nonneg (pay_covered h hi hj hf) (fee_nn h hj hi)
    · rw [mul_comm (wt a i),max_comm]
      exact le_add_of_nonneg_of_le (fee_nn h hi hj) (pay_covered h hj hi hf)
  · exact add_nonneg (fee_nn h hi hj) (fee_nn h hj hi)

end G76.MS.Scene

namespace G76.MS.Scene
open scoped Classical
noncomputable section

variable {g : Scene} {a : Plan}

theorem rect_mem {i : Chunk} (hi : i ∈ g.pieces) : boxOf i ∈ g.F :=
  g.mem_pool.mp (g.mem_pieces.mp hi).2

theorem wt_fiber (h : g.Assigned a) (R : Rect) (hr : R ∈ g.F) :
    fiberMass g.pieces boxOf (wt a) R = 1 := by
  have he := LevelSum.mass_on h {R} (Finset.singleton_subset_iff.mpr hr)
  unfold fiberMass
  rw [Finset.sum_filter]
  rw [Finset.card_singleton,Nat.cast_one] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.2.1 = R <;> simp [boxOf,h]

theorem wt_sum (h : g.Assigned a) : (∑ i ∈ g.pieces, wt a i) = (g.F.card : ℝ) := by
  refine Eq.trans ?_ (LevelSum.mass_on h g.F (Finset.Subset.refl _))
  exact Finset.sum_congr rfl (fun _ hi => (if_pos (rect_mem hi)).symm)

theorem fee_total (v : g.Valid) (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) ≤ 504 * (g.F.card : ℝ) := by
  have h₁ := corner_total h v.marked_count
  have h₂ := same_total h
  have h₃ := deep_total h
  rw [wt_sum h] at h₁ h₂ h₃
  simp only [fee,Finset.sum_add_distrib] at h₃ ⊢
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

/-- Both orientations together cover the full ordered sum, including all
contributions from a rectangle to itself. -/
theorem charge_total (v : g.Valid) (h : g.Assigned a) :
    (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.charge a i j) ≤ 1008 * (g.F.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ g.pieces, ∑ j ∈ g.pieces, (g.fee a i j + g.fee a j i) :=
      Finset.sum_le_sum (fun _ hi => Finset.sum_le_sum (fun _ hj => charge_le v h hi hj))
    _ = (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) +
        (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) := by
      simp only [Finset.sum_add_distrib]
      exact congrArg (fun r => (∑ i ∈ g.pieces, ∑ j ∈ g.pieces, g.fee a i j) + r)
        Finset.sum_comm
    _ ≤ _ := by linarith [fee_total v h]

theorem gap {i j : Chunk} (hr : resOf i = resOf j) :
    sizeOfPart i = sizeOfPart j ∨ 8*sizeOfPart j ≤ sizeOfPart i ∨
      8*sizeOfPart i ≤ sizeOfPart j := by
  unfold resOf at hr
  unfold sizeOfPart
  rw [← scale_step,← scale_step]
  have hm : Monotone scale := fun _ _ huv => Nat.pow_le_pow_right (by decide : 0 < 2) huv
  rcases (show i.1 = j.1 ∨ j.1+3 ≤ i.1 ∨ i.1+3 ≤ j.1 by omega) with he|hl|hr
  · exact .inl (congrArg scale he)
  · exact .inr (.inl (hm hl))
  · exact .inr (.inr (hm hr))

end
end G76.MS.Scene

namespace G76.MS
open scoped Classical

namespace Reindex

variable {ι : Type} (P : Finset ι)

/-- Only the elements of P need distinct codes. -/
noncomputable def code (i : ι) : ℕ :=
  if h : i ∈ P then (Fintype.equivFin ↥P ⟨i,h⟩).val else 0

theorem inject : Set.InjOn (code P) (P : Set ι) := by
  intro i hi j hj he
  have hi' : i ∈ P := hi
  have hj' : j ∈ P := hj
  simp only [code,dif_pos hi',dif_pos hj'] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥P).injective (Fin.ext he))

/-- Outside the range, use a default in the target type. This works even
for an empty index type. -/
noncomputable def copy {α : Type} [Inhabited α] (f : ι → α) (n : ℕ) : α :=
  if h : n < Fintype.card ↥P then f ((Fintype.equivFin ↥P).symm ⟨n,h⟩).val else default

theorem recover {α : Type} [Inhabited α] (f : ι → α) {i : ι} (hi : i ∈ P) :
    copy P f (code P i) = f i := by
  rw [code,dif_pos hi,copy,dif_pos ((Fintype.equivFin ↥P) ⟨i,hi⟩).isLt]
  simp

theorem transfer {α : Type} [Inhabited α] (f : ι → α) (p : α → Prop)
    (h : ∀ i ∈ P, p (f i)) : ∀ n ∈ P.image (code P), p (copy P f n) := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
  rw [recover P f hi]
  exact h i hi

end Reindex

open Reindex in
theorem number_parts {ι : Type} (P : Finset ι) (r : ι → Rect) (W : ι → ℕ)
    (a : ι → ℝ) (e : ι → Bool) (j l : ι → ℕ) (F : Finset Rect) (D : ℕ)
    (hr : ∀ i ∈ P, r i ∈ F) (hw : ∀ i ∈ P, 0 < W i)
    (hfit : ∀ i ∈ P, 4 * W i ≤ D) (ha : ∀ i ∈ P, 0 ≤ a i)
    (hj : ∀ i ∈ P, j i < 3) (hl : ∀ i ∈ P, l i < D)
    (hm : ∀ R ∈ F, fiberMass P r a R = 1)
    (hgap : ∀ i ∈ P, ∀ k ∈ P, j i = j k → W i = W k ∨ 8*W k ≤ W i ∨ 8*W i ≤ W k)
    (hc : (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a (compatible e j l W) i k) ≤ 1009 * F.card) :
    ∃ (P : Finset ℕ) (r : ℕ → Rect) (W : ℕ → ℕ) (a : ℕ → ℝ)
      (e : ℕ → Bool) (j l : ℕ → ℕ),
      (∀ i ∈ P, r i ∈ F) ∧ (∀ i ∈ P, 0 < W i) ∧
      (∀ i ∈ P, 4 * W i ≤ D) ∧ (∀ i ∈ P, 0 ≤ a i) ∧
      (∀ i ∈ P, j i < 3) ∧ (∀ i ∈ P, l i < D) ∧
      (∀ R ∈ F, fiberMass P r a R = 1) ∧
      (∀ i ∈ P, ∀ k ∈ P, j i = j k → W i = W k ∨ 8*W k ≤ W i ∨ 8*W i ≤ W k) ∧
      (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a (compatible e j l W) i k) ≤ 1009 * F.card := by
  refine ⟨P.image (code P),copy P r,copy P W,copy P a,copy P e,copy P j,copy P l,
    transfer P r (· ∈ F) hr,transfer P W (0 < ·) hw,transfer P W (4 * · ≤ D) hfit,
    transfer P a (0 ≤ ·) ha,transfer P j (· < 3) hj,transfer P l (· < D) hl,?_,?_,?_⟩
  · intro R hR
    rw [← hm R hR,fiberMass,fiberMass,Finset.sum_filter,Finset.sum_filter,
      Finset.sum_image (inject P)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [recover P r hi,recover P a hi]
  · intro n hn m hm'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm'
    rw [recover P j hi,recover P j hk,recover P W hi,recover P W hk]
    exact hgap i hi k hk
  · refine le_trans (le_of_eq ?_) hc
    rw [Finset.sum_image (inject P)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_image (inject P)]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [pairCharge,compatible,recover P _ hi,recover P _ hk]
    split
    · next h => exact (if_pos h).symm
    · next h => exact (if_neg h).symm

end G76.MS
