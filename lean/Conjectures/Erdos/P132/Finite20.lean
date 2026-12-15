import Mathlib
import Conjectures.Erdos.P132.Finite19
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
variable {R M H i' j' : ℝ}
variable {U V : Pt → ℝ}

section
namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma leaf_unique (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ flatLeaf X D s a b c d) :
    x = y :=
  F.identify (quad_X (flatLeaf_sub hx)) (quad_X (flatLeaf_sub hy))
    (cell_high (F.leaf_box hx) (F.leaf_box hy) (by norm_num [cellHigh,max_def]))

lemma leaf_opp (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ flatLeaf X D s c d a b) : False := by
  have k := flip_cell (F.flip.leaf_box hy)
  exact F.no_pair (quad_X (flatLeaf_sub hx)) (quad_X (flatLeaf_sub hy))
    (cell_low (F.leaf_box hx) k (by norm_num [cellLow,max_def]))
    (cell_high (F.leaf_box hx) k (by norm_num [cellHigh,max_def]))

lemma leaf_low (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ X)
    (hyb : dist y b = D) (hyd : dist y d = D) : False := by
  have k := F.low_box hy hyb hyd
  exact F.no_pair (quad_X (flatLeaf_sub hx)) hy
    (cell_low (F.leaf_box hx) k (by norm_num [cellLow,max_def]))
    (cell_high (F.leaf_box hx) k (by norm_num [cellHigh,max_def]))

lemma leaf_s (hx : x ∈ flatLeaf X D s a b c d) (hy : y ∈ quadNew X D a b c d) :
    dist x y ≠ s := by
  rcases F.classify hy with h|h|h
  · rw [F.leaf_unique hx h,dist_self]
    exact F.positive.ne
  · exact (F.leaf_opp hx h).elim
  have k := F.leaf_box hx
  rcases F.joined_cases h with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (F.leaf_low hx (quad_X hy) i j).elim
  · exact (F.far_short (cell_high k (F.top_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne
  · exact (F.far_short (cell_high k (F.tall_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne
  exact (F.far_long (cell_low k (flip_cell (F.flip.tall_box (quad_X hy) i j))
    (by norm_num [cellLow,max_def]))).ne'

lemma extras_zero : distMult (quadNew X D a b c d) s = 0 := by
  apply empty_mult F.positive
  intro x hx y hy
  rcases F.classify hx with h|h|h
  · exact F.leaf_s h hy
  · exact F.flip.leaf_s h (quad_rev hy)
  rcases F.classify hy with k|k|k
  · exact fun hh => F.leaf_s k hx ((dist_comm _ _).trans hh)
  · exact fun hh => F.flip.leaf_s k (quad_rev hx) ((dist_comm _ _).trans hh)
  rw [card_le_one.mp F.joins x h y k,dist_self]
  exact F.positive.ne

lemma joined_b (hx : x ∈ flatJoin X D a b c d) : dist x b ≠ s := by
  have h := quad_X (heavy_sub hx)
  rcases F.joined_cases hx with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact i.trans_ne F.gap.ne'
  · exact (F.far_short (cell_high (F.top_box h i j) F.b_box
      (by norm_num [cellHigh,max_def]))).ne
  · exact (F.far_short (cell_high (F.tall_box h i j) F.b_box
      (by norm_num [cellHigh,max_def]))).ne
  exact j.trans_ne F.gap.ne'

lemma if_b (hx : x ∈ quadNew X D a b c d) (h : dist x b = s) :
    x ∈ flatLeaf X D s c d a b := by
  rcases F.classify hx with k|k|k
  · exact ((F.far_short (cell_high (F.leaf_box k) F.b_box
      (by norm_num [cellHigh,max_def]))).ne h).elim
  · exact k
  exact (F.joined_b k h).elim

end FlatPlane
end

section
namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma extra_link (ho : o ∈ links (quadNew X D a b c d) (quadPts a b c d) s) :
    (o.2 = b ∧ o.1 ∈ flatLeaf X D s c d a b) ∨
    (o.2 = d ∧ o.1 ∈ flatLeaf X D s a b c d) := by
  obtain ⟨hx,hy,h⟩ := mem_links.mp ho
  simp only [quadPts,mem_insert,mem_singleton] at hy
  rcases hy with k|k|k|k <;> rw [k] at h
  · exact (F.exclude_a hx h).elim
  · exact .inl ⟨k,F.if_b hx h⟩
  · exact (F.flip.exclude_a (quad_rev hx) h).elim
  exact .inr ⟨k,F.flip.if_b (quad_rev hx) h⟩

lemma pin_count : distMult (active X D) s = 3 +
    (links (quadNew X D a b c d) (quadPts a b c d) s).card := by
  rw [links_card,between_comm,split_mult F.base_sub F.positive,F.base_s]
  change 3+distMult (quadNew X D a b c d) s + _ = _
  rw [F.extras_zero,add_zero]
  rfl

lemma pin_limit : distMult (active X D) s ≤ 4 := by
  have h : (links (quadNew X D a b c d) (quadPts a b c d) s).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rcases F.extra_link hx with ⟨i,h⟩|⟨i,h⟩ <;> rcases F.extra_link hy with ⟨j,k⟩|⟨j,k⟩
    · exact Prod.ext (F.flip.leaf_unique h k) (i.trans j.symm)
    · exact (F.leaf_opp k h).elim
    · exact (F.leaf_opp h k).elim
    exact Prod.ext (F.leaf_unique h k) (i.trans j.symm)
  rw [F.pin_count];omega

lemma pin_extra (h : 3 < distMult (active X D) s) :
    (flatLeaf X D s a b c d).Nonempty ∨ (flatLeaf X D s c d a b).Nonempty := by
  rw [F.pin_count] at h
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (links (quadNew X D a b c d) (quadPts a b c d) s).card by omega)
  rcases F.extra_link ho with ⟨_,k⟩|⟨_,k⟩
  · exact .inr ⟨_,k⟩
  exact .inl ⟨_,k⟩

lemma core_block (h : coreCell (U x) (V x)) (hy : y ∈ quadNew X D a b c d) :
    dist x y < s := by
  rcases F.classify hy with k|k|k
  · exact F.far_short (cell_high h (F.leaf_box k) (by norm_num [cellHigh,max_def]))
  · exact F.far_short (cell_high h (flip_cell (F.flip.leaf_box k)) (by norm_num [cellHigh,max_def]))
  rcases F.joined_cases k with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact F.far_short (cell_high h (F.low_box (quad_X hy) i j) (by norm_num [cellHigh,max_def]))
  · exact F.far_short (cell_high h (F.top_box (quad_X hy) i j) (by norm_num [cellHigh,max_def]))
  · exact F.far_short (cell_high h (F.tall_box (quad_X hy) i j) (by norm_num [cellHigh,max_def]))
  exact F.far_short (cell_high h (flip_cell (F.flip.tall_box (quad_X hy) i j))
    (by norm_num [cellHigh,max_def]))

lemma has_support (hx : x ∈ rim X D s) :
    dist x a = s ∨ dist x c = s ∨ dist x b = s ∨ dist x d = s := by
  by_contra! h
  have hh := F.small_support (by linarith only [F.small_s,F.pos]) hx
  obtain ⟨y,hy,hxy⟩ := hh
  have h₀ (z : Pt) (hz : z ∈ X) (h : dist x z ≠ s) : dist x z ≤ t :=
    F.cap_t (rim_subset hx) hz ((F.rest_limit (rim_sub hx) hz).lt_of_ne h)
  have k := F.shape.core (F.short_of (F.distA _) (h₀ a F.ha h.1))
    (F.short_of (F.distC _) (h₀ c F.hc h.2.1)) (F.short_of (F.distD _) (h₀ d F.hd h.2.2.2))
    (F.short_of (F.distB _) (h₀ b F.hb h.2.2.1))
  refine (F.core_block k (mem_sdiff.mpr ⟨hy,?_⟩)).ne hxy
  simp only [quadPts,mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl) <;> tauto

end FlatPlane
end

section
def flatSide (X : Finset Pt) (D s : ℝ) (a c d : Pt) :=
  (rim X D s).filter fun x => dist x a = s ∧ dist x c ≠ s ∧ dist x d ≠ s

def flatDual (X : Finset Pt) (D s : ℝ) (a c : Pt) :=
  (rim X D s).filter fun x => dist x a = s ∧ dist x c = s

lemma flatSide_sub : flatSide X D s a c d ⊆ rim X D s := filter_subset _ _
lemma flatDual_sub : flatDual X D s a c ⊆ rim X D s := filter_subset _ _

lemma Top.flatDual_unique (G : Top X D s) (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b) :
    (flatDual X D s a b).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hxa,hxb⟩ := mem_filter.mp hx
  obtain ⟨hy,hya,hyb⟩ := mem_filter.mp hy
  exact G.long_unique G.strong_ratio ha hb (rim_subset hx) (rim_subset hy) hn hxa hxb hya hyb

lemma Third.rim_cap (G : Third X D s t) (hx : x ∈ rim X D s) (hy : y ∈ X)
    (hne : dist x y ≠ s) : dist x y ≤ t :=
  G.cap_t (rim_subset hx) hy ((G.rest_limit (rim_sub hx) hy).lt_of_ne hne)

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma rim_cap_t (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) : dist x y ≤ t :=
  F.rim_cap hx (rim_subset hy)
    (F.no_small_inner (by linarith only [F.small_s,F.pos]) (rim_sub hx) (rim_sub hy))

lemma at_b (hx : x ∈ rim X D s) (hb : dist x b = s) : dist x c = s ∨ dist x d = s := by
  by_contra! h
  exact F.shape.exclude_right (F.short_of (F.distC _) (F.rim_cap hx F.hc h.1))
    (F.short_of (F.distD _) (F.rim_cap hx F.hd h.2)) (F.mid_of (F.distB _) hb)

lemma side_box (hx : x ∈ flatSide X D s a c d) : sideCell (U x) (V x) := by
  obtain ⟨hx,ha,hc,hd⟩ := mem_filter.mp hx
  exact F.shape.narrow (F.mid_of (F.distA _) ha)
    (F.short_of (F.distC _) (F.rim_cap hx F.hc hc))
    (F.short_of (F.distD _) (F.rim_cap hx F.hd hd))

lemma side_one : (flatSide X D s a c d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact F.identify (rim_subset (flatSide_sub hx)) (rim_subset (flatSide_sub hy))
    (cell_high (F.side_box hx) (F.side_box hy) (by norm_num [cellHigh,max_def]))

lemma rim_regions : rim X D s ⊆ flatSide X D s a c d ∪ flatSide X D s c a b ∪
    ((flatDual X D s a c ∪ flatDual X D s b d) ∪ (flatDual X D s a d ∪ flatDual X D s c b)) := by
  intro x hx
  have h := F.has_support hx
  have k := F.at_b hx
  have m := F.flip.at_b hx
  simp only [flatSide,flatDual,mem_filter,mem_union,hx,true_and]
  by_cases ha : dist x a = s
  · by_cases hc : dist x c = s
    · exact .inr (.inl (.inl ⟨ha,hc⟩))
    by_cases hd : dist x d = s
    · exact .inr (.inr (.inl ⟨ha,hd⟩))
    exact .inl (.inl ⟨ha,hc,hd⟩)
  by_cases hc : dist x c = s
  · by_cases hb : dist x b = s
    · exact .inr (.inr (.inr ⟨hc,hb⟩))
    exact .inl (.inr ⟨hc,ha,hb⟩)
  right;left;right
  rcases (h.resolve_left ha).resolve_left hc with hb|hd
  · exact ⟨hb,(k hb).resolve_left hc⟩
  exact ⟨(m hd).resolve_left ha,hd⟩

lemma ac_height (hx : x ∈ flatDual X D s a c) : 0.65 ≤ V x := by
  obtain ⟨hx,ha,hc⟩ := mem_filter.mp hx
  exact F.shape.ac_height (F.mid_of (F.distA _) ha) (F.mid_of (F.distC _) hc)
    (F.wide_of (F.distD _) (rim_subset hx) F.hd)

lemma bd_height (hx : x ∈ flatDual X D s b d) : U x = 0 ∧ 0 < V x ∧ V x ≤ 0.06 := by
  obtain ⟨hx,hb,hd⟩ := mem_filter.mp hx
  exact F.shape.bd_height (F.mid_of (F.distB _) hb) (F.mid_of (F.distD _) hd)
    (F.wide_of (F.distA _) (rim_subset hx) F.ha)

lemma ad_width (hx : x ∈ flatDual X D s a d) : 0.3 ≤ U x := by
  obtain ⟨hx,ha,hd⟩ := mem_filter.mp hx
  have h := sq_cap (F.rest_limit (rim_sub hx) F.hc)
  rw [← F.distC,← F.size_s,mul_pow] at h
  exact F.shape.ad_width (F.mid_of (F.distA _) ha) (F.mid_of (F.distD _) hd)
    (le_of_mul_le_mul_right h (sq_pos_of_pos F.pos))

lemma vertical (hx : x ∈ flatDual X D s a c) (hy : y ∈ flatDual X D s b d) : False := by
  have h := F.short_of (F.distance _ _) (F.rim_cap_t (flatDual_sub hx) (flatDual_sub hy))
  unfold sqDiff at h
  linarith only [h,sq_nonneg (U x-U y),F.ac_height hx,(F.bd_height hy).2.2,
    sq_nonneg (V x-V y-0.59)]

lemma horizontal (hx : x ∈ flatDual X D s a d) (hy : y ∈ flatDual X D s c b) : False := by
  have h := F.short_of (F.distance _ _) (F.rim_cap_t (flatDual_sub hx) (flatDual_sub hy))
  unfold sqDiff at h
  linarith only [h,sq_nonneg (V x-V y),F.ad_width hx,F.flip.ad_width hy,
    sq_nonneg (U x-U y-0.6)]

lemma dual_limit : ((flatDual X D s a c ∪ flatDual X D s b d) ∪
    (flatDual X D s a d ∪ flatDual X D s c b)).card ≤ 2 := by
  have h : ∀ {A B : Finset Pt}, A.card ≤ 1 → B.card ≤ 1 →
      (∀ ⦃x y⦄, x ∈ A → y ∈ B → False) → (A ∪ B).card ≤ 1 := by
    intro A B ha hb hk
    apply card_le_one.mpr
    intro x hx y hy
    rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with k|k
    · exact card_le_one.mp ha _ l _ k
    · exact (hk l k).elim
    · exact (hk k l).elim
    exact card_le_one.mp hb _ l _ k
  exact (card_union_le _ _).trans (Nat.add_le_add
    (h (F.flatDual_unique F.ha F.hc F.ac) (F.flatDual_unique F.hb F.hd F.bd) (fun _ _ => F.vertical))
    (h (F.flatDual_unique F.ha F.hd F.ad) (F.flatDual_unique F.hc F.hb F.bc.symm) (fun _ _ => F.horizontal)))

lemma four_rim : (rim X D s).card ≤ 4 :=
  (card_le_card F.rim_regions).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add F.side_one F.flip.side_one)) F.dual_limit))

end FlatPlane
end

section
def lowPin (X : Finset Pt) (D : ℝ) (b d : Pt) :=
  ∃ y ∈ X, dist y b = D ∧ dist y d = D

lemma lowPin.flip (h : lowPin X D b d) : lowPin X D d b := by
  obtain ⟨y,hy,hb,hd⟩ := h
  exact ⟨y,hy,hd,hb⟩

lemma FlatShape.narrow_left (G : FlatShape R M H)
    (ha : flatA R i' j' = R^2)
    (hk : 0.45 ≤ j') : i' ≤ R-0.52 := by
  unfold flatA at ha
  by_contra! he
  have hi : 1.5*R-0.52 ≤ i'+R/2 := by linarith only [he]
  linarith only [ha,(sq_le_sq₀ (by linarith only [G.lower])
      (by linarith only [hi,G.lower])).mpr hi,(sq_le_sq₀ (by norm_num)
      (by linarith only [hk])).mpr hk,sq_nonneg (R-0.7512),G.lower]

namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma side_new (hx : x ∈ flatSide X D s a c d) (hy : y ∈ quadNew X D a b c d)
    (hxy : dist x y = s) : lowPin X D b d := by
  have p := F.side_box hx
  have h := F.mid_of (F.distance x y) hxy
  have hi := F.mid_of (F.distA x) (mem_filter.mp hx).2.1
  rcases F.classify hy with k|k|k
  · exact ((F.far_short (cell_high p (F.leaf_box k) (by norm_num [cellHigh,max_def]))).ne hxy).elim
  · obtain ⟨⟨i,j⟩,u,v⟩ := F.flip.leaf_box k
    obtain ⟨⟨hi',_⟩,hj,hj'⟩ := p
    have hm : U x-U y ≤ R-0.03 := by
      linarith only [F.shape.narrow_left hi hj,j]
    have hv : (V x-V y)^2 ≤ 0.13^2 := by
      linarith only [mul_nonneg (show 0 ≤ 0.13-(V x-V y) by linarith only [u,hj'])
        (show 0 ≤ 0.13+(V x-V y) by linarith only [v,hj])]
    unfold sqDiff at h
    linarith only [h,hv,(sq_le_sq₀ (by linarith only [hi',i])
      (by linarith only [F.shape.lower])).mpr hm,F.shape.lower]
  rcases F.joined_cases k with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact ⟨y,quad_X hy,i,j⟩
  · exact ((F.far_short (cell_high p (F.top_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne hxy).elim
  · exact ((F.far_short (cell_high p (F.tall_box (quad_X hy) i j)
      (by norm_num [cellHigh,max_def]))).ne hxy).elim
  have q := F.flip.tall_box (quad_X hy) i j
  obtain ⟨hx',_,hc,hd⟩ := mem_filter.mp hx
  have hh := F.shape.no_tall hi (F.short_of (F.distC _) (F.rim_cap hx' F.hc hc))
    (F.short_of (F.distD _) (F.rim_cap hx' F.hd hd)) q.1.1 q.2.2
  rw [neg_neg] at hh
  exact (hh.ne' h).elim

lemma side_heavy (hx : x ∈ flatSide X D s a c d)
    (h : 2 ≤ (shell (active X D) x s).card) : lowPin X D b d := by
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ shell (active X D) x s, y ≠ a := by
    by_contra! hh
    have : (shell (active X D) x s).card ≤ 1 := card_le_one.mpr
      (fun u hu v hv => (hh u hu).trans (hh v hv).symm)
    omega
  obtain ⟨hy,hxy⟩ := mem_shell.mp hy
  refine F.side_new hx (mem_sdiff.mpr ⟨hy,?_⟩) hxy
  obtain ⟨hx,ha,hc,hd⟩ := mem_filter.mp hx
  simp only [quadPts,mem_insert,mem_singleton]
  rintro (k|rfl|rfl|rfl)
  · exact hne k
  · exact F.no_both (rim_sub hx) F.ha F.hb F.ab ha hxy
  · exact hc hxy
  exact hd hxy

lemma empty_side (h : (flatLeaf X D s a b c d).Nonempty) :
    (flatSide X D s c a b).card = 0 := by
  obtain ⟨y,hy⟩ := h
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have k : ¬ lowPin X D b d := by
    rintro ⟨z,hz,hzb,hzd⟩
    exact F.leaf_low hy hz hzb hzd
  have hn : dist x y ≠ s := fun e => k (F.flip.side_new hx (quad_rev (flatLeaf_sub hy)) e).flip
  have ht := F.rim_cap (flatSide_sub hx) (quad_X (flatLeaf_sub hy)) hn
  exact (cell_low (flip_cell (F.flip.side_box hx)) (F.leaf_box hy)
    (show 0.58^2 < _ by norm_num [cellLow,max_def])).not_ge (F.short_of (F.distance _ _) ht)

end FlatPlane
end

section
namespace FlatPlane
variable (F : FlatPlane X D s t a b c d R M H U V)
include F

lemma needed :
    X.card+1 ≤ distMult (active X D) s + (rim X D s).card +
      (heavy (rim X D s) (active X D) s).card := by
  have h := F.many
  rw [F.split_s,F.small_rest (by linarith only [F.small_s,F.pos]),
    show centers X D s = linked (active X D) (rim X D s) s from rfl,
    ← between_restrict,between_comm] at h
  have := two_between (W:=rim X D s) (fun _ hx => F.rest_two (rim_sub hx))
  omega

lemma ledges : (rim X D s).card ≤
    (flatSide X D s a c d).card + (flatSide X D s c a b).card + 2 :=
  (card_le_card F.rim_regions).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) F.dual_limit))

lemma low : lowPin X D b d := by
  by_contra hn
  have k : heavy (rim X D s) (active X D) s ⊆
      (flatDual X D s a c ∪ flatDual X D s b d) ∪ (flatDual X D s a d ∪ flatDual X D s c b) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_heavy.mp hx
    refine (mem_union.mp (F.rim_regions hx)).resolve_left ?_
    intro h'
    rcases mem_union.mp h' with k|k
    · exact hn (F.side_heavy k h)
    exact hn (F.flip.side_heavy k h).flip
  have := (card_le_card k).trans F.dual_limit
  have := F.needed
  have := F.nine
  have := F.four_rim
  have := F.pin_limit
  have := F.ledges
  rcases F.pin_extra (by omega) with h|h
  · have := F.empty_side h
    have := F.side_one
    omega
  have := F.flip.empty_side h
  have := F.flip.side_one
  omega

lemma pin_bound : distMult (active X D) s ≤ 3 := by
  obtain ⟨y,hy,hb,hd⟩ := F.low
  by_contra! h
  rcases F.pin_extra h with ⟨x,hx⟩|⟨x,hx⟩
  · exact F.leaf_low hx hy hb hd
  exact F.flip.leaf_low hx hy hd hb

lemma small_card : X.card ≤ 10 ∧ (rim X D s).card = 4 := by
  have := F.pin_bound
  have := F.needed
  have := F.nine
  have := F.four_rim
  have := card_le_card (show heavy (rim X D s) (active X D) s ⊆ rim X D s from heavy_sub)
  omega

lemma low_contact : (flatDual X D s b d).Nonempty := by
  obtain ⟨y,hy,hb,hd⟩ := F.low
  have ha : (flatDual X D s a c).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    have hs := F.rest_limit (rim_sub (flatDual_sub hx)) hy
    have k := sq_cap hs
    rw [← F.distance,← F.size_s,mul_pow] at k
    have h := le_of_mul_le_mul_right k (sq_pos_of_pos F.pos)
    unfold sqDiff at h
    linarith only [F.ac_height hx,(F.low_box hy hb hd).2.2,h,F.shape.R₂.2,
      sq_nonneg (U x-U y),sq_nonneg (V x-V y-0.84)]
  have k : (flatDual X D s a d ∪ flatDual X D s c b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hz with j|j
    · exact card_le_one.mp (F.flatDual_unique F.ha F.hd F.ad) x i z j
    · exact (F.horizontal i j).elim
    · exact (F.horizontal j i).elim
    exact card_le_one.mp (F.flatDual_unique F.hc F.hb F.bc.symm) x i z j
  have h := (card_le_card F.rim_regions).trans (card_union_le _ _)
  have := (card_union_le (flatSide X D s a c d) (flatSide X D s c a b)).trans
    (Nat.add_le_add F.side_one F.flip.side_one)
  have := card_union_le (flatDual X D s a c ∪ flatDual X D s b d)
    (flatDual X D s a d ∪ flatDual X D s c b)
  have := card_union_le (flatDual X D s a c) (flatDual X D s b d)
  have := F.small_card
  exact card_pos.mp (by omega)

end FlatPlane
end

section
lemma five_lengths {m : ℝ} (h₁ : m < l) (h₂ : l < r) (h₃ : r < s) (h₄ : s < D)
    (hm : m ∈ distSet X) (hl : l ∈ distSet X) (hr : r ∈ distSet X)
    (hs : s ∈ distSet X) (hd : D ∈ distSet X) : 5 ≤ (distSet X).card := by
  have h : ({m,l,r,s,D} : Finset ℝ) ⊆ distSet X :=
    insert_subset hm (insert_subset hl (insert_subset hr (insert_subset hs (singleton_subset_iff.mpr hd))))
  have k := card_le_card h
  simpa [h₁.ne,h₂.ne,h₃.ne,h₄.ne,(h₁.trans h₂).ne,((h₁.trans h₂).trans h₃).ne,
    (((h₁.trans h₂).trans h₃).trans h₄).ne,(h₂.trans h₃).ne,((h₂.trans h₃).trans h₄).ne,
    (h₃.trans h₄).ne] using k

theorem FlatPlane.impossible (F : FlatPlane X D s t a b c d R M H U V) : False := by
  obtain ⟨y,hy,hb,hd⟩ := F.low
  obtain ⟨x,hx⟩ := F.low_contact
  obtain ⟨h₀,h₁,h₂⟩ := F.bd_height hx
  obtain ⟨h₃,h₄,h₅⟩ := F.shape.lower_axis (F.far_of (F.distB _) hb) (F.far_of (F.distD _) hd)
    (F.wide_of (F.distA _) hy F.ha)
  have hh : sqDiff (U x) (V x) (U y) (V y) ≤ 0.08 := by
    rw [h₀,h₃]
    unfold sqDiff
    linarith only [(sq_le_sq₀ (by linarith only [h₁,h₅]) (by norm_num)).mpr
      (show V x-V y ≤ 0.28 by linarith only [h₂,h₄])]
  have hk : 0.08 < flatA R (U y) (V y) ∧ flatA R (U y) (V y) < 0.22 := by
    rw [h₃]
    unfold flatA
    have hv : (V y)^2 ≤ 0.22^2 := by
      linarith only [(sq_le_sq₀ (by linarith only [h₅]) (by norm_num)).mpr
        (show -V y ≤ 0.22 by linarith only [h₄])]
    constructor <;> linarith only [hv,F.shape.R₂.1,F.shape.R₂.2,sq_nonneg (V y)]
  have hj : 0.22 < sqDiff (U b) (V b) (U d) (V d) := by
    rw [F.ub,F.ud,F.vbH,F.vdH]
    unfold sqDiff
    linarith only [F.shape.lowM,sq_nonneg (M-0.2375)]
  have hi : dist x y < dist y a := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [← F.distance,← F.distA]
    exact mul_lt_mul_of_pos_right (hh.trans_lt hk.1) (sq_pos_of_pos F.pos)
  have ho : dist y a < dist b d := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [← F.distA,← F.distance]
    exact mul_lt_mul_of_pos_right (hk.2.trans hj) (sq_pos_of_pos F.pos)
  have hxy : x ≠ y := by rintro rfl;linarith only [h₁,h₅]
  have hya := dist_pos.mp (dist_nonneg.trans_lt hi)
  have hs : s ∈ distSet X := F.main ▸ realize F.ha F.hc F.ac
  have := five_lengths hi ho (F.short.trans_lt F.lt) F.gap
    (realize (rim_subset (flatDual_sub hx)) hy hxy) (realize hy F.ha hya)
    (realize F.hb F.hd F.bd) hs F.mem
  have := F.palette
  have := F.small_card
  omega

theorem HighThird.t_floor (G : HighThird X D s t) : 0.58*D < t := by
  by_contra! h
  obtain ⟨_,_,_,_,F⟩ := (show ShortThird X D s t from ⟨G,h⟩).form
  obtain ⟨_,_,_,_,_,H⟩ := F.plane
  exact H.impossible

theorem HighThird.weak_min (G : HighThird X D s t) (N : Minimal X l) :
    s^2-t^2 ≤ Real.sqrt 3*t*l+l^2 := by
  by_contra! h
  exact Pocket.impossible (X:=X) (D:=D) (s:=s) (t:=t) (l:=l) ⟨G,N,h,.inl G.t_floor.le⟩
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}

section
namespace Loose
variable (F : Loose X D s a b c d)
include F

lemma aV : a ∈ active X D := mem_pin F.ha F.hb F.ab

lemma bV : b ∈ active X D := mem_pin' F.ha F.hb F.ab

lemma cV : c ∈ active X D := mem_pin F.hc F.hd F.cd

lemma dV : d ∈ active X D := mem_pin' F.hc F.hd F.cd

lemma base_sub : quadPts a b c d ⊆ active X D :=
  insert_subset F.aV (insert_subset F.bV (insert_subset F.cV (singleton_subset_iff.mpr F.dV)))

lemma base_size : (quadPts a b c d).card = 4 := by
  have h₁ := ne_of_length F.ab F.pos
  have h₂ := ne_of_length F.cd F.pos
  simp [quadPts,h₁,h₂,F.ac,F.ad,F.bc,F.bd]

lemma all_four (h : (active X D).card ≤ 4) : active X D = quadPts a b c d :=
  (eq_of_subset_of_card_le F.base_sub (h.trans_eq F.base_size.symm)).symm

lemma base_mult (r : ℝ) (hr : 0 < r) :
    distMult (quadPts a b c d) r =
    (if D=r then 2 else 0) + (if dist a c=r then 1 else 0) +
      (if dist a d=r then 1 else 0) + (if dist b c=r then 1 else 0) +
      (if dist b d=r then 1 else 0) := by
  have hn : a ∉ ({b,c,d} : Finset Pt) := by simp [ne_of_length F.ab F.pos,F.ac,F.ad]
  have hm : b ∉ ({c,d} : Finset Pt) := by simp [F.bc,F.bd]
  have hk : c ∉ ({d} : Finset Pt) := by simp [ne_of_length F.cd F.pos]
  have h : distMult {d} r = 0 := empty_mult hr (by simp [hr.ne])
  unfold quadPts
  rw [mult_insert_sum hn hr,mult_insert_sum hm hr,mult_insert_sum hk hr,h]
  simp only [sum_insert hm,sum_insert hk,sum_singleton,F.ab,F.cd]
  by_cases he : D=r <;> simp only [he,↓reduceIte] <;> omega

lemma one_short :
    dist a c < s ∨ dist a d < s ∨ dist b c < s ∨ dist b d < s := by
  by_contra! h
  have he := rhombus (D:=s) (ne_of_length F.ab F.pos) (ne_of_length F.cd F.pos)
    (F.ac_le.antisymm h.1) (F.ad_le.antisymm h.2.1)
    (F.bc_le.antisymm h.2.2.1) (F.bd_le.antisymm h.2.2.2)
  rw [F.ab,F.cd] at he
  linarith only [he,F.strong_ratio]

lemma three_s (h : (active X D).card ≤ 4) : distMult (active X D) s ≤ 3 := by
  rw [F.all_four h,F.base_mult s F.positive,if_neg F.gap.ne']
  have he (r : ℝ) : (if r=s then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  have := he (dist a c)
  have := he (dist a d)
  have := he (dist b c)
  have := he (dist b d)
  rcases F.one_short with h|h|h|h <;> rw [if_neg h.ne] <;> omega

end Loose

lemma Top.four_dry (T : Top X D s) (hv : (active X D).card ≤ 4) (h : Dry X D s) :
    distMult (active X D) s = 3 ∧ (centers X D s).card = 4 ∧
    (rim X D s).card + 6 = X.card ∧ (corners X D s).card = 4 := by
  obtain ⟨a,b,c,d,L⟩ := T.loose
  have := L.three_s hv
  have := (card_le_card (show centers X D s ⊆ active X D from centers_sub)).trans hv
  have := T.nine
  have := T.no_inner_budget h
  have := T.rim_altman h
  have := T.smaller_card
  have := T.palette
  have hh := T.rim_degree h
  rw [between_comm] at hh
  have hcap (x) (hx : x ∈ rim X D s) : (shell (centers X D s) x s).card ≤ 2 :=
    (card_le_card (shell_mono centers_sub)).trans (T.rest_two (rim_sub hx))
  have hn : 11 ≤ X.card := by
    by_contra! hn
    have := T.four_colors
    have := bound_between hcap
    obtain ⟨_,H⟩ := T.third_top
    obtain ⟨_,Q⟩ := H.quartet (by omega)
    have hk := Q.few_contacts h (by omega)
    rw [between_comm] at hk
    omega
  have h' : betweenCount (rim X D s) (centers X D s) s ≤
      (rim X D s).card + (corners X D s).card := two_between hcap
  have := T.corner_count
  have := T.inner_six h (by omega)
  omega
end

section
structure TrioPins (X : Finset Pt) (D s : ℝ) (a b c d : Pt) : Prop extends Loose X D s a b c d where
  main : dist a c = s
  left : dist a d = s
  right : dist b c = s
  short : dist b d < s

lemma Loose.sorted (F : Loose X D s a b c d) :
    ∃ a b c d, Loose X D s a b c d ∧ dist b d < s := by
  rcases F.one_short with h|h|h|h
  · exact ⟨b,a,d,c,⟨F.toTop,⟨F.hb,F.ha,F.hd,F.hc,(dist_comm _ _).trans F.ab,
      (dist_comm _ _).trans F.cd,F.bd,F.bc,F.ad,F.ac⟩,F.bd_le,F.bc_le,F.ad_le,F.ac_le⟩,h⟩
  · exact ⟨b,a,c,d,⟨F.toTop,⟨F.hb,F.ha,F.hc,F.hd,(dist_comm _ _).trans F.ab,
      F.cd,F.bc,F.bd,F.ac,F.ad⟩,F.bc_le,F.bd_le,F.ac_le,F.ad_le⟩,h⟩
  · exact ⟨a,b,d,c,⟨F.toTop,⟨F.ha,F.hb,F.hd,F.hc,F.ab,
      (dist_comm _ _).trans F.cd,F.ad,F.ac,F.bd,F.bc⟩,F.ad_le,F.ac_le,F.bd_le,F.bc_le⟩,h⟩
  exact ⟨a,b,c,d,F,h⟩

lemma Top.trio (G : Top X D s) (h : (active X D).card ≤ 4) (k : Dry X D s) :
    ∃ a b c d, TrioPins X D s a b c d := by
  obtain ⟨_,_,_,_,L⟩ := G.loose
  obtain ⟨a,b,c,d,F,hbd⟩ := L.sorted
  have hm := (G.four_dry h k).1
  rw [F.all_four h,F.base_mult s F.positive,if_neg G.gap.ne',if_neg hbd.ne] at hm
  split_ifs at hm <;> first | omega | exact ⟨a,b,c,d,F,by assumption,by assumption,by assumption,hbd⟩

namespace TrioPins
variable (F : TrioPins X D s a b c d)
include F

lemma gap_pair : PairedGap D s a c b d :=
  ⟨F.positive,F.gap,F.ac,F.ab,F.cd,F.left,(dist_comm _ _).trans F.right,F.main.le,
    F.short.le⟩

lemma flip : TrioPins X D s c d a b :=
  ⟨⟨F.toTop,⟨F.hc,F.hd,F.ha,F.hb,F.cd,F.ab,F.ac.symm,F.bc.symm,F.ad.symm,F.bd.symm⟩,
    (dist_comm _ _).trans_le F.ac_le,(dist_comm _ _).trans_le F.bc_le,
    (dist_comm _ _).trans_le F.ad_le,(dist_comm _ _).trans_le F.bd_le⟩,
    (dist_comm _ _).trans F.main,(dist_comm _ _).trans F.right,(dist_comm _ _).trans F.left,
    (dist_comm _ _).trans_lt F.short⟩

lemma contacts (hv : (active X D).card ≤ 4) (hx : x ∈ corners X D s) :
    dist x a = s ∨ dist x b = s := by
  by_contra! h
  obtain ⟨u,hu,v,hv',hne⟩ := one_lt_card.mp (show 1 < (shell (centers X D s) x s).card
    from (mem_heavy.mp hx).2)
  have m (z) (hz : z ∈ shell (centers X D s) x s) : z = c ∨ z = d := by
    have hh := centers_sub (shell_sub hz)
    rw [F.all_four hv] at hh
    simp only [quadPts,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|k
    · exact (h.1 (mem_shell.mp hz).2).elim
    · exact (h.2 (mem_shell.mp hz).2).elim
    exact k
  have k := F.no_both (rim_sub (corner_sub hx)) F.hc F.hd F.cd
  have m₁ := (mem_shell.mp hu).2
  have m₂ := (mem_shell.mp hv').2
  rcases m _ hu with rfl|rfl <;> rcases m _ hv' with rfl|rfl <;> first
    | exact hne rfl
    | exact k m₁ m₂
    | exact k m₂ m₁

end TrioPins
end
end

section
variable {X C : Finset Pt} {D s t l r e : ℝ} {a b c d p q x y z u v : Pt}
variable {f : ℝ} {w i j k m : Pt}
variable {A B E : Finset Pt} {o : Pt × Pt}
open Real
variable {g H M K i' j' : ℝ} {U V : Pt → ℝ}

section
structure TrioShape (g H M K : ℝ) : Prop where
  root : g^2 = 3/4
  high : 0 ≤ H
  thin : 0 < M
  lower : M < 1/2
  expr : H^2+(1/2-M)^2=1
  comp : K^2+M^2=1
  gp : 0 ≤ g
  kp : 0 ≤ K

structure TrioPlane (X : Finset Pt) (D s : ℝ) (a b c d : Pt)
    (g H M K : ℝ) (U V : Pt → ℝ) : Prop extends TrioPins X D s a b c d where
  shape : TrioShape g H M K
  distance : ∀ x y, sqDiff (U x) (V x) (U y) (V y) * s^2 = dist x y^2
  ua : U a = -(1/2)
  uc : U c = 1/2
  ub : U b = M
  ud : U d = -M
  va0 : V a = 0
  vc0 : V c = 0
  vbH : V b = H
  vdH : V d = H

lemma TrioPins.plane (F : TrioPins X D s a b c d) :
    ∃ g H M K U V, TrioPlane X D s a b c d g H M K U V := by
  obtain ⟨T,ht⟩ := positive_axis F.ac b
  obtain ⟨hu,h₁,h₂,_,hu',h₃,_⟩ := F.gap_pair.coordinates T
  rw [F.main] at h₃
  have hp := F.positive
  have hm := div_pos hu hp
  have hn : T.u b/s < 1/2 := (div_lt_iff₀ hp).mpr (by linarith only [hu',F.short])
  refine ⟨√(3/4),T.v b/s,T.u b/s,√(1-(T.u b/s)^2),fun x => T.u x/s,fun x => T.v x/s,F,
    ⟨sq_sqrt (by norm_num),div_nonneg ht hp.le,hm,hn,?_,?_,sqrt_nonneg _,sqrt_nonneg _⟩,
    ?_,?_,?_,rfl,?_,?_,?_,rfl,?_⟩
  · field_simp
    linarith only [h₃]
  · rw [sq_sqrt (by nlinarith only [hm,hn])]
    ring
  · intro x y
    rw [T.metric]
    dsimp [sqDiff]
    field_simp
  · rw [T.left,F.main];field_simp
  · rw [T.right,F.main];field_simp
  · rw [h₁,neg_div]
  · rw [T.start,zero_div]
  · rw [T.finish,zero_div]
  · rw [h₂]

namespace TrioPlane
variable (F : TrioPlane X D s a b c d g H M K U V)
include F

lemma flip : TrioPlane X D s c d a b g H M K (fun x => -U x) V :=
  ⟨F.toTrioPins.flip,F.shape,fun x y => by rw [← F.distance];unfold sqDiff;ring,
    by rw [F.uc],by rw [F.ua,neg_neg],by rw [F.ud,neg_neg],by rw [F.ub],
    F.vc0,F.va0,F.vdH,F.vbH⟩

lemma distA (x : Pt) : flatA 1 (U x) (V x)*s^2 = dist x a^2 := by
  rw [← F.distance,F.ua,F.va0]; unfold sqDiff flatA;ring

lemma distC (x : Pt) : flatA 1 (-U x) (V x)*s^2 = dist x c^2 := by
  rw [← F.distance,F.uc,F.vc0]; unfold sqDiff flatA;ring

lemma distD (x : Pt) : flatD M H (U x) (V x)*s^2 = dist x d^2 := by
  rw [← F.distance,F.ud,F.vdH]; unfold sqDiff flatD;ring

lemma distB (x : Pt) : flatD M H (-U x) (V x)*s^2 = dist x b^2 := by
  rw [← F.distance,F.ub,F.vbH]; unfold sqDiff flatD;ring

lemma mid_of {k : ℝ} (h : k * s^2 = dist x y^2) (hk : dist x y = s) :
    k = 1 := by
  apply mul_right_cancel₀ (sq_pos_of_pos F.positive).ne'
  rw [h,hk,one_mul]

lemma near_of {k : ℝ} (h : k * s^2 = dist x y^2) (hx : x ∈ rim X D s) (hy : y ∈ X) :
    k ≤ 1 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos F.positive)
  rw [h,one_mul]
  exact sq_cap (F.rest_limit (rim_sub hx) hy)

end TrioPlane
end

section
namespace TrioShape
variable (F : TrioShape g H M K)
include F

lemma g_bounds : 0.86 < g ∧ g < 0.87 := by
  constructor <;> nlinarith only [F.root,F.gp]

lemma height : g < H ∧ H < 1 := by
  have h := F.thin
  have k := F.lower
  exact ⟨(sq_lt_sq₀ F.gp F.high).mp (by nlinarith only [F.root,F.expr,h,k]),
    (sq_lt_sq₀ F.high (by norm_num)).mp (by linarith only [F.expr,sq_pos_of_pos (sub_pos.mpr k)])⟩

lemma depth : g < K ∧ K < 1 := by
  have h := F.thin
  have k := F.lower
  exact ⟨(sq_lt_sq₀ F.gp F.kp).mp (by nlinarith only [F.root,F.comp,h,k]),
    (sq_lt_sq₀ F.kp (by norm_num)).mp (by linarith only [F.comp,sq_pos_of_pos h])⟩

lemma orth : 0 < g+K-H := by linarith only [F.g_bounds.1,F.height.2,F.depth.1]

lemma long : g+K-H < 2*g*H-1/2-M := by
  let i := g+2*(1-g)*M
  let j := 1-2*(1-g)*M
  have hi : g < i ∧ i < 1 := by
    unfold i
    constructor <;> nlinarith only [F.g_bounds.2,F.thin,F.lower]
  have hj : g < j := by unfold j; nlinarith only [F.g_bounds.2,F.lower]
  have ha : 0 < H^2-i^2 := by
    have hk := mul_pos (sub_pos.mpr (show g < 1 from by linarith only [F.g_bounds.2]))
      (mul_pos F.thin (sub_pos.mpr F.lower))
    unfold i
    linarith only [F.expr,F.root,hk,congrArg (fun v => v*M) F.root,
      congrArg (fun v => v*M^2) F.root]
  have hb : i < H := (sq_lt_sq₀ (F.gp.trans hi.1.le) F.high).mp (by linarith only [ha])
  have hh : H^2-i^2 = K^2-j^2 := by
    unfold i j
    linarith only [F.comp,F.expr,F.root,congrArg (fun v => v*M) F.root]
  have hkj : j < K := (sq_lt_sq₀ (F.gp.trans hj.le) F.kp).mp (by linarith only [ha,hh])
  have h₁ := mul_lt_mul_of_pos_right (show H+i < 2 by linarith only [F.height.2,hi.2])
    (sub_pos.mpr hb)
  have h₂ := mul_lt_mul_of_pos_right (show 1 < K+j by linarith only [F.depth.1,F.g_bounds.1,hj])
    (sub_pos.mpr hkj)
  have h₃ := mul_lt_mul_of_pos_right (show 2 < 1+2*g by linarith only [F.g_bounds.1]) (sub_pos.mpr hb)
  have h₄ : K-j < (1+2*g)*(H-i) := by linarith only [h₁,h₂,hh,h₃]
  unfold i j at h₄
  linarith only [h₄,F.root,congrArg (fun v => v*M) F.root]

end TrioShape
end

section
def trioX (g H M : ℝ) := g*H-1/4-M/2
def trioY (g H M : ℝ) := H/2-g/2+g*M

namespace TrioShape
variable (F : TrioShape g H M K)
include F

lemma posX : 0 < trioX g H M := by unfold trioX;linarith only [F.orth,F.long]

lemma nearer :
    (trioY g H M - (H-K))^2 < (trioY g H M - g)^2 := by
  have hn : 0 < 1-M := by linarith only [F.lower]
  have h : K < 2*g*(1-M) := by
    apply (sq_lt_sq₀ F.kp (mul_nonneg (by linarith only [F.gp]) hn.le)).mp
    rw [mul_pow,mul_pow,F.root]
    linarith only [F.comp,mul_pos hn (sub_pos.mpr F.lower)]
  unfold trioY
  linarith only [mul_pos F.orth (sub_pos.mpr h)]

lemma side : (trioX g H M)^2 + (trioY g H M - g)^2 < (g+K-H)^2 := by
  have hh : (trioX g H M)^2 + (trioY g H M - g)^2 = 2+1/2-M-2*g*H := by
    unfold trioX trioY
    linarith only [F.expr,F.root,congrArg (fun v => v*H^2) F.root,
      congrArg (fun v => v*M) F.root,congrArg (fun v => v*M^2) F.root]
  have h := mul_pos (sub_pos.mpr F.height.1) (show 0 < H+g-K by
    linarith only [F.height.1,F.g_bounds.1,F.depth.2])
  linarith only [F.comp,F.root,F.expr,hh,h]

lemma both (ha : flatA 1 i' j' = 1) (hd : flatD M H i' j' = 1)
    (hc : flatA 1 (-i') j' ≤ 1) : i' = trioX g H M ∧ j' = trioY g H M := by
  unfold flatA at ha hc
  unfold flatD at hd
  have hi : 0 ≤ i' := by linarith only [ha,hc]
  have he := equal_triangle_x (R:=1) (by norm_num) (x:=i'+1/2) (y:=j') (a:=1/2-M) (b:=H)
    (by linarith only [F.expr]) (by linarith only [ha]) (by linarith only [hd])
  have hx : 2*(i'+1/2)-(1/2-M) = 2*g*H := by
    apply (sq_eq_sq₀ (by linarith only [F.thin,hi]) (mul_nonneg (by linarith only [F.gp]) F.high)).mp
    rw [mul_pow,mul_pow,F.root]
    linarith only [he]
  refine ⟨by unfold trioX;linarith only [hx],?_⟩
  apply mul_left_cancel₀ (F.gp.trans_lt F.height.1).ne'
  unfold trioY
  linarith only [hx,congrArg (fun u => u*M) hx,ha,hd,F.expr]

end TrioShape
namespace TrioPlane
variable (F : TrioPlane X D s a b c d g H M K U V)
include F

lemma top_point (hx : x ∈ flatDual X D s a c) : U x = 0 ∧ V x = g := by
  obtain ⟨hw,ha,hc⟩ := mem_filter.mp hx
  have h₁ := F.mid_of (F.distA _) ha
  have h₂ := F.mid_of (F.distC _) hc
  have h₃ := F.near_of (F.distD _) hw F.hd
  unfold flatA at h₁ h₂
  unfold flatD at h₃
  have hu : U x = 0 := by linarith only [h₁,h₂]
  rw [hu] at h₁ h₃
  have k : 0 < H*V x := by linarith only [h₁,h₃,F.shape.expr,F.shape.thin]
  have hv := pos_of_mul_pos_right k F.shape.high
  exact ⟨hu,(sq_eq_sq₀ hv.le F.shape.gp).mp (by linarith only [h₁,F.shape.root])⟩

lemma bottom_point (hx : x ∈ flatDual X D s b d) : U x = 0 ∧ V x = H-K := by
  obtain ⟨hw,hb,hd⟩ := mem_filter.mp hx
  have h₁ := F.mid_of (F.distB _) hb
  have h₂ := F.mid_of (F.distD _) hd
  have h₃ := F.near_of (F.distA _) hw F.ha
  unfold flatD at h₁ h₂
  unfold flatA at h₃
  have hu : U x = 0 := by
    apply mul_left_cancel₀ F.shape.thin.ne'
    linarith only [h₁,h₂]
  rw [hu] at h₂ h₃
  have h : H - V x = K := by
    apply (sq_eq_sq₀ (sub_nonneg.mpr ?_) F.shape.kp).mp
    · linarith only [h₂,F.shape.comp]
    exact le_trans (le_of_sq_le_sq (by linarith only [h₃,F.shape.root]) F.shape.gp) F.shape.height.1.le
  exact ⟨hu,by linarith only [h]⟩

lemma side_point (hx : x ∈ flatDual X D s a d) : U x = trioX g H M ∧ V x = trioY g H M := by
  obtain ⟨hw,ha,hd⟩ := mem_filter.mp hx
  exact F.shape.both (F.mid_of (F.distA _) ha) (F.mid_of (F.distD _) hd) (F.near_of (F.distC _) hw F.hc)

end TrioPlane
end

section
structure TrioSet (X : Finset Pt) (D s : ℝ) (x y z w : Pt) : Prop where
  hx : x ∈ corners X D s
  hy : y ∈ corners X D s
  hz : z ∈ corners X D s
  hw : w ∈ corners X D s
  cover : ∀ p ∈ corners X D s, p = x ∨ p = y ∨ p = z ∨ p = w
  pos : 0 < dist z y
  below : dist z y < dist z x
  higher : dist z x < dist x y
  top : dist x y < dist z w
  mirror : dist w y = dist z y
  mirror' : dist w x = dist z x

lemma TrioPins.pick (F : TrioPins X D s a b c d) (hv : (active X D).card ≤ 4) (h : Dry X D s) :
    ∃ x y z w, x ∈ flatDual X D s a c ∧ y ∈ flatDual X D s b d ∧ z ∈ flatDual X D s a d ∧
      w ∈ flatDual X D s c b ∧ corners X D s = ({x,y,z,w} : Finset Pt) := by
  let I := flatDual X D s a c
  let J := flatDual X D s b d
  let K := flatDual X D s a d
  let L := flatDual X D s c b
  have hI : I.card ≤ 1 := F.flatDual_unique F.ha F.hc F.ac
  have hJ : J.card ≤ 1 := F.flatDual_unique F.hb F.hd F.bd
  have hK : K.card ≤ 1 := F.flatDual_unique F.ha F.hd F.ad
  have hL : L.card ≤ 1 := F.flatDual_unique F.hc F.hb F.bc.symm
  have h' : corners X D s ⊆ (I ∪ J) ∪ (K ∪ L) := by
    intro x hx
    have hx' := corner_sub hx
    simp only [I,J,K,L,mem_union,flatDual,mem_filter,hx',true_and]
    rcases F.contacts hv hx with he|he <;> rcases F.flip.contacts hv hx with hf|hf <;> tauto
  have hm := (F.four_dry hv h).2.2.2
  have := card_union_le I J
  have := card_union_le K L
  have := card_union_le (I ∪ J) (K ∪ L)
  have := card_le_card h'
  have he := eq_of_subset_of_card_le h' (by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show I.card=1 by omega)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show J.card=1 by omega)
  obtain ⟨z,hz⟩ := card_eq_one.mp (show K.card=1 by omega)
  obtain ⟨w,hw⟩ := card_eq_one.mp (show L.card=1 by omega)
  exact ⟨x,y,z,w,show x ∈ I by simp [hx],show y ∈ J by simp [hy],
    show z ∈ K by simp [hz],show w ∈ L by simp [hw],by ext; simp only [he,hx,hy,hz,hw,mem_union,mem_insert,mem_singleton];tauto⟩

namespace TrioPlane
variable (F : TrioPlane X D s a b c d g H M K U V)
include F

lemma points (hv : (active X D).card ≤ 4) (h : Dry X D s) :
    ∃ x y z w, TrioSet X D s x y z w := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,he⟩ := F.pick hv h
  obtain ⟨x₁,x₂⟩ := F.top_point hx
  obtain ⟨y₁,y₂⟩ := F.bottom_point hy
  obtain ⟨z₁,z₂⟩ := F.side_point hz
  obtain ⟨w₁,w₂⟩ := F.flip.side_point hw
  change -U w = _ at w₁
  have w₁' := neg_eq_iff_eq_neg.mp w₁
  have hzy : dist z y ^ 2 = (trioX g H M ^ 2 + (trioY g H M - (H-K))^2) * s^2 := by
    rw [← F.distance,z₁,z₂,y₁,y₂];unfold sqDiff;ring
  have hzx : dist z x ^ 2 = (trioX g H M ^ 2 + (trioY g H M - g)^2) * s^2 := by
    rw [← F.distance,z₁,z₂,x₁,x₂];unfold sqDiff;ring
  have hxy : dist x y ^ 2 = (g+K-H)^2 * s^2 := by
    rw [← F.distance,x₁,x₂,y₁,y₂];unfold sqDiff;ring
  have hzw : dist z w ^ 2 = (2*g*H-1/2-M)^2 * s^2 := by
    rw [← F.distance,z₁,z₂,w₁',w₂];unfold sqDiff trioX;ring
  refine ⟨x,y,z,w,by simp [he],by simp [he],by simp [he],by simp [he],
    fun p hp => by simpa only [he,mem_insert,mem_singleton] using hp,?_,?_,?_,?_,?_,?_⟩
  · apply dist_pos.mpr
    rintro rfl
    linarith only [y₁,z₁,F.shape.posX]
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzy,hzx]
    exact mul_lt_mul_of_pos_right (add_lt_add_right F.shape.nearer _) (sq_pos_of_pos F.positive)
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzx,hxy]
    exact mul_lt_mul_of_pos_right F.shape.side (sq_pos_of_pos F.positive)
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [hxy,hzw]
    exact mul_lt_mul_of_pos_right ((sq_lt_sq₀ F.shape.orth.le
      (F.shape.orth.trans F.shape.long).le).mpr F.shape.long) (sq_pos_of_pos F.positive)
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzy,← F.distance,w₁',w₂,y₁,y₂];unfold sqDiff;ring
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hzx,← F.distance,w₁',w₂,x₁,x₂];unfold sqDiff;ring

end TrioPlane
end
end

end
end Erdos132.First
