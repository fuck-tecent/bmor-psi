import Mathlib
import Conjectures.Erdos.P132.Finite00
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

namespace Erdos132.First
open Finset Matematyka.Erdos132
open scoped Classical
noncomputable section
section
variable {X W : Finset Pt} {x y a b c z : Pt} {D s : ℝ}

section
lemma triangle_orientation (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D)
    (haz : dist a z = s) (hbz : dist b z = s) (hcz : dist c z ≤ s)
    (hp : 0 < D) : 0 < turn a b c * turn a b z := by
  have hc := along_eq a b c
  have hz := along_eq a b z
  rw [hab,hac,hbc] at hc
  rw [hab,haz,hbz] at hz
  have h₁ := coords a b c
  have h₂ := coords a b z
  have h₃ := coords_dist a b c z
  have ec : along a b c = D^2/2 := by linarith only [hc]
  have ez : along a b z = D^2/2 := by linarith only [hz]
  rw [hab,hac,ec] at h₁
  rw [hab,haz,ez] at h₂
  rw [hab,ec,ez] at h₃
  have hh := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ dist_nonneg (dist_nonneg.trans hcz)).mpr hcz) (sq_nonneg D)
  nlinarith only [h₁,h₂,h₃,hh,sq_pos_of_pos (sq_pos_of_pos hp)]

lemma triangle_pair (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D)
    (hc : ∀ z ∈ W, dist c z ≤ s) (hp : 0 < D) :
    (shell W a s ∩ shell W b s).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨⟨huW,hau⟩,_,hbu⟩ := show (u ∈ W ∧ dist a u = s) ∧ u ∈ W ∧ dist b u = s by
    simpa using hu
  obtain ⟨⟨hvW,hav⟩,_,hbv⟩ := show (v ∈ W ∧ dist a v = s) ∧ v ∈ W ∧ dist b v = s by
    simpa using hv
  apply eq_of_radii_on_side (ne_of_length hab hp) (hau.trans hav.symm) (hbu.trans hbv.symm)
  have h := mul_pos (triangle_orientation hab hac hbc hau hbu (hc _ huW) hp)
    (triangle_orientation hab hac hbc hav hbv (hc _ hvW) hp)
  rw [mul_mul_mul_comm, ← sq] at h
  exact (pos_of_mul_pos_right h (sq_nonneg _)).le

lemma three_cover {α : Type*} [DecidableEq α] (A B C S : Finset α)
    (ha : A ⊆ S) (hb : B ⊆ S) (hc : C ⊆ S)
    (hab : (A ∩ B).card ≤ 1) (hac : (A ∩ C).card ≤ 1) (hbc : (B ∩ C).card ≤ 1) :
    A.card+B.card+C.card ≤ S.card + 3 := by
  have h₀ := card_le_card (union_subset (union_subset ha hb) hc)
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right] at h₂
  have h₃ := card_union_le (A ∩ C) (B ∩ C)
  omega

structure Triangle (X : Finset Pt) (D s : ℝ) (a b c : Pt) : Prop extends Top X D s where
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  ab : dist a b = D
  ac : dist a c = D
  bc : dist b c = D

namespace Triangle
variable (G : Triangle X D s a b c)
include G

lemma pins : ({a,b,c} : Finset Pt) ⊆ active X D := by
  refine insert_subset_iff.mpr ⟨mem_active.mpr ⟨G.ha,b,G.hb,G.ab⟩,?_⟩
  exact insert_subset_iff.mpr ⟨mem_active.mpr ⟨G.hb,c,G.hc,G.bc⟩,
    singleton_subset_iff.mpr (mem_active.mpr ⟨G.hc,a,G.ha,(dist_comm _ _).trans G.ac⟩)⟩

lemma no_inner (hx : x ∈ rest X D) (hy : y ∈ rest X D) : dist x y ≠ s := by
  intro h
  have L := G.rim_lens hx hy h
  have ha := G.pins (mem_insert_self a _)
  have hb := G.pins (mem_insert_of_mem (mem_insert_self b _))
  have hc := G.pins (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  obtain ⟨e,he,h₁,h₂⟩ := L.choose_sign G.ha G.hb (active_rim_out ha) (active_rim_out hb)
    (G.gap.le.trans_eq G.ab.symm)
  have ne (z : Pt) (hz : z ∈ active X D) : z ≠ x ∧ z ≠ y :=
    ⟨fun h => active_out hz (h ▸ hx),fun h => active_out hz (h ▸ hy)⟩
  have h₃ := L.cut_aux he G.ha G.hc (ne _ ha).1 (ne _ ha).2 (ne _ hc).1 (ne _ hc).2
    (G.gap.le.trans_eq G.ac.symm) h₁.le
  have h₄ := L.cut_aux (sign_neg he) G.hb G.hc (ne _ hb).1 (ne _ hb).2 (ne _ hc).1 (ne _ hc).2
    (G.gap.le.trans_eq G.bc.symm) (by rw [neg_mul]; exact neg_nonneg.mpr h₂.le)
  rw [neg_mul,neg_lt_zero] at h₄
  exact h₃.not_ge h₄.le

lemma across : betweenCount {a,b,c} (rest X D) s ≤ (rest X D).card+3 := by
  have hba := (dist_comm _ _).trans G.ab
  have hca := (dist_comm _ _).trans G.ac
  have hcb := (dist_comm _ _).trans G.bc
  have lim (u : Pt) (hu : u ∈ X) (z : Pt) (hz : z ∈ rest X D) : dist u z ≤ s :=
    (dist_comm _ _).trans_le (G.rest_limit hz hu)
  have h := three_cover _ _ _ (rest X D) shell_sub shell_sub shell_sub
    (triangle_pair G.ab G.ac G.bc (lim c G.hc) G.pos)
    (triangle_pair G.ac G.ab hcb (lim b G.hb) G.pos)
    (triangle_pair G.bc hba hca (lim a G.ha) G.pos)
  have nab := ne_of_length G.ab G.pos
  have nac := ne_of_length G.ac G.pos
  have nbc := ne_of_length G.bc G.pos
  simpa [betweenCount,nab,nac,nbc,add_assoc] using h

lemma not_just_triangle (h : active X D = {a,b,c}) : False := by
  have hn : distMult (active X D) s = 0 := by
    apply empty_mult G.positive
    rw [h]
    have hba := (dist_comm _ _).trans G.ab
    have hca := (dist_comm _ _).trans G.ac
    have hcb := (dist_comm _ _).trans G.bc
    have hab := G.ab
    have hac := G.ac
    have hbc := G.bc
    simp only [mem_insert,mem_singleton]
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) <;>
      first | exact fun h => G.gap.ne (h.symm.trans (by assumption))
            | rw [dist_self]; exact G.positive.ne
  have he := G.decomposition
  rw [hn,empty_mult G.positive (fun _ hx _ hy => G.no_inner hx hy), h] at he
  have hcard := card_rest X D
  have nab := ne_of_length G.ab G.pos
  have nac := ne_of_length G.ac G.pos
  have nbc := ne_of_length G.bc G.pos
  rw [h] at hcard
  simp [nab,nac,nbc] at hcard
  have := G.across
  have := G.many
  omega

end Triangle
end
end

section

structure TwoBars (X : Finset Pt) (D : ℝ) (a b c d : Pt) : Prop where
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  hd : d ∈ X
  ab : dist a b = D
  cd : dist c d = D
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

variable {X : Finset Pt} {D s : ℝ} {a b c d : Pt}

lemma Top.avoid (T : Top X D s) (ha : a ∈ X) :
    ∃ x ∈ X.erase a, ∃ y ∈ X.erase a, dist x y = D := by
  by_contra! h
  exact Hub.impossible (X := X) (p := a) ⟨T,ha, fun _ hx _ hy =>
    T.cap _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 (h _ hx _ hy)⟩

theorem Bad.disjoint (B : Bad X D) : ∃ a b c d, TwoBars X D a b c d := by
  obtain ⟨s,T⟩ := B.top
  by_contra! hn
  have touch (u v x y : Pt) (hu : u ∈ X) (hv : v ∈ X) (hx : x ∈ X) (hy : y ∈ X)
      (huv : dist u v = D) (hxy : dist x y = D) : u = x ∨ u = y ∨ v = x ∨ v = y := by
    by_contra! h
    exact hn u v x y ⟨hu,hv,hx,hy,huv,hxy,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  have extend (u v : Pt) (hu : u ∈ X) (hv : v ∈ X) (huv : dist u v = D) :
      ∃ w ∈ X, u ≠ w ∧ dist v w = D := by
    obtain ⟨x,hx,y,hy,hxy⟩ := T.avoid hu
    obtain ⟨hxu,hx⟩ := mem_erase.mp hx
    obtain ⟨hyu,hy⟩ := mem_erase.mp hy
    rcases ((touch u v x y hu hv hx hy huv hxy).resolve_left hxu.symm).resolve_left hyu.symm
        with rfl | rfl
    · exact ⟨y,hy,hyu.symm,hxy⟩
    · exact ⟨x,hx,hxu.symm,(dist_comm _ _).trans hxy⟩
  obtain ⟨a,ha,b,hb,hab,hab'⟩ := (mem_distSet_iff X _).mp B.mem
  obtain ⟨c,hc,hac,hbc'⟩ := extend _ _ ha hb hab'
  obtain ⟨d,hd,hbd,had'⟩ := extend _ _ hb ha ((dist_comm _ _).trans hab')
  have hcd : c = d := by
    have := touch b c a d hb hc ha hd hbc' had'
    exact ((this.resolve_left hab.symm).resolve_left hbd).resolve_left hac.symm
  subst d
  have G : Triangle X D s a b c := ⟨T,ha,hb,hc,hab',had',hbc'⟩
  apply G.not_just_triangle
  apply Subset.antisymm _ G.pins
  intro x hx
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  simp only [mem_insert,mem_singleton]
  by_contra! h
  have r₁ := ((touch x y a b hx hy ha hb hxy G.ab).resolve_left h.1).resolve_left h.2.1
  have r₂ := ((touch x y a c hx hy ha hc hxy G.ac).resolve_left h.1).resolve_left h.2.2
  have r₃ := ((touch x y b c hx hy hb hc hxy G.bc).resolve_left h.2.1).resolve_left h.2.2
  have hbc := ne_of_length G.bc B.pos
  rcases r₁ with rfl | rfl
  · exact r₃.elim hab hac
  · exact r₂.elim hab.symm hbc

theorem first_intersecting (hX : 5 ≤ X.card)
    (h : ∀ D, (∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) → ∀ a b c d, ¬ TwoBars X D a b c d) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra hn
  obtain ⟨D,B⟩ := bad_of_failure hX hn
  obtain ⟨a,b,c,d,t⟩ := B.disjoint
  exact h D B.bound a b c d t
end

section
variable {W : Finset Pt} {x y z a b c d : Pt}

section
lemma Held.subset (H : Held W) {V : Finset Pt} (h : V ⊆ W) : Held V := by
  intro a ha
  obtain ⟨u,hu⟩ := H a (h ha)
  exact ⟨u,fun _ hz => hu _ (h hz)⟩

lemma Held.expose (H : Held W) (hx : x ∈ W) :
    ∃ u : Pt, ∀ a ∈ W, x ≠ a → 0 < along x u a := by
  obtain ⟨u,hu⟩ := H _ hx
  refine ⟨u, fun a ha hne => strict_along ?_ hne⟩
  rw [dist_comm u a]
  exact hu _ ha

lemma area_relation (x u a b c : Pt) :
    turn x a b * along x u c + turn x b c * along x u a =
    turn x a c * along x u b := by
  simp only [turn,det2,along,inner_pt,PiLp.sub_apply]
  ring

lemma positive_turn_ne (h : 0 < turn x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at h <;> simp [turn_cycle y y] at h

lemma next_turn (h : 0 < turn x y z) : 0 < turn y z x := by rwa [← turn_cycle]

lemma rev_turn (h : 0 < turn x y z) : turn y x z < 0 := by rw [turn_rev,neg_lt_zero]; exact h

lemma turn_of_neg (h : turn x y z < 0) : 0 < turn y x z := by rw [turn_rev,neg_pos]; exact h

namespace Held
variable (H : Held W)
include H

lemma trans (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (h : 0 < turn x a b) (h' : 0 < turn x b c) : 0 < turn x a c := by
  obtain ⟨u,hu⟩ := H.expose hx
  have hu' := hu b hb (positive_turn_ne h).2.1
  have hv := add_pos (mul_pos h (hu c hc (positive_turn_ne h').2.1))
    (mul_pos h' (hu a ha (positive_turn_ne h).1))
  rw [area_relation] at hv
  exact pos_of_mul_pos_left hv hu'.le

lemma middle (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (h : 0 < turn x a b) (h' : 0 < turn x b c) : 0 < turn a b c :=
  next_turn (next_turn (H.trans hb hc hx ha (next_turn h') (next_turn (next_turn h))))

lemma collinear (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (hxa : x ≠ a) (hxb : x ≠ b) (hz : turn x a b = 0)
    (h : 0 < turn x a c) : 0 < turn x b c := by
  obtain ⟨u,hu⟩ := H.expose hx
  have hh := area_relation x u a b c
  rw [hz,zero_mul,zero_add] at hh
  exact pos_of_mul_pos_left (hh.symm ▸ mul_pos h (hu _ hb hxb)) (hu _ ha hxa).le

lemma general (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) : turn x a b ≠ 0 := by
  intro h
  let u := mkPt (x 0 - (a 1 - x 1)) (x 1 + (a 0 - x 0))
  have ht : 0 < turn x a u := by
    have e : turn x a u = dist x a ^ 2 := by
      simp only [u,turn,det2,PiLp.sub_apply,mkPt_zero,mkPt_one,dist_sq_pt]
      ring
    rw [e]; exact sq_pos_of_pos (dist_pos.mpr hxa)
  have h' := H.collinear hx ha hb hxa hxb h ht
  have h₁ : turn a b x = 0 := by rw [← turn_cycle, h]
  have h₂ : turn b x a = 0 := by rw [← turn_cycle, h₁]
  obtain ⟨v,hv⟩ := H.expose ha
  have e₁ := area_relation a v b x u
  rw [h₁,zero_mul,zero_add] at e₁
  have n₁ := mul_neg_of_neg_of_pos (rev_turn ht) (hv _ hb hab)
  rw [e₁] at n₁
  have t₁ := neg_of_mul_neg_left n₁ (hv _ hx hxa.symm).le
  obtain ⟨w,hw⟩ := H.expose hb
  have e₂ := area_relation b w x a u
  rw [h₂,zero_mul,zero_add] at e₂
  have n₂ := mul_neg_of_neg_of_pos (rev_turn h') (hw _ ha hab.symm)
  rw [← e₂,turn_rev b a] at n₂
  exact n₂.not_ge (mul_nonneg (neg_nonneg.mpr t₁.le) (hw _ hx hxb.symm).le)

end Held

def arc (W : Finset Pt) (x y : Pt) := bank W x y (-1)

@[simp] lemma mem_arc : z ∈ arc W x y ↔ z ∈ W ∧ 0 < turn x z y := by
  simp only [arc,mem_bank,neg_one_mul,turn_swap x y z,neg_neg]

lemma arc_sub : arc W x y ⊆ W := bank_sub

def steps (W : Finset Pt) (x y : Pt) : ℕ := (arc W x y).card + 1

lemma steps_pos (W : Finset Pt) (x y : Pt) : 0 < steps W x y := Nat.succ_pos _

lemma mem_arc_ne (h : z ∈ arc W x y) : z ≠ x ∧ z ≠ y :=
  ⟨bank_ne_left h,bank_ne_right h⟩

namespace Held
variable (H : Held W)
include H

lemma complement (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    steps W x y + steps W y x = W.card := by
  have hu : arc W x y ∪ arc W y x = (W.erase x).erase y := by
    ext z
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact mem_erase.mpr ⟨(mem_arc_ne h).2,mem_erase.mpr ⟨(mem_arc_ne h).1,arc_sub h⟩⟩
      · exact mem_erase.mpr ⟨(mem_arc_ne h).1,mem_erase.mpr ⟨(mem_arc_ne h).2,arc_sub h⟩⟩
    · intro h
      obtain ⟨hzy,h⟩ := mem_erase.mp h
      obtain ⟨hzx,hz⟩ := mem_erase.mp h
      rcases (H.general hx hz hy hzx.symm hxy hzy).lt_or_gt with k | k
      · exact mem_union_right _ (mem_arc.mpr ⟨hz,next_turn (next_turn (turn_of_neg k))⟩)
      exact mem_union_left _ (mem_arc.mpr ⟨hz,k⟩)
  have hd : Disjoint (arc W x y) (arc W y x) := by
    rw [disjoint_left]
    intro z hz hz'
    exact (rev_turn (mem_arc.mp hz).2).not_ge (next_turn (mem_arc.mp hz').2).le
  have h := card_union_of_disjoint hd
  rw [hu] at h
  have := card_erase_add_one hx
  have := card_erase_add_one (mem_erase.mpr ⟨hxy.symm,hy⟩)
  unfold steps
  omega

end Held
end

section
namespace Held
variable (H : Held W)
include H

lemma split_arc (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (h : 0 < turn x z y) :
    arc W x y = insert z (arc W x z ∪ arc W z y) := by
  ext a
  constructor
  · intro ha
    obtain ⟨ha,ht⟩ := mem_arc.mp ha
    by_cases haz : a = z
    · exact mem_insert.mpr (Or.inl haz)
    have h₁ := (positive_turn_ne ht).1
    have h₂ := (positive_turn_ne h).1
    apply mem_insert_of_mem
    rcases (H.general hx ha hz h₁ h₂ haz).lt_or_gt with l | l
    · have hza : 0 < turn x z a := by rwa [turn_swap,neg_pos]
      exact mem_union_right _ (mem_arc.mpr ⟨ha,H.middle hx hz ha hy hza ht⟩)
    · exact mem_union_left _ (mem_arc.mpr ⟨ha,l⟩)
  · intro ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_arc.mpr ⟨hz,h⟩
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨ha,ht⟩ := mem_arc.mp ha
      exact mem_arc.mpr ⟨ha,H.trans hx ha hz hy ht h⟩
    · obtain ⟨ha,ht⟩ := mem_arc.mp ha
      exact mem_arc.mpr ⟨ha,next_turn (next_turn (H.middle hz ha hy hx ht (next_turn h)))⟩

lemma steps_add (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (h : 0 < turn x z y) :
    steps W x z + steps W z y = steps W x y := by
  have hd : Disjoint (arc W x z) (arc W z y) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨ha,ht⟩ := mem_arc.mp ha
    have ht' := H.trans hz ha hy hx (mem_arc.mp ha').2 (next_turn h)
    exact (rev_turn (next_turn ht)).not_ge ht'.le
  have hn : z ∉ arc W x z ∪ arc W z y := by
    intro h
    exact (mem_union.mp h).elim (fun h => (mem_arc_ne h).2 rfl) (fun h => (mem_arc_ne h).1 rfl)
  unfold steps
  rw [H.split_arc hx hy hz h,card_insert_of_notMem hn,card_union_of_disjoint hd]
  omega

lemma steps_lt (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (h : 0 < turn x a b) :
    steps W x a < steps W x b := by
  rw [← H.steps_add hx hb ha h]
  exact Nat.lt_add_of_pos_right (steps_pos _ _ _)

lemma turn_steps (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hxa : x ≠ a) (hxb : x ≠ b) :
    0 < turn x a b ↔ steps W x a < steps W x b := by
  refine ⟨H.steps_lt hx ha hb,fun h => ?_⟩
  have hab : a ≠ b := by intro he; rw [he] at h; exact lt_irrefl _ h
  rcases (H.general hx ha hb hxa hxb hab).lt_or_gt with l | l
  · exact (h.not_ge (H.steps_lt hx hb ha (by rwa [turn_swap, neg_pos])).le).elim
  exact l

lemma step_injective (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hxa : x ≠ a) (hxb : x ≠ b)
    (he : steps W x a = steps W x b) : a = b := by
  by_contra h
  rcases (H.general hx ha hb hxa hxb h).lt_or_gt with l | l
  · exact (H.steps_lt hx hb ha (by rwa [turn_swap,neg_pos])).ne he.symm
  exact (H.steps_lt hx ha hb l).ne he

lemma step_exists (hx : x ∈ W) {i : ℕ} (hi : 0 < i) (hw : i < W.card) :
    ∃ a ∈ W, x ≠ a ∧ steps W x a = i := by
  have hi' : i ∈ Ico 1 W.card := mem_Ico.mpr ⟨hi,hw⟩
  have hinj : Set.InjOn (steps W x) ↑(W.erase x) := by
    intro a ha b hb he
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hb',hb⟩ := mem_erase.mp hb
    exact H.step_injective hx ha hb ha'.symm hb'.symm he
  have hsub : (W.erase x).image (steps W x) ⊆ Ico 1 W.card := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨hneq,hz⟩ := mem_erase.mp hz
    have := H.complement hx hz hneq.symm
    have := steps_pos W z x
    exact mem_Ico.mpr ⟨steps_pos _ _ _,by omega⟩
  have he := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj,card_erase_of_mem hx,Nat.card_Ico])
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (he.symm ▸ hi' : i ∈ (W.erase x).image (steps W x))
  exact ⟨a,(mem_erase.mp ha).2,(mem_erase.mp ha).1.symm,ha'⟩

lemma steps_mod (hx : x ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hxa : x ≠ a) (hxb : x ≠ b)
    (hab : a ≠ b) :
    steps W x a + steps W a b = steps W x b ∨
    steps W x a + steps W a b = W.card + steps W x b := by
  rcases (H.general hx ha hb hxa hxb hab).lt_or_gt with l | l
  · have := H.steps_add hx ha hb (by rwa [turn_swap, neg_pos])
    have := H.complement ha hb hab
    exact Or.inr (by omega)
  exact Or.inl (H.steps_add hx hb ha l)

end Held
end
end

section
variable {W : Finset Pt} {x y z a b c d : Pt} {t : ℝ}

section
lemma strict_triangle (h : turn x y z ≠ 0) : dist x y < dist x z + dist z y := by
  apply lt_of_le_of_ne (dist_triangle _ _ _)
  intro he
  have hh := along_eq x y z
  rw [dist_comm z y] at he
  rw [he] at hh
  have ha : along x y z = (dist x z+dist y z)*dist x z := by nlinarith only [hh]
  have ht := coords x y z
  rw [ha,he,mul_pow] at ht
  exact h (sq_eq_zero_iff.mp (by linarith only [ht]))

def blend (x y : Pt) (t : ℝ) : Pt :=
  mkPt ((1-t)*x 0+t*y 0) ((1-t)*x 1+t*y 1)

lemma blend_length (x y : Pt) (h : 0 ≤ t) :
    dist x (blend x y t) = t * dist x y := by
  have he : dist x (blend x y t)^2 = (t * dist x y)^2 := by
    rw [mul_pow,dist_sq_pt,dist_sq_pt,blend,mkPt_zero,mkPt_one]
    ring
  have hn := mul_nonneg h (dist_nonneg (x := x) (y := y))
  exact le_antisymm ((sq_le_sq₀ dist_nonneg hn).mp he.le) ((sq_le_sq₀ hn dist_nonneg).mp he.ge)

lemma blend_sum (x y : Pt) (h : 0 ≤ t) (h' : t ≤ 1) :
    dist x (blend x y t) + dist (blend x y t) y = dist x y := by
  have he : blend x y t = blend y x (1-t) := by
    unfold blend
    congr 1 <;> ring
  rw [blend_length x y h,he,dist_comm (blend _ _ _) y,blend_length _ _ (sub_nonneg.mpr h'),dist_comm y x]
  ring

lemma crossing_length
    (habc : 0 < turn a b c) (hbcd : 0 < turn b c d)
    (hcda : 0 < turn c d a) (hdab : 0 < turn d a b) :
    dist a b + dist c d < dist a c + dist b d := by
  let M := turn a b c + turn c d a
  have hm : 0 < M := add_pos habc hcda
  have he : M = turn b c d + turn d a b := by
    simp only [M,turn,det2,PiLp.sub_apply]
    ring
  have ht := div_pos hdab hm
  have ht' : turn d a b / M ≤ 1 := (div_le_one hm).mpr (by rw [he];linarith)
  have hu := div_pos habc hm
  have hu' : turn a b c / M ≤ 1 := (div_le_one hm).mpr (le_add_of_nonneg_right hcda.le)
  let z := blend a c (turn d a b / M)
  have h₁ : dist a z + dist z c = dist a c := blend_sum _ _ ht.le ht'
  have h₂ : dist b z + dist z d = dist b d := by
    have hz : z = blend b d (turn a b c / M) := by
      unfold z blend
      congr 1 <;> field_simp <;> simp only [M,turn,det2,PiLp.sub_apply] <;> ring
    rw [hz]
    exact blend_sum _ _ hu.le hu'
  have h₃ : turn a b z = (turn d a b / M)*turn a b c := by
    simp only [z,turn,det2,PiLp.sub_apply,blend,mkPt_zero,mkPt_one]
    ring
  have ht₁ := strict_triangle (ne_of_eq_of_ne h₃ (mul_pos ht habc).ne')
  have ht₂ := dist_triangle c z d
  rw [dist_comm z b] at ht₁
  rw [dist_comm c z] at ht₂
  linarith only [h₁,h₂,ht₁,ht₂]

lemma Held.monge (H : Held W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (h : 0 < turn a b c) (h' : 0 < turn a c d) :
    dist a b + dist c d < dist a c + dist b d ∧
    dist b c + dist d a < dist a c + dist b d := by
  have h₁ := H.middle ha hb hc hd h h'
  have h₂ := next_turn h'
  have h₃ := next_turn (next_turn (H.trans ha hb hc hd h h'))
  refine ⟨crossing_length h h₁ h₂ h₃,?_⟩
  have hh := crossing_length h₁ h₂ h₃ h
  rw [dist_comm c a, add_comm (dist b d)] at hh
  exact hh
end
end

section
variable {W : Finset Pt} {x y a b z : Pt} {P : Finset ℝ} {e : ℝ}

section
lemma bank_flip (W : Finset Pt) (x y : Pt) : bank W x y 1 = arc W y x := by
  ext a
  simp only [mem_bank,mem_arc,one_mul,turn_cycle x y a]

namespace Base
variable (B : Base W x y)
include B

lemma step_bound (H : Spread W P) : steps W x y ≤ P.card+1 :=
  Nat.add_le_add_right (B.bank_bound (by norm_num : (-1:ℝ)^2=1) H) 1

lemma cut_rank (H : Spread W P) (he : e^2 = 1) (hz : z ∈ bank W x y e)
    (hsub : bank W x z e ⊆ bank W x y e) :
    (bank W x z e).card + 1 ≤ rankD P (dist x z) := by
  have hzW := bank_sub hz
  have ht := (mem_bank.mp hz).2
  let S := insert x (insert z (bank W x z e))
  have sub : S ⊆ W := insert_subset_iff.mpr ⟨B.left,insert_subset_iff.mpr ⟨hzW,bank_sub⟩⟩
  have hh (a : Pt) (ha : a ∈ S) : 0 ≤ e*turn x y a := by
    rcases mem_insert.mp ha with rfl | ha
    · simp
    rcases mem_insert.mp ha with rfl | ha
    · exact ht.le
    exact (mem_bank.mp (hsub ha)).2.le
  have hmax (a : Pt) (ha : a ∈ S) : along x y a ≤ along x y z := by
    rcases mem_insert.mp ha with rfl | ha
    · rw [along_first];exact B.lower hzW
    rcases mem_insert.mp ha with rfl | ha
    · exact le_rfl
    by_contra! h
    have h₁ := (B.left_slope he hzW (bank_sub ha) ht.le h).1
    have h₂ := mul_pos (sq_pos_of_pos (dist_pos.mpr B.ne)) (mem_bank.mp ha).2
    have h₃ := congrArg (fun v : ℝ => e*v) (turn_transfer x y z a)
    nlinarith only [h₁,h₂,h₃]
  have hc := B.cap_count he H S sub hh (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self z _)) (fun _ ha => by rw [along_first]; exact B.lower (sub ha))
    hmax (Or.inr (bank_ne_right hz))
  have hne := (bank_ne_left hz).symm
  have he' : S.card = (bank W x z e).card+2 := by
    unfold S
    rw [card_insert_of_notMem (by simp [hne]),card_insert_of_notMem (by simp)]
  omega

lemma head_rank (H : Spread W P) (hz : z ∈ arc W x y) :
    steps W x z ≤ rankD P (dist x z) := by
  apply B.cut_rank H (by norm_num : (-1:ℝ)^2=1) hz
  intro a ha
  exact mem_arc.mpr ⟨arc_sub ha,B.held.trans B.left (arc_sub ha) (arc_sub hz) B.right
    (mem_arc.mp ha).2 (mem_arc.mp hz).2⟩

lemma tail_rank (H : Spread W P) (hz : z ∈ arc W x y) :
    steps W z y ≤ rankD P (dist z y) := by
  have h := B.flip.cut_rank H (by norm_num : (1:ℝ)^2=1) (z := z)
  rw [bank_flip,bank_flip,dist_comm y z] at h
  exact h hz fun a ha => mem_arc.mpr ⟨arc_sub ha,
    next_turn (next_turn (B.held.middle (arc_sub hz) (arc_sub ha) B.right B.left
      (mem_arc.mp ha).2 (next_turn (mem_arc.mp hz).2)))⟩

end Base

lemma rank_mono {d t : ℝ} (P : Finset ℝ) (h : d ≤ t) : rankD P d ≤ rankD P t :=
  card_le_card fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans h⟩

lemma top_rank {d t : ℝ} (ht : t ∈ P) (h : d ≤ t) (hr : P.card ≤ rankD P d) :
    d = t := by
  by_contra hne
  exact (rank_step ht (lt_of_le_of_ne h hne)).not_ge ((rank_cap _ _).trans hr)
end
end

section

structure Walk (W : Finset Pt) (p : ℕ → Pt) : Prop where
  held : Held W
  size : 2 ≤ W.card
  mem : ∀ i, p i ∈ W
  inc : ∀ i, p i ≠ p (i+1) ∧ steps W (p i) (p (i+1)) = 1

variable {W : Finset Pt} {x y a b : Pt} {p : ℕ → Pt} {i j k l : ℕ}

lemma Held.walk (H : Held W) (hw : 2 ≤ W.card) (hx : x ∈ W) :
    ∃ p, Walk W p ∧ p 0 = x := by
  have hs (a : Pt) : ∃ b, a ∈ W → b ∈ W ∧ a ≠ b ∧ steps W a b = 1 := by
    by_cases h : a ∈ W
    · obtain ⟨b,hb⟩ := H.step_exists h (by decide : 0 < 1) hw
      exact ⟨b, fun _ => hb⟩
    exact ⟨x,fun ha => (h ha).elim⟩
  let f := fun a => (hs a).choose
  let q : ℕ → Pt := Nat.rec x (fun _ prev => f prev)
  have hm (i : ℕ) : q i ∈ W := by
    induction i with
    | zero => exact hx
    | succ i ih => exact ((hs _).choose_spec ih).1
  exact ⟨q,⟨H,hw,hm,fun i => ((hs _).choose_spec (hm i)).2⟩,rfl⟩

namespace Walk
variable (A : Walk W p)
include A

lemma forward (i : ℕ) (hj : 0 < j) (h : j < W.card) :
    p i ≠ p (i+j) ∧ steps W (p i) (p (i+j)) = j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = 0
    · subst j
      exact A.inc i
    obtain ⟨hne,hstep⟩ := ih (by omega) (by omega)
    obtain ⟨hne',hstep'⟩ := A.inc (i+j)
    have hnx : p i ≠ p (i+j+1) := by
      intro e
      rw [← e] at hstep'
      have := A.held.complement (A.mem _) (A.mem _) hne
      omega
    refine ⟨hnx, ?_⟩
    have hh := A.held.steps_mod (A.mem _) (A.mem _) (A.mem _) hne hnx hne'
    rw [hstep,hstep'] at hh
    rw [← Nat.add_assoc]
    omega

lemma step (hij : i < j) (hw : j < i + W.card) :
    p i ≠ p j ∧ steps W (p i) (p j) = j-i := by
  have h := A.forward i (j := j-i) (by omega) (by omega)
  rwa [Nat.add_sub_of_le hij.le] at h

lemma period (i : ℕ) : p (i + W.card) = p i := by
  have h := A.size
  let j := i + W.card - 1
  have he : j+1 = i + W.card := by unfold j; omega
  obtain ⟨hn,hs⟩ := A.step (i := i) (j := j) (by unfold j; omega) (by omega)
  have hc := A.held.complement (A.mem _) (A.mem _) hn
  rw [← he]
  exact A.held.step_injective (A.mem j) (A.mem _) (A.mem _) (A.inc j).1 hn.symm
    (by rw [(A.inc j).2]; unfold j at *; omega)

lemma skip (h : j = i + W.card) : p j = p i := h.symm ▸ A.period i

lemma onto (i : ℕ) (hx : x ∈ W) : ∃ j, i ≤ j ∧ j < i + W.card ∧ p j = x := by
  by_cases h : p i = x
  · exact ⟨i,le_refl _,by have := A.size; omega,h⟩
  have hj := steps_pos W (p i) x
  have hw : steps W (p i) x < W.card := by
    have := A.held.complement (A.mem _) hx h
    have := steps_pos W x (p i)
    omega
  obtain ⟨hne,he⟩ := A.forward i hj hw
  exact ⟨_,Nat.le_add_right _ _,Nat.add_lt_add_left hw i,
    A.held.step_injective (A.mem _) (A.mem _) hx hne h he⟩

lemma order (hij : i < j) (hjk : j < k) (hw : k < i + W.card) :
    0 < turn (p i) (p j) (p k) := by
  obtain ⟨h₁,e₁⟩ := A.step hij (by omega)
  obtain ⟨h₂,e₂⟩ := A.step (i := i) (j := k) (by omega) hw
  exact (A.held.turn_steps (A.mem _) (A.mem _) (A.mem _) h₁ h₂).mpr (by omega)

lemma cross (hij : i < j) (hjk : j < k) (hkl : k < l) (hw : l < i + W.card) :
    dist (p i) (p j) + dist (p k) (p l) < dist (p i) (p k) + dist (p j) (p l) ∧
    dist (p j) (p k) + dist (p l) (p i) < dist (p i) (p k) + dist (p j) (p l) :=
  A.held.monge (A.mem _) (A.mem _) (A.mem _) (A.mem _)
    (A.order hij hjk (by omega)) (A.order (hij.trans hjk) hkl hw)

lemma head {P : Finset ℝ} (H : Spread W P) (B : Base W (p i) (p k))
    (hij : i < j) (hjk : j < k) (hw : k < i + W.card) :
    j-i ≤ rankD P (dist (p i) (p j)) := by
  rw [← (A.step hij (by omega)).2]
  exact B.head_rank H (mem_arc.mpr ⟨A.mem _,A.order hij hjk hw⟩)

lemma tail {P : Finset ℝ} (H : Spread W P) (B : Base W (p i) (p k))
    (hij : i < j) (hjk : j < k) (hw : k < i + W.card) :
    k-j ≤ rankD P (dist (p j) (p k)) := by
  rw [← (A.step hjk (by omega)).2]
  exact B.tail_rank H (mem_arc.mpr ⟨A.mem _,A.order hij hjk hw⟩)

end Walk
end

section
variable {W : Finset Pt} {x y a b c z : Pt} {P : Finset ℝ}
    {p : ℕ → Pt} {i j k l : ℕ}

section
namespace Base
variable (B : Base W x y)
include B

lemma increasing (ha : a ∈ arc W x y) (hb : b ∈ arc W x y)
    (hab : 0 < turn x a b) : along x y a ≤ along x y b := by
  by_contra! h
  have h₁ := (B.left_slope (by norm_num : (-1:ℝ)^2=1) (arc_sub hb)
    (arc_sub ha) (mem_bank.mp hb).2.le h).1
  have h₂ := mul_pos (sq_pos_of_pos (dist_pos.mpr B.ne)) hab
  have h₃ := turn_transfer x y a b
  nlinarith only [h₁,h₂,h₃]

lemma inside_rank (H : Spread W P) (ha : a ∈ arc W x y) (hb : b ∈ arc W x y)
    (hab : 0 < turn x a b) :
    steps W a b ≤ rankD P (dist a b) := by
  let S := insert a (insert b (arc W a b))
  have h₁ := arc_sub ha
  have h₂ := arc_sub hb
  have mid (u : Pt) (hu : u ∈ arc W a b) :
      u ∈ arc W x y ∧ 0 < turn x a u ∧ 0 < turn x u b := by
    have ht := (mem_arc.mp hu).2
    have hw := arc_sub hu
    have hg := B.held.middle h₁ hw h₂ B.left ht (next_turn hab)
    have hv := next_turn (next_turn hg)
    have hk := B.held.trans h₁ hw h₂ B.left ht (next_turn hab)
    refine ⟨mem_arc.mpr ⟨hw,B.held.trans B.left hw h₂ B.right hv (mem_arc.mp hb).2⟩,?_,hv⟩
    exact next_turn (next_turn hk)
  have hs : S ⊆ arc W x y := insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr
    ⟨hb,fun _ hu => (mid _ hu).1⟩⟩
  have hmin (z : Pt) (hz : z ∈ S) : along x y a ≤ along x y z := by
    rcases mem_insert.mp hz with rfl | hz
    · exact le_rfl
    rcases mem_insert.mp hz with rfl | hz
    · exact B.increasing ha hb hab
    exact B.increasing ha (mid _ hz).1 (mid _ hz).2.1
  have hmax (z : Pt) (hz : z ∈ S) : along x y z ≤ along x y b := by
    rcases mem_insert.mp hz with rfl | hz
    · exact B.increasing ha hb hab
    rcases mem_insert.mp hz with rfl | hz
    · exact le_rfl
    exact B.increasing (mid _ hz).1 hb (mid _ hz).2.2
  have h := B.cap_count (by norm_num : (-1:ℝ)^2=1) H S (hs.trans arc_sub)
    (fun _ hz => (mem_bank.mp (hs hz)).2.le) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self b _)) hmin hmax (Or.inl (mem_arc_ne ha).1)
  have hne := (positive_turn_ne hab).2.2
  have he : S.card = steps W a b+1 := by
    unfold S steps
    rw [card_insert_of_notMem (by simp [hne,turn_cycle a a]),card_insert_of_notMem (by simp)]
  omega

end Base

lemma Walk.interior (A : Walk W p) (H : Spread W P) (B : Base W (p i) (p l))
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hw : l < i+W.card) :
    k-j ≤ rankD P (dist (p j) (p k)) := by
  rw [← (A.step hjk (by omega)).2]
  exact B.inside_rank H (mem_arc.mpr ⟨A.mem _,A.order hij (by omega) hw⟩)
    (mem_arc.mpr ⟨A.mem _,A.order (by omega) hkl hw⟩) (A.order hij hjk (by omega))
end
end

section

structure Tight (W : Finset Pt) (P : Finset ℝ) (p : ℕ → Pt) (m : ℕ) (D : ℝ) : Prop where
  walk : Walk W p
  spread : Spread W P
  palette : P.card = m
  size : 2*m ≤ W.card
  top : D ∈ P
  bound : ∀ u ∈ W, ∀ v ∈ W, dist u v ≤ D

def Mutual (W : Finset Pt) : Prop :=
  ∀ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ∀ z ∈ W, dist z y ≤ dist x y

variable {W : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m i j k : ℕ} {D t : ℝ}

namespace Tight
variable (H : Tight W P p m D)
include H

lemma positive : 0 < D := H.spread.positive _ H.top

lemma pos : 0 < m := H.palette ▸ card_pos.mpr ⟨D,H.top⟩

lemma range : W.card ≤ 2*m+1 := by rw [← H.palette]; exact H.walk.held.altman H.spread

lemma limit (i j : ℕ) : dist (p i) (p j) ≤ D := H.bound _ (H.walk.mem _) _ (H.walk.mem _)

lemma base (h : dist (p i) (p j) = D) : Base W (p i) (p j) := by
  have A := H.walk
  exact ⟨A.held,A.mem _,A.mem _,ne_of_length h H.positive,
    fun _ hu => (H.bound _ (A.mem _) _ hu).trans_eq h.symm,
    fun _ hu => (H.bound _ (A.mem _) _ hu).trans_eq h.symm⟩

lemma span (hij : i < j) (hw : j < i+W.card) (h : dist (p i) (p j) = D) :
    W.card ≤ (j-i)+m+1 ∧ j-i ≤ m+1 := by
  have B := H.base h
  have h₁ := B.step_bound H.spread
  have h₂ := B.flip.step_bound H.spread
  have h₃ := B.held.complement B.left B.right B.ne
  have := (H.walk.step hij hw).2
  have := H.palette
  omega

lemma full (h : dist (p i) (p j) = D) (hs : j = i+m+1) :
    dist (p i) (p (i+m)) = D ∧ dist (p (i+1)) (p j) = D := by
  have B := H.base h
  have hm := H.pos
  have hw : j < i + W.card := by
    have ht := H.size
    by_contra! hle
    have hj : j = i + W.card := by omega
    exact B.ne (H.walk.skip hj).symm
  constructor
  · have hr := H.walk.head H.spread B (j := i+m) (by omega) (by omega) hw
    exact top_rank H.top (H.limit _ _) (by rw [H.palette];omega)
  · have hr := H.walk.tail H.spread B (j := i+1) (by omega) (by omega) hw
    exact top_rank H.top (H.limit _ _) (by rw [H.palette];omega)

lemma opposite_of_active (i : ℕ) (hx : p i ∈ active W D) : dist (p i) (p (i+m)) = D := by
  obtain ⟨_,v,hv,hd⟩ := mem_active.mp hx
  obtain ⟨j,hij,hw,rfl⟩ := H.walk.onto i hv
  have hlt : i < j := lt_of_le_of_ne hij fun h =>
    ne_of_length hd H.positive (congrArg p h)
  have hs := H.span hlt hw hd
  have := H.size
  rcases lt_trichotomy j (i+m) with h | h | h
  · have hrev : dist (p j) (p (i+W.card)) = D := by rw [H.walk.period,dist_comm,hd]
    have h' := (H.full hrev (by omega)).2
    rw [H.walk.period,dist_comm] at h'
    rwa [show i+m = j+1 by omega]
  · rwa [← h]
  exact (H.full hd (by omega)).1

lemma odd (hw : W.card = 2*m+1) (h : p 0 ∈ active W D) : Mutual W := by
  have ht (i : ℕ) : dist (p i) (p (i+m)) = D := by
    induction i with
    | zero => exact H.opposite_of_active _ h
    | succ i ih =>
      apply H.opposite_of_active
      have hr : dist (p (i+m)) (p (i+W.card)) = D := by rw [H.walk.period,dist_comm,ih]
      have h' := (H.full hr (by omega)).2
      rw [H.walk.period] at h'
      have hr' : dist (p i) (p (i+m+1)) = D := (dist_comm _ _).trans h'
      have hk := (H.full hr' rfl).2
      exact mem_active.mpr ⟨H.walk.mem _, p (i+m+1), H.walk.mem _, hk⟩
  intro x hx
  obtain ⟨i,_,_,rfl⟩ := H.walk.onto 0 hx
  exact ⟨p (i+m),H.walk.mem _,(H.base (ht i)).ne,fun _ hz => (H.bound _ hz _
    (H.walk.mem _)).trans_eq (ht i).symm⟩

end Tight
end

section
structure EvenTight (W : Finset Pt) (P : Finset ℝ) (p : ℕ → Pt) (m : ℕ) (D t : ℝ) : Prop
    extends Tight W P p m D where
  two : 2 ≤ m
  even : W.card = 2*m
  second : t ∈ P
  lt : t < D
  cap : ∀ d ∈ P, d ≠ D → d ≤ t

variable {W : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m i j k : ℕ} {D t d : ℝ}

namespace EvenTight
variable (H : EvenTight W P p m D t)
include H

lemma near (h : m-1 ≤ rankD P d) : t ≤ d := by
  by_contra! hlt
  have := rank_step H.second hlt
  have := rank_step H.top H.lt
  have := rank_cap P D
  have := H.palette
  omega

lemma opp_symm (i : ℕ) : dist (p (i+m)) (p (i+m+m)) = dist (p i) (p (i+m)) := by
  rw [H.walk.skip (show i+m+m = i+W.card by rw [H.even]; omega),dist_comm]

lemma smaller_base (i : ℕ) (h : dist (p i) (p (i+m)) = t) :
    Base W (p i) (p (i+m)) := by
  have hm := H.two
  have hw := H.even
  have hn := (H.walk.forward i (j := m) (by omega) (by omega)).1
  have aux (j : ℕ) (h' : dist (p j) (p (j+m)) = t) (z : Pt) (hz : z ∈ W) :
      dist (p j) z ≤ t := by
    by_cases he : p j = z
    · rw [he,dist_self]; exact (H.spread.positive _ H.second).le
    apply H.cap _ (H.spread.cover _ (H.walk.mem _) _ hz he)
    intro hD
    have hd := H.opposite_of_active j (mem_active.mpr ⟨H.walk.mem _,z,hz,hD⟩)
    exact H.lt.ne (h'.symm.trans hd)
  refine ⟨H.walk.held,H.walk.mem _,H.walk.mem _,hn,?_,?_⟩
  · rw [h]; exact aux i h
  · rw [h]; exact aux (i+m) ((H.opp_symm i).trans h)

lemma near_side (B : Base W (p i) (p (i+m))) : t ≤ dist (p (i+1)) (p (i+m)) := by
  have hm := H.two
  have hw := H.even
  have hr := H.walk.tail H.spread B (j := i+1) (by omega) (by omega) (by omega)
  exact H.near (by omega)

lemma advance (B : Base W (p i) (p (i+m))) :
    2*t < dist (p i) (p (i+m)) + dist (p (i+1)) (p (i+1+m)) := by
  have hm := H.two
  have hw := H.even
  have hl := H.near_side B
  have hb : Base W (p (i+m)) (p (i+m+m)) := by
    rw [H.walk.skip (show i+m+m = i+W.card by omega)]
    exact B.flip
  have hr := H.near_side hb
  rw [H.walk.skip (show i+m+m = i+W.card by omega),show i+m+1 = i+1+m by omega] at hr
  have hh := (H.walk.cross (i := i) (j := i+1) (k := i+m) (l := i+1+m)
    (by omega) (by omega) (by omega) (by omega)).2
  linarith only [hl,hr,hh]

lemma after_missing (h : dist (p i) (p (i+m)) = t) :
    dist (p (i+1)) (p (i+1+m)) = D := by
  have hl := H.advance (H.smaller_base i h)
  have hm := H.two
  have hw := H.even
  have hn := (H.walk.forward (i+1) (j := m) (by omega) (by omega)).1
  by_contra he
  have h' := H.cap _ (H.spread.cover _ (H.walk.mem _) _ (H.walk.mem _) hn) he
  linarith only [hl,h,h']

lemma before_gap (h : dist (p i) (p (i+m)) = D)
    (hl : dist (p (i+1)) (p (i+1+m)) < t) :
    dist (p i) (p (i+m-1)) = D := by
  have hm := H.two
  have hw := H.even
  have hs := H.palette
  have A := H.walk
  have hn := (A.forward (i+1) (j := m) (by omega) (by omega)).1
  have hr := H.spread.cover _ (A.mem _) _ (A.mem _) hn
  have hm' : 3 ≤ m := by
    have hb : 0 < rankD P (dist (p (i+1)) (p (i+1+m))) :=
      card_pos.mpr ⟨_,mem_filter.mpr ⟨hr,le_refl _⟩⟩
    have := rank_step H.second hl
    have := rank_step H.top H.lt
    have := rank_cap P D
    omega
  by_contra h₁
  have h₂ : dist (p (i+1)) (p (i+m)) ≠ D := by
    intro h'
    have he := H.opposite_of_active (i+1)
      (mem_active.mpr ⟨A.mem _,_,A.mem _,h'⟩)
    exact hl.not_ge (H.lt.le.trans_eq he.symm)
  have hh₁ := H.cap _ (H.spread.cover _ (A.mem _) _ (A.mem _)
    (A.step (i := i) (j := i+m-1) (by omega) (by omega)).1) h₁
  have hh₂ := H.cap _ (H.spread.cover _ (A.mem _) _ (A.mem _)
    (A.step (i := i+1) (j := i+m) (by omega) (by omega)).1) h₂
  have cross := (A.cross (i := i) (j := i+1) (k := i+m-1) (l := i+m)
    (by omega) (by omega) (by omega) (by omega)).2
  rw [dist_comm (p (i+m)) (p i)] at cross
  have hd := H.advance (H.base h)
  have ht := A.interior H.spread (H.base h) (j := i+1) (k := i+m-1)
    (by omega) (by omega) (by omega) (by omega)
  have hlt : dist (p (i+1)) (p (i+m-1)) < dist (p (i+1)) (p (i+1+m)) := by
    linarith only [hh₁,hh₂,cross,hd]
  exact hl.not_ge (H.near (by have := rank_step hr hlt; omega))

end EvenTight
end

section
variable {W : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m i j k : ℕ}
    {D t r : ℝ} {v : Pt}

section
namespace EvenTight
variable (H : EvenTight W P p m D t)
include H

lemma after_top (h : dist (p i) (p (i+m)) = D) :
    t ≤ dist (p (i+1)) (p (i+1+m)) := by
  by_contra! hl
  have hm := H.two
  have hw := H.even
  have h₁ := H.before_gap h hl
  have hl' : dist (p (i+m+1)) (p (i+m+1+m)) < t := by
    rw [show i+m+1=i+1+m by omega,H.opp_symm]
    exact hl
  have h₂ := H.before_gap ((H.opp_symm i).trans h) hl'
  have h₃ := (H.walk.cross (i := i) (j := i+m-1) (k := i+m) (l := i+m+m-1)
    (by omega) (by omega) (by omega) (by omega)).1
  linarith only [h₁,h₂,h₃,h,H.limit (i+m-1) (i+m+m-1)]

lemma either_length (h : p 0 ∈ active W D) (i : ℕ) :
    dist (p i) (p (i+m)) = D ∨ dist (p i) (p (i+m)) = t := by
  induction i with
  | zero => exact Or.inl (H.opposite_of_active _ h)
  | succ i ih =>
    rcases ih with hd | ht
    · by_cases h' : dist (p (i+1)) (p (i+1+m)) = D
      · exact Or.inl h'
      have hm := H.two
      have hw := H.even
      have hn := (H.walk.forward (i+1) (j := m) (by omega) (by omega)).1
      exact Or.inr (le_antisymm (H.cap _ (H.spread.cover _ (H.walk.mem _) _
        (H.walk.mem _) hn) h') (H.after_top hd))
    · exact Or.inl (H.after_missing ht)

lemma all_paired (h : p 0 ∈ active W D) : Mutual W := by
  intro x hx
  obtain ⟨i,_,_,rfl⟩ := H.walk.onto 0 hx
  have B : Base W (p i) (p (i+m)) := (H.either_length h i).elim H.base (H.smaller_base _)
  refine ⟨p (i+m),B.right,B.ne,?_⟩
  intro z hz
  rw [dist_comm z]
  exact B.right_le hz

end EvenTight

lemma Held.mutual (H : Held W) (hW : 2 ≤ W.card) (S : Spread W P)
    (h : 2 * P.card ≤ W.card) : Mutual W := by
  obtain ⟨x,y,B,hmax⟩ := H.base hW
  obtain ⟨p,A,hp⟩ := H.walk hW B.left
  let D := dist x y
  have hD : D ∈ P := S.cover _ B.left _ B.right B.ne
  have T : Tight W P p P.card D := ⟨A,S,rfl,h,hD,hmax⟩
  have ht : p 0 ∈ active W D := by
    rw [hp]
    exact mem_active.mpr ⟨B.left,y,B.right,rfl⟩
  have hw := T.range
  rcases h.eq_or_lt with h | h
  · by_cases hm : 2 ≤ P.card
    · have hne : (P.erase D).Nonempty := by rw [← card_pos,card_erase_of_mem hD]; omega
      let t := (P.erase D).max' hne
      obtain ⟨htD,htP⟩ := mem_erase.mp (show t ∈ P.erase D from max'_mem _ _)
      by_cases hlt : t < D
      · have E : EvenTight W P p P.card D t :=
          ⟨T,hm,h.symm,htP,hlt,fun _ hd hne => le_max' _ _ (mem_erase.mpr ⟨hne,hd⟩)⟩
        exact E.all_paired ht
      have hlt' : D < t := lt_of_le_of_ne (le_of_not_gt hlt) htD.symm
      have hw' : W.card ≤ 2 * (P.erase t).card + 1 := by
        apply H.altman
        refine ⟨fun _ hd => S.positive _ (mem_erase.mp hd).2,?_⟩
        exact fun _ ha _ hb hn => mem_erase.mpr
          ⟨((hmax _ ha _ hb).trans_lt hlt').ne,S.cover _ ha _ hb hn⟩
      rw [card_erase_of_mem htP] at hw'
      omega
    have hc : W.card = 2 := by omega
    have he : W = {x,y} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨B.left,singleton_subset_iff.mpr B.right⟩)
      (by rw [hc,card_pair B.ne])).symm
    intro a ha
    rw [he] at ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨y,B.right,B.ne,fun _ hz => hmax _ hz _ B.right⟩
    have hh := mem_singleton.mp ha
    rw [hh]
    exact ⟨x,B.left,B.ne.symm,fun _ hz => (hmax _ hz _ B.left).trans_eq (dist_comm _ _)⟩
  · exact T.odd (by omega) ht

lemma Mutual.arc_limit (M : Mutual W) (hr : 0 < r)
    (h : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ r) (hv : v ∉ W) : (shell W v r).card ≤ 2 := by
  apply arc_bound hr v
  · exact fun _ ha _ hb => h _ (shell_sub ha) _ (shell_sub hb)
  · exact fun _ hz => (mem_shell.mp hz).2
  intro z hz
  obtain ⟨u,hu,_,ht⟩ := M _ (shell_sub hz)
  refine ⟨u,fun e => hv (e ▸ hu),h _ hu _ (shell_sub hz),?_⟩
  intro x hx
  rw [dist_comm u x,dist_comm u z]
  exact ht _ (shell_sub hx)
end
end

section
variable {V W : Finset Pt} {x u a b c : Pt} {r : ℝ}

section

def supported (W : Finset Pt) (x : Pt) (r : ℝ) (a : Pt) : Prop :=
  dist x a = r ∧ ∃ u : Pt, u ≠ x ∧ dist u a = r ∧ ∀ z ∈ W, dist u z ≤ r

lemma supported_turn (hr : 0 < r) (ha : supported W x r a) (hb : b ∈ W)
    (hxb : dist x b = r) (hab : a ≠ b) : turn x a b ≠ 0 := by
  obtain ⟨hxa,u,hne,hua,hu⟩ := ha
  intro ht
  have h := coords x a b
  rw [hxa,hxb,ht] at h
  have hh : along x a b ^ 2 = (r^2)^2 := by nlinarith only [h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h' | h'
  · apply hab
    apply coord_inj (ne_of_length hxa hr)
    · rw [along_last,hxa,h']
    rw [turn_last,ht]
  · have hh := along_eq x a b
    rw [h',hxa,hxb] at hh
    have he := antipodal_eq hxa hxb (by linarith only [hh])
    have e : dist u a ^ 2 + dist u b ^ 2 = 2*dist u x ^ 2 + 2*dist x a ^ 2 := by
      rw [he]
      simp only [dist_sq_pt,PiLp.add_apply,PiLp.sub_apply]
      ring
    rw [hua,hxa] at e
    nlinarith only [e,(sq_le_sq₀ dist_nonneg hr.le).mpr (hu _ hb),
      sq_pos_of_pos (dist_pos.mpr hne)]

lemma middle_contact (hr : 0 < r)
    (ha : a ∈ W) (hc : c ∈ W) (hxa : dist x a = r) (hxc : dist x c = r)
    (hb : supported W x r b) (hab : 0 < turn x a b) (hbc : 0 < turn x b c) : False := by
  obtain ⟨hxb,u,hne,hub,hu⟩ := hb
  have hb₁ := along_eq x b a
  have hb₂ := along_eq x b c
  rw [hxa,hxb] at hb₁
  rw [hxc,hxb] at hb₂
  have hp₁ : along x b a < r^2 := by
    linarith only [hb₁,sq_pos_of_pos (dist_pos.mpr (positive_turn_ne hab).2.2.symm)]
  have hp₂ : along x b c < r^2 := by
    linarith only [hb₂,sq_pos_of_pos (dist_pos.mpr (positive_turn_ne hbc).2.2)]
  have hm := area_relation x b a b c
  rw [along_last,hxb] at hm
  have hi : turn x a c < turn x a b + turn x b c := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
    nlinarith only [hm,mul_lt_mul_of_pos_left hp₁ hbc,mul_lt_mul_of_pos_left hp₂ hab]
  have hl := along_eq x u b
  rw [hub,hxb] at hl
  have hpos : 0 < along x u b := by
    linarith only [hl,sq_pos_of_pos (dist_pos.mpr hne.symm)]
  have hall (z : Pt) (hz : z ∈ W) (hxz : dist x z = r) : along x u b ≤ along x u z := by
    have hz' := along_eq x u z
    rw [hxz] at hz'
    linarith only [hz',hl,(sq_le_sq₀ dist_nonneg hr.le).mpr (hu z hz)]
  nlinarith only [area_relation x u a b c, mul_lt_mul_of_pos_right hi hpos,
    mul_le_mul_of_nonneg_left (hall a ha hxa) hbc.le,
    mul_le_mul_of_nonneg_left (hall c hc hxc) hab.le]

lemma supported_bound (hr : 0 < r) (hh : ∀ a ∈ W, supported W x r a) :
    W.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three h
  have dir (u v : Pt) (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) :
      0 < turn x u v ∨ 0 < turn x v u := by
    rw [turn_swap x v u,neg_pos]
    exact (supported_turn hr (hh _ hu) hv (hh _ hv).1 hne).lt_or_gt.symm
  have no (u v w : Pt) (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W)
      (huv : 0 < turn x u v) (hvw : 0 < turn x v w) : False :=
    middle_contact hr hu hw (hh _ hu).1 (hh _ hw).1 (hh _ hv) huv hvw
  rcases dir a b ha hb hab with h | h
  · rcases dir b c hb hc hbc with k | k
    · exact no a b c ha hb hc h k
    rcases dir a c ha hc hac with l | l
    · exact no a c b ha hc hb l k
    exact no c a b hc ha hb l h
  · rcases dir a c ha hc hac with k | k
    · exact no b a c hb ha hc h k
    rcases dir b c hb hc hbc with l | l
    · exact no b c a hb hc ha l k
    exact no c b a hc hb ha l h
end
end

section
variable {X A B C V W : Finset Pt} {x y a b : Pt} {d s D : ℝ}

section
def heavy (A B : Finset Pt) (d : ℝ) : Finset Pt :=
  A.filter fun a => 2 ≤ (shell B a d).card

def linked (A B : Finset Pt) (d : ℝ) : Finset Pt :=
  A.filter fun a => ∃ b ∈ B, dist a b = d

lemma heavy_sub : heavy A B d ⊆ A := filter_subset _ _
lemma linked_sub : linked A B d ⊆ A := filter_subset _ _
@[simp] lemma mem_heavy : a ∈ heavy A B d ↔ a ∈ A ∧ 2 ≤ (shell B a d).card := mem_filter
@[simp] lemma mem_linked : a ∈ linked A B d ↔ a ∈ A ∧ ∃ b ∈ B, dist a b = d := mem_filter

lemma between_sum (A B C : Finset Pt) (d : ℝ) (h : C ⊆ A) :
    betweenCount A B d = betweenCount (A \ C) B d + betweenCount C B d := by
  exact (sum_sdiff h).symm

lemma between_restrict (A B : Finset Pt) (d : ℝ) :
    betweenCount A B d = betweenCount (linked A B d) B d := by
  symm
  unfold betweenCount
  refine sum_subset linked_sub ?_
  intro x hx h
  apply card_eq_zero.mpr
  ext z
  simp only [notMem_empty,iff_false]
  intro hz
  exact h (mem_linked.mpr ⟨hx,z,(mem_shell.mp hz)⟩)

lemma bound_between {k : ℕ} (h : ∀ a ∈ A, (shell B a d).card ≤ k) :
    betweenCount A B d ≤ A.card * k := by
  have h' := sum_le_sum (s := A) (g := fun _ => k) h
  simpa only [betweenCount,sum_const,smul_eq_mul] using h'

lemma heavy_cap (hd : 0 < d) (h : ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ d)
    (_ha : a ∈ A) : (shell (heavy B A d) a d).card ≤ 2 := by
  apply supported_bound hd
  intro z hz
  obtain ⟨hz,haz⟩ := mem_shell.mp hz
  obtain ⟨hzB,hdz⟩ := mem_heavy.mp hz
  have hpos : 0 < ((shell A z d).erase a).card := by rw [card_erase_eq_ite];split <;> omega
  obtain ⟨u,hu⟩ := card_pos.mp hpos
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  obtain ⟨hu,hu'⟩ := mem_shell.mp hu
  exact ⟨haz,u,hne,(dist_comm _ _).trans hu',
    fun _ hv => h _ hu _ (heavy_sub (shell_sub hv))⟩

lemma light_cap (A B : Finset Pt) (d : ℝ) (h : C ⊆ B) :
    betweenCount (A \ heavy A B d) C d ≤ A.card - (heavy A B d).card := by
  have hh (a : Pt) (ha : a ∈ A \ heavy A B d) : (shell C a d).card ≤ 1 := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    have hh : ¬2 ≤ (shell B a d).card := fun he => hn (mem_heavy.mpr ⟨ha,he⟩)
    exact (card_le_card (filter_subset_filter _ h)).trans (Nat.le_of_lt_succ (lt_of_not_ge hh))
  have h' := bound_between hh
  rwa [Nat.mul_one,card_sdiff_of_subset heavy_sub] at h'

theorem bicolor (hd : 0 < d) (h : ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ d) :
    betweenCount A B d ≤ A.card + B.card := by
  let U := heavy A B d
  let V := heavy B A d
  have hU : U ⊆ A := heavy_sub
  have hV : V ⊆ B := heavy_sub
  have h' : ∀ b ∈ B, ∀ a ∈ A, dist b a ≤ d :=
    fun _ hb _ ha => (dist_comm _ _).trans_le (h _ ha _ hb)
  have h₁ : betweenCount U V d ≤ U.card*2 :=
    bound_between fun _ ha => heavy_cap hd h (hU ha)
  have h₂ : betweenCount V U d ≤ V.card*2 :=
    bound_between fun _ hb => heavy_cap hd h' (hV hb)
  have hl : betweenCount (A \ U) B d ≤ A.card - U.card := light_cap _ _ _ Subset.rfl
  have hk : betweenCount (B \ V) U d ≤ B.card - V.card := light_cap _ _ _ hU
  rw [between_sum _ _ U _ hU,between_comm U B,between_sum _ _ V _ hV]
  rw [between_comm U V] at h₁
  have := card_le_card hU
  have := card_le_card hV
  omega

def centers (X : Finset Pt) (D s : ℝ) :=
  linked (active X D) (rim X D s) s

lemma centers_sub : centers X D s ⊆ active X D := linked_sub

namespace Top
variable (T : Top X D s)
include T

lemma split_s :
    distMult X s = distMult (active X D) s + distMult (rest X D) s +
      betweenCount (centers X D s) (rim X D s) s := by
  rw [T.decomposition]
  have h : betweenCount (active X D) (rest X D) s =
      betweenCount (active X D) (rim X D s) s := by
    apply sum_congr rfl
    intro v hv
    congr 1
    ext z
    simp only [mem_shell,mem_rim]
    exact ⟨fun h => ⟨⟨h.1,mem_active.mpr
      ⟨rest_sub h.1,v,active_sub hv,(dist_comm _ _).trans h.2⟩⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [h,between_restrict]
  rfl

lemma no_inner_budget (h : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s) :
    X.card + 1 ≤ distMult (active X D) s + (centers X D s).card + (rim X D s).card := by
  have hm := T.many
  rw [T.split_s,empty_mult T.positive h] at hm
  have hc : betweenCount (centers X D s) (rim X D s) s ≤
      (centers X D s).card + (rim X D s).card := bicolor T.positive
    fun _ hv _ hw => (dist_comm _ _).trans_le (T.rest_limit (rim_sub hw) (active_sub (centers_sub hv)))
  omega

lemma rim_surplus {B' : Finset ℝ} (hh : distMult (active X D) s + 2 * (centers X D s).card ≤ X.card)
    (h : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s)
    (sp : Spread (rim X D s) B') : (rim X D s).card < 2 * B'.card := by
  by_contra! hle
  have hm : ∀ v ∈ centers X D s, (shell (rim X D s) v s).card ≤ 2 := by
    intro v hv
    have h' : (shell (rim X D s) v s).card ≤ (rim X D s).card := card_le_card shell_sub
    by_cases hw : 2 ≤ (rim X D s).card
    · exact (T.rim_held.mutual hw sp hle).arc_limit T.positive (fun _ ha _ hb =>
        T.rest_limit (rim_sub ha) (rim_subset hb)) (active_rim_out (centers_sub hv))
    omega
  have he := T.many
  rw [T.split_s,empty_mult T.positive h] at he
  have hcap := bound_between hm
  omega

end Top
end
end

section
variable {X V W : Finset Pt} {D s d : ℝ} {a b c x y z : Pt}

section
lemma mem_pin (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) : a ∈ active X D :=
  mem_active.mpr ⟨ha,b,hb,h⟩

lemma mem_pin' (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) : b ∈ active X D :=
  mem_pin hb ha ((dist_comm _ _).trans h)

lemma cap_mult {k : ℕ} (hp : 0 < d) (h : ∀ a ∈ V, (shell V a d).card ≤ k) :
    2 * distMult V d ≤ V.card*k := by
  have hl : 2 * distMult V d = betweenCount V V d := two_mul_edgeCount_eq_sum_deg V d hp
  rw [hl]
  exact bound_between h

lemma Bad.endpoints (H : Bad X D) : 4 ≤ (active X D).card := by
  obtain ⟨a,b,c,d,B⟩ := H.disjoint
  have h : ({a,b,c,d} : Finset Pt) ⊆ active X D := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_pin B.ha B.hb B.ab,mem_pin' B.ha B.hb B.ab,
      mem_pin B.hc B.hd B.cd,mem_pin' B.hc B.hd B.cd⟩
  have := card_le_card h
  simpa [B.ac,B.ad,B.bc,B.bd,ne_of_length B.ab H.pos,ne_of_length B.cd H.pos] using this

lemma Bad.lens (H : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (h : dist a b = D) :
    Lens X (active X D) D a b :=
  ⟨H.pos,active_sub,mem_pin ha hb h,mem_pin' ha hb h,h,fun _ hu => H.bound _ (active_sub hu),
    fun _ hu => (mem_active.mp hu).2⟩

lemma Bad.held (H : Bad X D) : Held (active X D) := by
  intro a ha
  obtain ⟨_,b,hb,h⟩ := mem_active.mp ha
  exact ⟨b,fun _ hz => (H.bound _ (active_sub hz) _ hb).trans_eq h.symm⟩

lemma Bad.two (H : Bad X D) (hd : 0 < d) (hlt : d < D) (ha : a ∈ active X D) :
    (shell (active X D) a d).card ≤ 2 := by
  obtain ⟨ha,b,hb,h⟩ := mem_active.mp ha
  exact (H.lens ha hb h).two_small hd hlt

lemma Bad.limit (H : Bad X D) (hd : 0 < d) (hlt : d < D) :
    distMult (active X D) d ≤ (active X D).card := by
  have := cap_mult hd (fun _ ha => H.two hd hlt ha)
  omega

lemma Bad.off (H : Bad X D) (hd : d ∈ distSet X) (hne : d ≠ D) :
    ∃ x ∈ rest X D, ∃ y ∈ X, dist x y = d := by
  by_contra! hn
  have hm := H.frequent _ hd hne
  have hp := pos_of_mem_distSet hd
  have hl := H.limit hp (lt_of_le_of_ne (H.le hd) hne)
  have he : betweenCount (active X D) (rest X D) d = 0 := by
    rw [between_comm]
    apply sum_eq_zero
    intro x hx
    apply card_eq_zero.mpr
    ext u
    simp only [mem_shell,notMem_empty,iff_false]
    exact fun h => hn _ hx _ (active_sub h.1) h.2
  have he' := empty_mult hp (X := rest X D) (fun _ hx _ hy => hn _ hx _ (rest_sub hy))
  have hf : distMult X d = distMult (active X D) d + distMult (rest X D) d +
      betweenCount (active X D) (rest X D) d := split_mult active_sub hp
  have := card_rest X D
  omega

lemma Top.rim_nonempty (T : Top X D s) : (rim X D s).Nonempty := by
  obtain ⟨x,hx,y,hy,h⟩ := T.off T.runner T.gap.ne
  exact ⟨x,mem_rim.mpr ⟨hx,mem_pin (rest_sub hx) hy h⟩⟩
end
end

section
variable {X : Finset Pt} {a b c d z : Pt} {D s : ℝ}

section
lemma twin_hex (hs : 0 < s) (h : s < D)
    (ha : dist z a = s) (hb : dist z b = s) (hc : dist z c = s) (hd : dist z d = s)
    (hab : dist a b = s) (hac : dist a c = s) (had : dist a d = D)
    (hbc : b ≠ c) (hu : dist b c ≤ D)
    (hdb : dist d b = s ∨ dist d b = D) (hdc : dist d c = s ∨ dist d c = D) : False := by
  have e := circles_unique_pair (ne_of_length ha hs) hs hbc hb hc hab hac ha
  have arc := arc_formula hbc ((dist_comm _ _).trans hab) hac
    ((dist_comm _ _).trans hb) ((dist_comm _ _).trans ha) ((dist_comm _ _).trans hc)
  have ht := mul_left_cancel₀ (sq_pos_of_pos hs).ne'
    (show s^2 * (4*s^2 - dist b c^2) = s^2 * s^2 by rw [arc,sq (s^2)])
  have e' : dist d b ^ 2 + dist d c ^ 2 + dist z a ^ 2 =
      dist d a ^ 2 + dist d z ^ 2 + dist z b ^ 2 + dist a b ^ 2 := by
    rw [e]
    simp only [dist_sq_pt,PiLp.sub_apply,PiLp.add_apply]
    ring
  rw [ha,dist_comm d a,had,dist_comm d z,hd,hb,hab] at e'
  have hlo := (sq_le_sq₀ dist_nonneg (hs.trans h).le).mpr hu
  have hgap := (sq_lt_sq₀ hs.le (hs.trans h).le).mpr h
  rcases hdb with hdb|hdb <;> rcases hdc with hdc|hdc <;>
    rw [hdb,hdc] at e' <;> linarith only [hlo,hgap,ht,e',sq_pos_of_pos hs]

lemma Top.smaller_nonempty (T : Top X D s) : (smaller X D s).Nonempty := by
  by_contra hn
  have cover (a : Pt) (ha : a ∈ X) (b : Pt) (hb : b ∈ X) (hne : a ≠ b) :
      dist a b = s ∨ dist a b = D := by
    by_contra! hd
    exact hn ⟨_,mem_smaller.mpr ⟨hd.1,hd.2,realize ha hb hne⟩⟩
  have rad (z : Pt) (hz : z ∈ rest X D) (a : Pt) (ha : a ∈ X) (hza : z ≠ a) :
      dist z a = s := (cover z (rest_sub hz) a ha hza).resolve_right
        ((T.rest_limit hz ha).trans_lt T.gap).ne
  obtain ⟨z,hz⟩ := T.rim_nonempty
  have hzr := rim_sub hz
  have hzX := rest_sub hzr
  let V := X.erase z
  have hV : V ⊆ X := erase_subset _ _
  have hs := T.size
  have hv : 4 ≤ V.card := by unfold V; rw [card_erase_of_mem hzX];omega
  have hit (a : Pt) (ha : a ∈ V) := rad z hzr a (hV ha) (mem_erase.mp ha).1.symm
  have hall : V ⊆ active X D := by
    intro a ha
    by_contra ha'
    have hr := mem_rest.mpr ⟨hV ha,ha'⟩
    have hh := circles_bound (mem_erase.mp ha).1
      (fun x (hx : x ∈ V.erase a) => rad a hr x (hV (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm)
      (fun x hx => hit x (mem_erase.mp hx).2)
    rw [card_erase_of_mem ha] at hh
    omega
  have uniquely (a : Pt) (ha : a ∈ V) (b : Pt) (hb : b ∈ V) (hab : dist a b = s)
      (c : Pt) (hc : c ∈ V) (hbc : b ≠ c) (hca : a ≠ c) : dist a c = D := by
    apply (cover a (hV ha) c (hV hc) hca).resolve_left
    intro hac
    obtain ⟨d,hd,had⟩ := active_support (hall ha)
    have hd' : d ∈ V := mem_erase.mpr ⟨fun e => active_out hd (e.symm ▸ hzr),active_sub hd⟩
    exact twin_hex T.positive T.gap (hit _ ha) (hit _ hb) (hit _ hc) (hit _ hd')
      hab hac had hbc (T.bound _ (hV hb) _ (hV hc))
      (cover _ (hV hd') _ (hV hb) (fun e => T.gap.ne (hab.symm.trans (e ▸ had))))
      (cover _ (hV hd') _ (hV hc) (fun e => T.gap.ne (hac.symm.trans (e ▸ had))))
  have ep : ∃ a ∈ V, ∃ b ∈ V, dist a b = s := by
    by_contra! h
    have he := empty_mult T.positive h
    have eq : distMult X s = distMult V s + (shell V z s).card := mult_add hzX T.positive
    have hc : (shell V z s).card ≤ X.card := card_le_card (shell_sub.trans hV)
    have := T.many
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := ep
  have hab' := ne_of_length hab T.positive
  have hsub : (V.erase a).erase b ⊆ shell X a D ∩ shell X b D := by
    intro c hc
    obtain ⟨hcb,hc⟩ := mem_erase.mp hc
    obtain ⟨hca,hc⟩ := mem_erase.mp hc
    exact mem_inter.mpr ⟨mem_shell.mpr ⟨hV hc,uniquely a ha b hb hab c hc hcb.symm hca.symm⟩,
      mem_shell.mpr ⟨hV hc,uniquely b hb a ha ((dist_comm _ _).trans hab) c hc hca.symm hcb.symm⟩⟩
  have hi := (card_le_card hsub).trans (triangle_pair hab ((dist_comm _ _).trans (hit _ ha))
    ((dist_comm _ _).trans (hit _ hb)) (fun _ hy => T.bound _ hzX _ hy) T.positive)
  rw [card_erase_of_mem (mem_erase.mpr ⟨hab'.symm,hb⟩),card_erase_of_mem ha] at hi
  omega

theorem Bad.seven (B : Bad X D) : 7 ≤ X.card := by
  obtain ⟨s,T⟩ := B.top
  have := card_pos.mpr T.smaller_nonempty
  have := T.smaller_card
  have := B.palette
  omega

theorem first_six (hlo : 5 ≤ X.card) (hhi : X.card ≤ 6) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨_,B⟩ := bad_of_failure hlo h
  exact (Nat.not_le_of_gt B.seven) hhi
end
end

section

structure Zig (X : Finset Pt) (r : ℝ) (x a b y : Pt) : Prop where
  hx : x ∈ X
  ha : a ∈ X
  hb : b ∈ X
  hy : y ∈ X
  ax : dist a x = r
  ab : dist a b = r
  by' : dist b y = r
  xb : x ≠ b
  ay : a ≠ y
  side : turn a b x * turn a b y ≤ 0

variable {X : Finset Pt} {r : ℝ} {x a b y : Pt}

lemma angular_choice (a b c d : Pt) :
    turn a b c * turn a b d ≤ 0 ∨ turn a c b * turn a c d ≤ 0 ∨
    turn a d b * turn a d c ≤ 0 := by
  rw [turn_swap a c b,turn_swap a d b,turn_swap a d c]
  by_contra! h
  rcases mul_pos_iff.mp h.1 with h₁ | h₁
  · rcases mul_pos_iff.mp h.2.1 with h₂ | h₂
    · linarith [h₁.1,h₂.1]
    rcases mul_pos_iff.mp h.2.2 with h₃ | h₃
    · linarith [h₁.2,h₃.1]
    linarith [h₂.2,h₃.2]
  rcases mul_pos_iff.mp h.2.1 with h₂ | h₂
  · rcases mul_pos_iff.mp h.2.2 with h₃ | h₃
    · linarith [h₂.2,h₃.2]
    linarith [h₁.2,h₃.1]
  linarith [h₁.1,h₂.1]

lemma make_zig (hp : 0 < r) (hm : X.card < distMult X r)
    (hc : ∀ p ∈ X, 1 < (shell X p r).card) : ∃ x a b y, Zig X r x a b y := by
  obtain ⟨a,ha,h⟩ := deg_three hp hm
  obtain ⟨b,hb,c,hc',d,hd,hbc,hbd,hcd⟩ := choose_three h
  have make (u v w : Pt) (hu : u ∈ shell X a r) (hv : v ∈ shell X a r)
      (hw : w ∈ shell X a r) (huv : u ≠ v) (huw : u ≠ w)
      (hside : turn a u v * turn a u w ≤ 0) : ∃ x a b y, Zig X r x a b y := by
    obtain ⟨hu,hau⟩ := mem_shell.mp hu
    have hpos : 0 < ((shell X u r).erase a).card := by
      have := hc _ hu
      rw [card_erase_eq_ite]
      split <;> omega
    obtain ⟨y,hy⟩ := card_pos.mp hpos
    obtain ⟨hya,hy⟩ := mem_erase.mp hy
    obtain ⟨hy,huy⟩ := mem_shell.mp hy
    by_cases he : turn a u v * turn a u y ≤ 0
    · exact ⟨v,a,u,y,shell_sub hv,ha,hu,hy,(mem_shell.mp hv).2,hau,huy,huv.symm,hya.symm,he⟩
    have he' : turn a u w * turn a u y ≤ 0 := by
      by_contra! ht
      have hh := mul_pos (lt_of_not_ge he) ht
      rw [mul_mul_mul_comm, ← sq] at hh
      exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg hside (sq_nonneg _))
    exact ⟨w,a,u,y,shell_sub hw,ha,hu,hy,(mem_shell.mp hw).2,hau,huy,huw.symm,hya.symm,he'⟩
  rcases angular_choice a b c d with h | h | h
  · exact make b c d hb hc' hd hbc hbd h
  · exact make c b d hc' hb hd hbc.symm hcd h
  exact make d b c hd hb hc' hbd.symm hcd.symm h

theorem frequent_zig (hp : 0 < r) (hm : X.card < distMult X r) :
    ∃ x a b y, Zig X r x a b y := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hc : ∀ p ∈ X, 1 < (shell X p r).card
    · exact make_zig hp hm hc
    push Not at hc
    obtain ⟨p,hpX,hc⟩ := hc
    rw [mult_add hpX hp,shell_erase hp] at hm
    have he := card_erase_add_one hpX
    obtain ⟨x,a,b,y,Z⟩ := ih (X.erase p) (erase_ssubset hpX) (by omega)
    exact ⟨x,a,b,y,erase_subset _ _ Z.hx,erase_subset _ _ Z.ha,erase_subset _ _ Z.hb,
      erase_subset _ _ Z.hy,Z.ax,Z.ab,Z.by',Z.xb,Z.ay,Z.side⟩
end

section
variable {X : Finset Pt} {r D s δ : ℝ} {x a b y : Pt}

section
lemma zig_algebra {R A B T u v : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hB : 0 < B) (hu : u^2 = A*(4*R-A))
    (hv : v^2 = B*(4*R-B)) (ht : 2*R*(T-R) = A*B-u*v) (hs : u*v ≤ 0)
    (hle : A ≤ B) : R + 2 * A ≤ T := by
  have h' : 0 ≤ 4*R-B := nonneg_of_mul_nonneg_right ((sq_nonneg v).trans_eq hv) hB
  have h : (A*(4*R-B))^2 ≤ (u*v)^2 := by
    rw [mul_pow u v,hu,hv]
    have hh : A*(4*R-B) ≤ B*(4*R-A) := by nlinarith only [mul_le_mul_of_nonneg_left hle hR.le]
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le h')]
  have h₁ : A*(4*R-B) ≤ -(u*v) := by
    apply (sq_le_sq₀ (mul_nonneg hA.le h') (neg_nonneg.mpr hs)).mp
    rwa [neg_sq]
  apply le_of_mul_le_mul_left _ hR
  linarith only [ht,h₁]

lemma Zig.symm (Z : Zig X r x a b y) : Zig X r y b a x := by
  refine ⟨Z.hy,Z.hb,Z.ha,Z.hx,Z.by',(dist_comm _ _).trans Z.ab,Z.ax,Z.ay.symm,Z.xb.symm,?_⟩
  rw [turn_rev b a y,turn_rev b a x,neg_mul_neg,mul_comm]
  exact Z.side

lemma Zig.gap_aux (Z : Zig X r x a b y) (hp : 0 < r) (hle : dist b x ≤ dist a y) :
    r^2 + 2 * dist b x ^ 2 ≤ dist x y ^ 2 := by
  have e₁ := along_eq a b x
  have e₂ := along_eq a b y
  rw [Z.ab,Z.ax] at e₁
  rw [Z.ab,Z.by'] at e₂
  have h₁ : along a b x = r^2 - dist b x^2/2 := by linarith only [e₁]
  have h₂ : along a b y = dist a y^2/2 := by linarith only [e₂]
  have f₁ := coords a b x
  have f₂ := coords a b y
  have f₃ := coords_dist a b x y
  rw [Z.ab,Z.ax,h₁] at f₁
  rw [Z.ab,h₂] at f₂
  rw [Z.ab,h₁,h₂] at f₃
  apply zig_algebra (u := 2*turn a b x) (v := 2*turn a b y) (sq_pos_of_pos hp)
    (sq_pos_of_pos (dist_pos.mpr Z.xb.symm)) (sq_pos_of_pos (dist_pos.mpr Z.ay)) _ _ _ _
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle)
  · linarith only [f₁]
  · linarith only [f₂]
  · linarith only [f₁,f₂,f₃]
  linarith only [Z.side]

lemma Zig.gap (Z : Zig X r x a b y) (hp : 0 < r) (hδ : 0 < δ)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → δ ≤ dist a b) : r^2 + 2 * δ^2 ≤ dist x y ^ 2 := by
  rcases le_total (dist b x) (dist a y) with hl | hl
  · linarith only [Z.gap_aux hp hl,(sq_le_sq₀ hδ.le dist_nonneg).mpr (h _ Z.hb _ Z.hx Z.xb.symm)]
  have hl' := Z.symm.gap_aux hp hl
  rw [dist_comm y x] at hl'
  linarith only [hl',(sq_le_sq₀ hδ.le dist_nonneg).mpr (h _ Z.ha _ Z.hy Z.ay)]

lemma Top.step_gap (T : Top X D s) (hδ : 0 < δ)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → δ ≤ dist a b) : s^2 + 2*δ^2 ≤ D^2 := by
  obtain ⟨_,_,_,_,Z⟩ := frequent_zig T.positive T.many
  exact (Z.gap T.positive hδ h).trans ((sq_le_sq₀ dist_nonneg T.pos.le).mpr
    (T.bound _ Z.hx _ Z.hy))
end
end

section
variable {X : Finset Pt} {D s : ℝ} {a b c d x y z : Pt}

section
lemma four_sq (a b c d : Pt) :
    dist a b ^ 2 + dist c d ^ 2 + dist (a+b) (c+d) ^ 2 =
      dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 := by
  simp only [dist_sq_pt, PiLp.add_apply]
  ring

lemma four_le (a b c d : Pt) :
    dist a b ^ 2 + dist c d ^ 2 ≤
      dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 := by
  linarith only [four_sq a b c d, sq_nonneg (dist (a+b) (c+d))]

lemma diagonals_eq (h : a+b = c+d) : dist a c = dist b d := by
  have he : a-c = d-b := sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm d c,h])
  rw [dist_eq_norm,he,← dist_eq_norm,dist_comm]

lemma sq_cap (h : dist a b ≤ s) : dist a b ^ 2 ≤ s ^ 2 :=
  (sq_le_sq₀ dist_nonneg (dist_nonneg.trans h)).mpr h

lemma Top.push_three (T : Top X D s) (h : 3*s^2 ≤ D^2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = D) (hcd : dist c d = D)
    (had : dist a d ≤ s) (hbc : dist b c ≤ s) (hbd : dist b d ≤ s) : False := by
  have he := four_sq a b c d
  rw [hab,hcd] at he
  have hu := sq_cap (T.bound _ ha _ hc)
  have hz : dist (a+b) (c+d) ^ 2 = 0 := by
    linarith only [he,hu,h,sq_cap had,sq_cap hbc,sq_cap hbd,sq_nonneg (dist (a+b) (c+d))]
  have hd' := diagonals_eq (dist_eq_zero.mp (sq_eq_zero_iff.mp hz))
  rw [hd'] at he
  linarith only [he,h,sq_cap had,sq_cap hbc,sq_cap hbd,hz,sq_pos_of_pos T.positive]

lemma Top.force_pair (T : Top X D s) (h : 3*s^2 ≤ D^2)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = D) (hcd : dist c d = D)
    (hbc : dist b c ≤ s) (hbd : dist b d ≤ s) : dist a c = D ∧ dist a d = D := by
  constructor
  · by_contra hn
    exact T.push_three h ha hb hd hc hab ((dist_comm _ _).trans hcd)
      (T.cap _ ha _ hc hn) hbd hbc
  by_contra hn
  exact T.push_three h ha hb hc hd hab hcd (T.cap _ ha _ hd hn) hbc hbd

lemma common_max (h : ∀ z ∈ X, dist c z ≤ D) (hp : 0 < D)
    (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D) (hc : c ∈ X)
    (hx : x ∈ X) (hax : dist a x = D) (hbx : dist b x = D) : x = c := by
  apply card_le_one.mp (triangle_pair hab hac hbc h hp)
  · exact mem_inter.mpr ⟨mem_shell.mpr ⟨hx,hax⟩,mem_shell.mpr ⟨hx,hbx⟩⟩
  exact mem_inter.mpr ⟨mem_shell.mpr ⟨hc,hac⟩,mem_shell.mpr ⟨hc,hbc⟩⟩

lemma Bad.no_four (H : Bad X D) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : dist a c = D) (had : dist a d = D) (hbc : dist b c = D)
    (hbd : dist b d = D) : False := by
  have ht : turn a b c * turn a b d < 0 :=
    lt_of_not_ge fun h => hcd (eq_of_radii_on_side hab (hac.trans had.symm)
      (hbc.trans hbd.symm) h)
  have hi : along a b c = along a b d := by
    have h₁ := along_eq a b c
    have h₂ := along_eq a b d
    rw [hac,hbc] at h₁
    rw [had,hbd] at h₂
    linarith only [h₁,h₂]
  have hx : along a b c = dist a b^2/2 := by
    have h₁ := along_eq a b c
    rw [hac,hbc] at h₁
    linarith only [h₁]
  have hu := coords a b c
  have hv := coords a b d
  have hw := coords_dist a b c d
  rw [hac,hx] at hu
  rw [had,← hi,hx] at hv
  rw [← hi,hx] at hw
  have he : turn a b c = -turn a b d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show turn a b c ^ 2 = turn a b d ^ 2 by
      linarith only [hu,hv]) with e|e
    · rw [e] at ht
      exact (ht.not_ge (mul_self_nonneg _)).elim
    exact e
  rw [he] at hw
  have eq : dist a b^2 + dist c d^2 = 4*D^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hab)).ne'
    linarith only [hw,hv]
  linarith only [eq,sq_cap (H.bound _ ha _ hb),sq_cap (H.bound _ hc _ hd),sq_pos_of_pos H.pos]

lemma Top.find_triangle (T : Top X D s) (h : 3*s^2 ≤ D^2) :
    ∃ a b c, Triangle X D s a b c := by
  obtain ⟨a,b,c,d,F⟩ := T.disjoint
  by_cases hbc : dist b c = D
  · by_cases hac : dist a c = D
    · exact ⟨a,b,c,T,F.ha,F.hb,F.hc,F.ab,hac,hbc⟩
    by_cases hbd : dist b d = D
    · exact ⟨b,c,d,T,F.hb,F.hc,F.hd,hbc,hbd,F.cd⟩
    by_cases had : dist a d = D
    · exact (T.no_four F.ha F.hc F.hb F.hd F.ac F.bd F.ab had ((dist_comm _ _).trans hbc) F.cd).elim
    exact (T.push_three h F.hb F.ha F.hc F.hd ((dist_comm _ _).trans F.ab) F.cd
      (T.cap _ F.hb _ F.hd hbd) (T.cap _ F.ha _ F.hc hac) (T.cap _ F.ha _ F.hd had)).elim
  by_cases hbd : dist b d = D
  · by_cases had : dist a d = D
    · exact ⟨a,b,d,T,F.ha,F.hb,F.hd,F.ab,had,hbd⟩
    by_cases hac : dist a c = D
    · exact (T.no_four F.ha F.hd F.hb F.hc F.ad F.bc F.ab hac ((dist_comm _ _).trans hbd) ((dist_comm _ _).trans F.cd)).elim
    exact (T.push_three h F.hb F.ha F.hd F.hc ((dist_comm _ _).trans F.ab)
      ((dist_comm _ _).trans F.cd) (T.cap _ F.hb _ F.hc hbc)
      (T.cap _ F.ha _ F.hd had) (T.cap _ F.ha _ F.hc hac)).elim
  have H := T.force_pair h F.ha F.hb F.hc F.hd F.ab F.cd
    (T.cap _ F.hb _ F.hc hbc) (T.cap _ F.hb _ F.hd hbd)
  exact ⟨a,c,d,T,F.ha,F.hc,F.hd,H.1,H.2,F.cd⟩
end
end

section
variable {X W : Finset Pt} {D s e : ℝ} {a b c x y z u v : Pt}

section
lemma Held.monge_dir (H : Held W) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hz : z ∈ W)
    (h : 0 < e * turn a b c) (h' : 0 < e * turn a c z) :
    dist a b + dist c z < dist a c + dist b z := by
  rcases mul_pos_iff.mp h with he|he
  · exact (H.monge ha hb hc hz he.2 (pos_of_mul_pos_right h' he.1.le)).1
  have hv : turn a c z < 0 := neg_of_mul_pos_right h' he.1.le
  have hh := (H.monge ha hz hc hb (by rw [turn_swap,neg_pos];exact hv)
    (by rw [turn_swap,neg_pos];exact he.2)).2
  rwa [dist_comm z b,dist_comm z c,dist_comm b a,add_comm (dist c z)] at hh

structure FanEdge (X : Finset Pt) (D s : ℝ) (a b x y : Pt) : Prop where
  ha : a ∈ X
  hb : b ∈ X
  hx : x ∈ X
  hy : y ∈ X
  ab : dist a b = D
  ax : dist a x = D
  by' : dist b y = D
  xy : dist x y = s
  xb : x ≠ b
  ya : y ≠ a

namespace FanEdge

lemma swap (F : FanEdge X D s a b x y) : FanEdge X D s b a y x :=
  ⟨F.hb,F.ha,F.hy,F.hx,(dist_comm _ _).trans F.ab,F.by',F.ax,
    (dist_comm _ _).trans F.xy,F.ya,F.xb⟩

variable (T : Top X D s) (F : FanEdge X D s a b x y)
include T F

lemma next (he : e^2 = 1) (ht : 0 < e * turn a b x) : 0 < e * turn a x y := by
  have h := (T.lens F.ha F.hx F.ax).cut_aux (sign_neg he) F.hb F.hy
    (ne_of_length F.ab T.pos).symm F.xb.symm F.ya (ne_of_length F.xy T.positive).symm
    F.by'.ge (by rw [turn_swap,neg_mul,mul_neg,neg_neg];exact ht.le)
  rwa [neg_mul,neg_lt_zero] at h

lemma first (he : e^2 = 1) (ht : 0 < e * turn a b x) (hz : z ∈ X)
    (haz : dist a z = D) (hzb : z ≠ b) (hxz : x ≠ z) : 0 < e * turn a x z := by
  have hi := T.held.general (mem_pin F.ha F.hx F.ax) (mem_pin' F.ha F.hx F.ax)
    (mem_pin' F.ha hz haz) (ne_of_length F.ax T.pos) (ne_of_length haz T.pos) hxz
  rcases (mul_ne_zero (show e ≠ 0 by rintro rfl;norm_num at he) hi).lt_or_gt with h|h
  · have h' : 0 < e * turn a z x := by rwa [turn_swap,mul_neg,neg_pos]
    have hm := T.held.monge_dir (mem_pin F.ha F.hx F.ax) (mem_pin' F.ha hz haz)
      (mem_pin' F.ha F.hx F.ax) (mem_pin' F.hb F.hy F.by') h' (F.next T he ht)
    have hl := T.cap _ hz _ F.hy (fun hd =>
      T.no_four F.ha F.hy F.hb hz F.ya.symm hzb.symm F.ab haz
        ((dist_comm _ _).trans F.by') ((dist_comm _ _).trans hd))
    rw [F.ax,haz,F.xy] at hm
    linarith only [hl,hm]
  exact h

lemma unique_left (G : FanEdge X D s a b u v) : x = u := by
  have L := T.lens F.ha F.hx F.ax
  have hi := T.held.general L.left (mem_pin' F.ha F.hb F.ab) L.right
    (ne_of_length F.ab T.pos) L.ne F.xb.symm
  obtain ⟨e,he,h⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*turn a b x := by
    rcases hi.lt_or_gt with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,by norm_num,by linarith⟩
  by_contra hn
  have h₁ := F.first T he h G.hx G.ax G.xb hn
  have h₂ : 0 < e * turn a b u := by
    rcases mul_pos_iff.mp h with h | h
    · exact mul_pos h.1 (T.held.trans L.left (mem_pin' F.ha F.hb F.ab) L.right
        (mem_pin' G.ha G.hx G.ax) h.2 (pos_of_mul_pos_right h₁ h.1.le))
    have hh : 0 < turn a u x := by
      rw [turn_swap,neg_pos]
      exact neg_of_mul_pos_right h₁ h.1.le
    have ht := T.held.trans L.left (mem_pin' G.ha G.hx G.ax) L.right
      (mem_pin' F.ha F.hb F.ab) hh (by rw [turn_swap,neg_pos];exact h.2)
    exact mul_pos_of_neg_of_neg h.1 (by rw [turn_swap,neg_lt_zero];exact ht)
  have h₃ := G.first T he h₂ F.hx F.ax F.xb (Ne.symm hn)
  rw [turn_swap a u x,mul_neg] at h₃
  linarith only [h₁,h₃]

lemma unique (G : FanEdge X D s a b u v) : x = u ∧ y = v :=
  ⟨F.unique_left T G,F.swap.unique_left T G.swap⟩

end FanEdge
end
end

section
variable {X A B V W : Finset Pt} {D s d : ℝ} {a b c x y z : Pt}

section
def links (V W : Finset Pt) (d : ℝ) : Finset (Pt × Pt) :=
  (V ×ˢ W).filter fun e => dist e.1 e.2 = d

@[simp] lemma mem_links {p : Pt × Pt} : p ∈ links V W d ↔
    p.1 ∈ V ∧ p.2 ∈ W ∧ dist p.1 p.2 = d := by simp [links,and_assoc]

lemma links_card (V W : Finset Pt) (d : ℝ) : (links V W d).card = betweenCount V W d := by
  simp only [links,betweenCount,shell,card_filter,sum_product]

lemma links_twice (V : Finset Pt) (hp : 0 < d) :
    (links V V d).card = 2*distMult V d := by
  rw [links_card]
  exact (two_mul_edgeCount_eq_sum_deg V d hp).symm

lemma relation_bound {α β : Type*} {S : Finset α} {T : Finset β} (R : α → β → Prop)
    (h : ∀ x ∈ S, ∃ y ∈ T, R x y)
    (hu : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ T, R x y → R z y → x = z) : S.card ≤ T.card := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨y,_,_⟩ := h _ hx
    have he (x : α) : ∃ z, x ∈ S → z ∈ T ∧ R x z := by
      by_cases hi : x ∈ S
      · obtain ⟨z,hz,h⟩ := h _ hi
        exact ⟨z,fun _ => ⟨hz,h⟩⟩
      exact ⟨y,fun hn => (hi hn).elim⟩
    choose f hf using he
    refine card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
    intro a ha b hb hab
    exact hu _ ha _ hb _ (hf b hb).1 (hab ▸ (hf a ha).2) (hf b hb).2
  simp [not_nonempty_iff_eq_empty.mp hs]

lemma Top.fan_bound (T : Top X D s)
    (h : ∀ x ∈ V, ∀ y ∈ W, dist x y = s → ∃ a ∈ A, ∃ b ∈ B, FanEdge X D s a b x y) :
    betweenCount V W s ≤ betweenCount A B D := by
  rw [← links_card,← links_card]
  apply relation_bound (fun p q : Pt × Pt => FanEdge X D s q.1 q.2 p.1 p.2)
  · intro p hp
    obtain ⟨hx,hy,hxy⟩ := mem_links.mp hp
    obtain ⟨a,ha,b,hb,F⟩ := h _ hx _ hy hxy
    exact ⟨(a,b),mem_links.mpr ⟨ha,hb,F.ab⟩,F⟩
  intro p _ q _ r _ F G
  exact Prod.ext (F.unique T G).1 (F.unique T G).2

lemma Top.fan_mult (T : Top X D s)
    (h : ∀ x ∈ V, ∀ y ∈ V, dist x y = s → ∃ a ∈ A, ∃ b ∈ A, FanEdge X D s a b x y) :
    distMult V s ≤ distMult A D := by
  have hh := T.fan_bound h
  rw [← links_card,← links_card,links_twice _ T.positive,links_twice _ T.pos] at hh
  omega

def visible (X : Finset Pt) (a : Pt) (D : ℝ) : Finset Pt :=
  (shell X a D).filter fun x => ∃ u ∈ X, u ≠ a ∧ ∀ z ∈ shell X a D, dist u z ≤ dist u x

@[simp] lemma mem_visible : x ∈ visible X a D ↔ x ∈ shell X a D ∧
    ∃ u ∈ X, u ≠ a ∧ ∀ z ∈ shell X a D, dist u z ≤ dist u x := mem_filter

lemma visible_sub : visible X a D ⊆ shell X a D := filter_subset _ _

lemma Bad.fan_limit (H : Bad X D) (a : Pt) : (visible X a D).card ≤ 2 := by
  apply arc_bound H.pos a
  · exact fun _ hx _ hy => H.bound _ (shell_sub (visible_sub hx)) _ (shell_sub (visible_sub hy))
  · exact fun _ hx => (mem_shell.mp (visible_sub hx)).2
  intro z hz
  obtain ⟨hz,u,hu,hne,h⟩ := mem_visible.mp hz
  exact ⟨u,hne,H.bound _ hu _ (shell_sub hz),fun _ hv => h _ (visible_sub hv)⟩

lemma Bad.visible_other (H : Bad X D) (hx : x ∈ X) (hax : dist a x = D)
    (hy : y ∈ X) (hya : y ≠ a) (hxy : dist x y = D) : x ∈ visible X a D :=
  mem_visible.mpr ⟨mem_shell.mpr ⟨hx,hax⟩,y,hy,hya,fun _ hz =>
    (H.bound _ hy _ (shell_sub hz)).trans_eq (hxy.symm.trans (dist_comm _ _))⟩

lemma Top.visible_contact (T : Top X D s) (ha : a ∈ X) (hx : x ∈ centers X D s)
    (hax : dist a x = D) : x ∈ visible X a D := by
  obtain ⟨hx,y,hy,hxy⟩ := mem_linked.mp hx
  have hne : y ≠ a := fun he => active_rim_out (mem_pin ha (active_sub hx) hax) (he ▸ hy)
  exact mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub hx,hax⟩,y,rim_subset hy,hne,fun _ hz =>
    (T.rest_limit (rim_sub hy) (shell_sub hz)).trans_eq (hxy.symm.trans (dist_comm _ _))⟩
end
end

section
variable {X W : Finset Pt} {D s : ℝ} {a b c p q r x y : Pt}

section
lemma Lens.cuts_triangle (L : Lens X W s x y)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : s ≤ dist a b) (hac : s ≤ dist a c) (hbc : s ≤ dist b c)
    (hx : x ∉ ({a,b,c} : Finset Pt)) (hy : y ∉ ({a,b,c} : Finset Pt)) : False := by
  have ne (u : Pt) (hu : u ∈ ({a,b,c} : Finset Pt)) : u ≠ x ∧ u ≠ y :=
    ⟨fun h => hx (h ▸ hu),fun h => hy (h ▸ hu)⟩
  obtain ⟨hax,hay⟩ := ne a (by simp)
  obtain ⟨hbx,hby⟩ := ne b (by simp)
  obtain ⟨hcx,hcy⟩ := ne c (by simp)
  obtain ⟨e,he,h₁,h₂⟩ : ∃ e : ℝ, e^2 = 1 ∧ 0 < e*turn x y a ∧ e*turn x y b < 0 := by
    rcases L.cut (by norm_num : (1:ℝ)^2=1) ha hb hax hay hbx hby hab with h|h
    · exact ⟨1,by norm_num,h⟩
    exact ⟨-1,by norm_num,by linarith [h.1],by linarith [h.2]⟩
  have h₃ := L.cut_aux he ha hc hax hay hcx hcy hac h₁.le
  have h₄ := L.cut_aux (sign_neg he) hb hc hbx hby hcx hcy hbc
    (by rw [neg_mul,neg_nonneg];exact h₂.le)
  rw [neg_mul,neg_lt_zero] at h₄
  exact h₃.not_ge h₄.le

namespace Triangle

variable (G : Triangle X D s a b c)
include G

lemma size_three : ({a,b,c} : Finset Pt).card = 3 := by
  simp [ne_of_length G.ab G.pos,ne_of_length G.ac G.pos,ne_of_length G.bc G.pos]

lemma cover (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = D)
    (hn : x ∉ ({a,b,c} : Finset Pt)) : y ∈ ({a,b,c} : Finset Pt) := by
  by_contra h
  exact (G.lens hx hy hxy).cuts_triangle G.ha G.hb G.hc G.ab.ge G.ac.ge G.bc.ge hn h

lemma apart (hp : p ∈ ({a,b,c} : Finset Pt)) (hq : q ∈ ({a,b,c} : Finset Pt))
    (hne : p ≠ q) : dist p q = D := by
  have hba := (dist_comm _ _).trans G.ab
  have hca := (dist_comm _ _).trans G.ac
  have hcb := (dist_comm _ _).trans G.bc
  have hab := G.ab
  have hac := G.ac
  have hbc := G.bc
  simp only [mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> first | assumption | contradiction

lemma other (hp : p ∈ ({a,b,c} : Finset Pt)) (q : Pt) :
    ∃ r ∈ ({a,b,c} : Finset Pt), dist r p = D ∧ r ≠ q := by
  have hh : 0 < ((({a,b,c} : Finset Pt).erase p).erase q).card := by
    rw [card_erase_eq_ite,card_erase_of_mem hp,G.size_three]
    split <;> omega
  obtain ⟨r,hr⟩ := card_pos.mp hh
  obtain ⟨hrq,hr⟩ := mem_erase.mp hr
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  exact ⟨r,hr,G.apart hr hp hrp,hrq⟩

lemma pick (hx : x ∈ active X D) : ∃ p ∈ ({a,b,c} : Finset Pt), dist p x = D := by
  by_cases hn : x ∈ ({a,b,c} : Finset Pt)
  · obtain ⟨p,hp,h,_⟩ := G.other hn a
    exact ⟨p,hp,h⟩
  obtain ⟨hx,y,hy,hxy⟩ := mem_active.mp hx
  exact ⟨y,G.cover hx hy hxy hn,(dist_comm _ _).trans hxy⟩

lemma visible_in (hp : p ∈ ({a,b,c} : Finset Pt)) (hx : x ∈ visible X p D) :
    x ∈ ({a,b,c} : Finset Pt) := by
  have hs : ({a,b,c} : Finset Pt).erase p ⊆ visible X p D := by
    intro q hq
    obtain ⟨hqp,hq⟩ := mem_erase.mp hq
    obtain ⟨r,hr,hrq,hrp⟩ := G.other hq p
    exact G.visible_other (active_sub (G.pins hq)) (G.apart hp hq hqp.symm)
      (active_sub (G.pins hr)) hrp ((dist_comm _ _).trans hrq)
  have he := eq_of_subset_of_card_le hs
    (by rw [card_erase_of_mem hp,G.size_three];exact G.fan_limit p)
  rw [← he] at hx
  exact (mem_erase.mp hx).2

lemma centers_limit : (centers X D s).card ≤ 3 := by
  rw [← G.size_three]
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,hpx⟩ := G.pick (centers_sub hx)
  exact G.visible_in hp (G.visible_contact (active_sub (G.pins hp)) hx hpx)

lemma pair (hx : x ∈ active X D) (hy : y ∈ active X D) (hxy : dist x y = s) :
    ∃ p ∈ ({a,b,c} : Finset Pt), ∃ q ∈ ({a,b,c} : Finset Pt), FanEdge X D s p q x y := by
  let C : Finset Pt := {a,b,c}
  have build (p : Pt) (hp : p ∈ C) (q : Pt) (hq : q ∈ C)
      (hpx : dist p x = D) (hqy : dist q y = D) (hpq : p ≠ q) :
      FanEdge X D s p q x y := by
    have xn : x ≠ q := fun e => G.gap.ne (hxy.symm.trans (e.symm ▸ hqy))
    have yn : y ≠ p := fun e => G.gap.ne (hxy.symm.trans
      ((dist_comm _ _).trans (e.symm ▸ hpx)))
    exact ⟨active_sub (G.pins hp),active_sub (G.pins hq),active_sub hx,active_sub hy,
      G.apart hp hq hpq,hpx,hqy,hxy,xn,yn⟩
  obtain ⟨p,hp,hpx⟩ := G.pick hx
  obtain ⟨q,hq,hqy⟩ := G.pick hy
  by_cases hne : p = q
  · subst q
    by_cases h : ∃ r ∈ C, dist r y = D ∧ r ≠ p
    · obtain ⟨r,hr,hry,hrp⟩ := h
      exact ⟨p,hp,r,hr,build p hp r hr hpx hry hrp.symm⟩
    have hy' : y ∉ C := fun hy => h (G.other hy p)
    have hv : x ∈ visible X p D := by
      refine mem_visible.mpr ⟨mem_shell.mpr ⟨active_sub hx,hpx⟩,y,active_sub hy,
        (ne_of_length hqy G.pos).symm,?_⟩
      intro z hz
      rw [dist_comm y x,hxy]
      obtain ⟨hz,hz'⟩ := mem_shell.mp hz
      apply G.cap y (active_sub hy) z hz
      exact fun he => h ⟨z,G.cover (active_sub hy) hz he hy',
        (dist_comm _ _).trans he,(ne_of_length hz' G.pos).symm⟩
    obtain ⟨r,hr,hrx,hrp⟩ := G.other (G.visible_in hp hv) p
    exact ⟨r,hr,p,hp,build r hr p hp hrx hqy hrp⟩
  exact ⟨p,hp,q,hq,build p hp q hq hpx hqy hne⟩

lemma internals : distMult (active X D) s ≤ 3 := by
  apply (G.fan_mult (A := {a,b,c}) (fun _ hx _ hy he => G.pair hx hy he)).trans
  have h := hopf_pannwitz_aux _ _ rfl D G.pos (fun _ hx _ hy =>
    G.bound _ (active_sub (G.pins hx)) _ (active_sub (G.pins hy)))
  rwa [G.size_three] at h

end Triangle
end
end

section
variable {X A B : Finset Pt} {D s d : ℝ} {a b c x y : Pt}

section
lemma Top.inner_spread (T : Top X D s)
    (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s) :
    Spread (rim X D s) (smaller X D s) := by
  refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp hd).2.2,?_⟩
  intro a ha b hb hn
  exact mem_smaller.mpr ⟨h _ (rim_sub ha) _ (rim_sub hb),
    ((T.rest_limit (rim_sub ha) (rim_subset hb)).trans_lt T.gap).ne,realize (rim_subset ha) (rim_subset hb) hn⟩

lemma Top.inner_six (T : Top X D s)
    (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s)
    (hn : distMult (active X D) s + 2 * (centers X D s).card ≤ X.card) :
    (rim X D s).card + 6 ≤ X.card := by
  have h₁ := T.rim_surplus hn h (T.inner_spread h)
  have h₂ := T.palette_small
  omega

lemma two_sources (hA : A.card ≤ 2) (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    (shell B a d ∩ shell B b d).card ≤ 1) : betweenCount A B d ≤ B.card+1 := by
  by_cases hc : A.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    have hi := h a (by simp) b (by simp) hab
    have hu := card_le_card (union_subset (shell_sub (X := B) (a := a) (d := d))
      (shell_sub (X := B) (a := b) (d := d)))
    have he := card_union_add_card_inter (shell B a d) (shell B b d)
    simp only [betweenCount,sum_insert (show a ∉ ({b} : Finset Pt) by simp [hab]),sum_singleton]
    omega
  have hl : betweenCount A B d ≤ A.card * B.card := bound_between fun _ _ => card_le_card shell_sub
  have hh := Nat.mul_le_mul_right B.card (show A.card ≤ 1 by omega)
  omega

lemma Top.small_rim (T : Top X D s)
    (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s)
    (hc : (centers X D s).card < (active X D).card) (hn : X.card ≤ 8) :
    (rim X D s).card ≤ 2 := by
  have hp := T.palette_small
  have hδ := card_pos.mpr T.smaller_nonempty
  obtain ⟨δ,he⟩ := card_eq_one.mp (show (smaller X D s).card = 1 by omega)
  obtain ⟨p,hp,hp'⟩ := not_subset.mp (fun h => hc.not_ge (card_le_card h))
  have uni (z : Pt) (hz : z ∈ rim X D s) : dist p z = δ := by
    have hne : p ≠ z := fun e => active_rim_out hp (e.symm ▸ hz)
    have hd : dist p z ∈ smaller X D s := mem_smaller.mpr
      ⟨fun e => hp' (mem_linked.mpr ⟨hp,z,hz,e⟩),
        ((dist_comm _ _).trans_lt ((T.rest_limit (rim_sub hz) (active_sub hp)).trans_lt T.gap)).ne,
        realize (active_sub hp) (rim_subset hz) hne⟩
    rwa [he,mem_singleton] at hd
  have all (z : Pt) (hz : z ∈ rim X D s) (u : Pt) (hu : u ∈ rim X D s) (hne : z ≠ u) :
      dist z u = δ := by
    have hd := (T.inner_spread h).cover _ hz _ hu hne
    rwa [he,mem_singleton] at hd
  by_contra! hgt
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := choose_three hgt
  have hpos : 0 < δ := (T.inner_spread h).positive _ (by simp [he])
  have eq := arc_formula huv (all _ hu _ hw huw) (all _ hw _ hv hvw.symm)
    ((dist_comm _ _).trans (uni _ hu)) ((dist_comm _ _).trans (uni _ hw))
    ((dist_comm _ _).trans (uni _ hv))
  rw [all _ hu _ hv huv] at eq
  nlinarith only [eq,sq_pos_of_pos (sq_pos_of_pos hpos)]

namespace Triangle
variable (G : Triangle X D s a b c)
include G

lemma center_in (hx : x ∈ centers X D s) : x ∈ ({a,b,c} : Finset Pt) := by
  obtain ⟨p,hp,hpx⟩ := G.pick (centers_sub hx)
  exact G.visible_in hp (G.visible_contact (active_sub (G.pins hp)) hx hpx)

lemma no_box (hx : x ∈ rim X D s) (hy : y ∈ rim X D s) (hxy : x ≠ y) :
    (shell (centers X D s) x s ∩ shell (centers X D s) y s).card ≤ 1 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h
  simp only [mem_inter,mem_shell] at hp hq
  have hpC := G.center_in hp.1.1
  have hqC := G.center_in hq.1.1
  have hh : 0 < ((({a,b,c} : Finset Pt).erase p).erase q).card := by
    rw [card_erase_eq_ite,card_erase_of_mem hpC,G.size_three]
    split <;> omega
  obtain ⟨r,hr⟩ := card_pos.mp hh
  obtain ⟨hrq,hr⟩ := mem_erase.mp hr
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  have ht := triangle_pair (G.apart hpC hqC hpq) (G.apart hpC hr hrp.symm)
    (G.apart hqC hr hrq.symm) (fun z (hz : z ∈ rim X D s) =>
      (dist_comm _ _).trans_le (G.rest_limit (rim_sub hz) (active_sub (G.pins hr)))) G.pos
  exact hxy (card_le_one.mp ht x
    (mem_inter.mpr ⟨mem_shell.mpr ⟨hx,(dist_comm _ _).trans hp.1.2⟩,
      mem_shell.mpr ⟨hx,(dist_comm _ _).trans hq.1.2⟩⟩) y
    (mem_inter.mpr ⟨mem_shell.mpr ⟨hy,(dist_comm _ _).trans hp.2.2⟩,
      mem_shell.mpr ⟨hy,(dist_comm _ _).trans hq.2.2⟩⟩))

theorem impossible : False := by
  have h : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y ≠ s :=
    fun _ hx _ hy => G.no_inner hx hy
  have hi := G.internals
  have hj := G.centers_limit
  have hlo := G.seven
  by_cases hn : 9 ≤ X.card
  · have hu := G.inner_six h (by omega)
    have hb := G.no_inner_budget h
    omega
  have hv := G.endpoints
  have hs := G.small_rim h (by omega) (by omega)
  have hh := two_sources hs (fun _ hx _ hy hne => G.no_box hx hy hne)
  have hm := G.many
  rw [G.split_s,empty_mult G.positive h,between_comm] at hm
  omega

end Triangle

lemma Bad.no_triangle (H : Bad X D) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D) : False := by
  obtain ⟨s,T⟩ := H.top
  exact Triangle.impossible (a := a) (b := b) (c := c) ⟨T,ha,hb,hc,hab,hac,hbc⟩

theorem Top.ratio (T : Top X D s) : D^2 < 3*s^2 := by
  by_contra! h
  obtain ⟨a,b,c,G⟩ := T.find_triangle h
  exact G.impossible
end
end

section
structure Equi (a b c : Pt) (s : ℝ) : Prop where
  pos : 0 < s
  ab : dist a b = s
  ac : dist a c = s
  bc : dist b c = s

def quad (p q r : ℝ) : ℝ := p^2+q^2+r^2-p*q-q*r-r*p

variable {a b c x y : Pt} {s : ℝ}

namespace Equi

variable (E : Equi a b c s)
include E

lemma ab_ne : a ≠ b := ne_of_length E.ab E.pos
lemma ac_ne : a ≠ c := ne_of_length E.ac E.pos
lemma bc_ne : b ≠ c := ne_of_length E.bc E.pos

lemma area : 4 * turn a b c ^ 2 = 3*(s^2)^2 := by
  have ht := along_eq a b c
  rw [E.ab,E.ac,E.bc] at ht
  have ha : along a b c = s^2/2 := by linarith only [ht]
  have hh := coords a b c
  rw [ha,E.ab,E.ac] at hh
  linarith only [hh]

lemma grid (x : Pt) :
    2*along a b x = s^2 + dist a x^2 - dist b x^2 ∧
    4*turn a b c * turn a b x = s^2 * (s^2 + dist a x^2 + dist b x^2 - 2*dist c x^2) := by
  have ht := along_eq a b c
  rw [E.ab,E.ac,E.bc] at ht
  have ha : along a b c = s^2/2 := by linarith only [ht]
  have h₁ := coords a b c
  have h₂ := coords a b x
  have h₃ := coords_dist a b c x
  have h₄ := along_eq a b x
  rw [ha,E.ab] at h₁ h₃
  rw [E.ac] at h₁
  rw [E.ab] at h₂ h₄
  refine ⟨h₄,?_⟩
  linear_combination 2*h₁ + 2*h₂ - 2*h₃ - s^2*h₄

lemma metric (x y : Pt) :
    quad (dist a x^2 - dist a y^2) (dist b x^2 - dist b y^2)
      (dist c x^2 - dist c y^2) = 3*s^2*dist x y^2 := by
  have hl := (E.grid x).1
  have hr := (E.grid y).1
  have hn := (E.grid x).2
  have hm := (E.grid y).2
  have ht : (dist a x^2 - dist a y^2 + (dist b x^2 - dist b y^2) -
      2*(dist c x^2 - dist c y^2))^2 = 12*(turn a b x - turn a b y)^2 := by
    have he := congrArg (fun u : ℝ => u^2) (show 4 * turn a b c * (turn a b x - turn a b y)
        = s^2 * (dist a x^2 - dist a y^2 + (dist b x^2 - dist b y^2) -
      2*(dist c x^2 - dist c y^2)) by linarith only [hn,hm])
    apply mul_left_cancel₀ (sq_pos_of_pos (sq_pos_of_pos E.pos)).ne'
    linear_combination -he + 4*(turn a b x - turn a b y)^2*E.area
  have hu : (dist a x^2 - dist a y^2 - (dist b x^2 - dist b y^2))^2 =
      (2*(along a b x - along a b y))^2 := by congr 1; linarith only [hl,hr]
  have hc := coords_dist a b x y
  rw [E.ab] at hc
  unfold quad
  linarith only [ht,hu,hc]

lemma coordinates (x : Pt) :
    quad (dist a x^2) (dist b x^2) (dist c x^2) =
      s^2 * (dist a x^2 + dist b x^2 + dist c x^2 - s^2) := by
  have h := E.metric x a
  rw [dist_self,dist_comm b a,dist_comm c a,E.ab,E.ac,dist_comm x a] at h
  unfold quad at h ⊢
  linarith only [h]

lemma injective (hp : dist a x ^ 2 = dist a y ^ 2) (hq : dist b x ^ 2 = dist b y ^ 2)
    (hr : dist c x ^ 2 = dist c y ^ 2) : x = y := by
  have hm := E.metric x y
  rw [hp,hq,hr,sub_self,sub_self,sub_self] at hm
  norm_num [quad] at hm
  exact hm.resolve_left E.pos.ne'

lemma rotate (hp : dist a x ^ 2 = dist b y ^ 2) (hq : dist b x ^ 2 = dist c y ^ 2)
    (hr : dist c x ^ 2 = dist a y ^ 2) :
    dist x y ^ 2 = dist a x^2 + dist b x^2 + dist c x^2 - s^2 := by
  have hm := E.metric x y
  rw [← hp,← hq,← hr] at hm
  have he := E.coordinates x
  apply mul_left_cancel₀ (sq_pos_of_pos E.pos).ne'
  unfold quad at hm he
  linarith only [hm,he]

end Equi
end

section

def Rot3 (p q r u v w : ℝ) : Prop :=
  (p=u ∧ q=v ∧ r=w) ∨ (p=v ∧ q=w ∧ r=u) ∨ (p=w ∧ q=u ∧ r=v)

def tone (d S Y r : ℝ) : Prop := r=d ∨ r=S ∨ r=Y

def short_tag (d S : ℝ) := if S^2 - 4*d*S + d^2 = 0 then S else S - 2*d

def long_tag (d S Y : ℝ) :=
  if quad d Y Y = S * (d+Y+Y-S) then Y else S

structure ThreeRange (d S Y : ℝ) : Prop where
  pos : 0 < d
  lt : d < S
  gap : S + 2*d ≤ Y
  hi : Y < 3*S

variable {d S Y p q r : ℝ}

namespace ThreeRange

variable (H : ThreeRange d S Y)
include H

lemma middle : 0 < S := H.pos.trans H.lt
lemma above : S < Y := by linarith only [H.pos,H.gap]
lemma big : 0 < Y := H.middle.trans H.above

lemma low_forbidden : ¬tone d S Y (d+d+short_tag d S-S) := by
  unfold short_tag
  split
  · rename_i he
    have hne : S ≠ 2*d := by
      intro ht
      rw [ht] at he
      nlinarith only [he,sq_pos_of_pos H.pos]
    rintro (h|h|h)
    · linarith only [h,H.pos]
    · exact hne (by linarith only [h])
    linarith only [h,H.gap,H.middle]
  rintro (h|h|h) <;> linarith only [h,H.lt,H.above,H.pos]

lemma high_forbidden : ¬tone d S Y (d+long_tag d S Y+Y-S) := by
  have ha : S ≤ long_tag d S Y := by unfold long_tag; split; exact H.above.le; exact le_rfl
  rintro (h|h|h) <;> linarith only [h,H.lt,H.above,H.pos,ha]

lemma other_forbidden : ¬tone d S Y (d+Y+S-S) := by
  rintro (h|h|h) <;> linarith only [h,H.lt,H.above,H.pos]

lemma short_self (he : quad d d d = S * (d+d+d-S)) : short_tag d S = d := by
  unfold quad at he
  have h : S = 3*d := by
    apply mul_left_cancel₀ H.middle.ne'
    linarith only [he]
  unfold short_tag
  split
  · rename_i hn
    rw [h] at hn
    nlinarith only [hn,sq_pos_of_pos H.pos]
  linarith only [h]

lemma short_pair (he : quad d d S = S * (d+d+S-S)) : short_tag d S = S := by
  unfold quad at he
  exact if_pos (by linarith only [he])

lemma long_pair (he : quad d S Y = S * (d+S+Y-S)) : long_tag d S Y = S := by
  unfold long_tag
  split
  · rename_i hh
    unfold quad at he hh
    linarith only [he,hh,mul_lt_mul_of_pos_left H.above H.pos]
  rfl

lemma classify (hp : tone d S Y p) (hq : tone d S Y q) (hr : tone d S Y r)
    (he : quad p q r = S*(p+q+r-S)) :
    Rot3 p q r d d (short_tag d S) ∨ Rot3 p q r d (long_tag d S Y) Y ∨ Rot3 p q r d Y S := by
  have h₁ := mul_nonneg (sub_nonneg.mpr H.gap) H.big.le
  have h₂ := mul_pos H.pos (sub_pos.mpr H.lt)
  have h₃ := mul_pos H.big (sub_pos.mpr H.hi)
  have h₄ := mul_pos H.middle (sub_pos.mpr H.above)
  have h₅ := mul_pos H.pos H.middle
  have h₆ := mul_pos H.middle H.middle
  unfold quad at he
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq <;> rcases hr with hr|hr|hr <;>
    subst p q r
  · rw [H.short_self (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)
  · rw [H.short_pair (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)
  · linarith only [he,h₁,sq_pos_of_pos (sub_pos.mpr H.lt)]
  · rw [H.short_pair (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · linarith only [he,h₂,h₅]
  · rw [H.long_pair (by unfold quad;linarith only [he])]
    exact Or.inr (Or.inl (Or.inl ⟨rfl,rfl,rfl⟩))
  · linarith only [he,h₁,sq_pos_of_pos (sub_pos.mpr H.lt)]
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · have hh : long_tag d S Y = Y := if_pos (by unfold quad;linarith only [he])
    rw [hh]
    exact Or.inr (Or.inl (Or.inl ⟨rfl,rfl,rfl⟩))
  · rw [H.short_pair (by unfold quad;linarith only [he])]
    exact Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
  · linarith only [he,h₂,h₅]
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₂,h₅]
  · linarith only [he,h₆]
  · linarith only [he,h₃]
  · rw [H.long_pair (by unfold quad;linarith only [he])]
    exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₃]
  · linarith only [he,h₃,h₄]
  · linarith only [he,h₁,sq_pos_of_pos (sub_pos.mpr H.lt)]
  · rw [H.long_pair (by unfold quad;linarith only [he])]
    exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
  · have hh : long_tag d S Y = Y := if_pos (by unfold quad;linarith only [he])
    rw [hh]
    exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₃]
  · linarith only [he,h₃,h₄]
  · have hh : long_tag d S Y = Y := if_pos (by unfold quad;linarith only [he])
    rw [hh]
    exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · linarith only [he,h₃,h₄]
  · linarith only [he,h₄,h₆]

end ThreeRange
end

section
variable {X : Finset Pt} {a b c x y : Pt} {d p q r s D : ℝ}

section
lemma Equi.orbit (E : Equi a b c s)
    (h : Rot3 (dist a x ^ 2) (dist b x ^ 2) (dist c x ^ 2) p q r)
    (k : Rot3 (dist a y ^ 2) (dist b y ^ 2) (dist c y ^ 2) p q r)
    (hne : x ≠ y) : dist x y ^ 2 = p+q+r-s^2 := by
  have u := E.rotate (x := x) (y := y)
  have v := E.rotate (x := y) (y := x)
  rw [dist_comm y x] at v
  have hi := E.injective (x := x) (y := y)
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    rcases k with ⟨k₁,k₂,k₃⟩|⟨k₁,k₂,k₃⟩|⟨k₁,k₂,k₃⟩ <;>
    simp only [h₁,h₂,h₃,k₁,k₂,k₃,true_implies] at u v hi <;>
    first | exact (hne hi).elim
          | linarith only [u]
          | linarith only [v]

structure Three (X : Finset Pt) (D s d : ℝ) : Prop extends Top X D s where
  range : ThreeRange (d^2) (s^2) (D^2)
  minpos : 0 < d
  palette3 : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → dist a b = d ∨ dist a b = s ∨ dist a b = D

lemma Top.three (T : Top X D s) (h : (distSet X).card ≤ 3) : ∃ d, Three X D s d := by
  have hδ := card_pos.mpr T.smaller_nonempty
  have hs := T.smaller_card
  obtain ⟨d,he⟩ := card_eq_one.mp (show (smaller X D s).card = 1 by omega)
  have hd : d ∈ smaller X D s := by simp [he]
  have hp := pos_of_mem_distSet (mem_smaller.mp hd).2.2
  have hl := T.below hd
  have H (a : Pt) (ha : a ∈ X) (b : Pt) (hb : b ∈ X) (hne : a ≠ b) :
      dist a b = d ∨ dist a b = s ∨ dist a b = D := by
    by_contra! hn
    have hm := mem_smaller.mpr ⟨hn.2.1,hn.2.2,realize ha hb hne⟩
    rw [he,mem_singleton] at hm
    exact hn.1 hm
  refine ⟨d,T,⟨sq_pos_of_pos hp,(sq_lt_sq₀ hp.le T.positive.le).mpr hl,
    T.step_gap hp ?_,T.ratio⟩,hp,H⟩
  intro a ha b hb hne
  rcases H _ ha _ hb hne with h|h|h <;> rw [h] <;> linarith only [hl,T.gap]

namespace Three
variable (H : Three X D s d)
include H

lemma color (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) : tone (d^2) (s^2) (D^2) (dist x y ^ 2) := by
  rcases H.palette3 _ hx _ hy hn with he|he|he <;> simp [tone,he]

lemma no_equi (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (E : Equi a b c s) : False := by
  let A : Finset Pt := {a,b,c}
  let V := X \ A
  let U (i j k : ℝ) := V.filter fun x => Rot3 (dist a x ^ 2) (dist b x ^ 2) (dist c x ^ 2) i j k
  have lim (i j k : ℝ) (hf : ¬tone (d^2) (s^2) (D^2) (i+j+k-s^2)) : (U i j k).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    by_contra hne
    have h := H.color (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne
    rw [E.orbit hx' hy' hne] at h
    exact hf h
  let L := U (d^2) (d^2) (short_tag (d^2) (s^2))
  let M := U (d^2) (long_tag (d^2) (s^2) (D^2)) (D^2)
  let N := U (d^2) (D^2) (s^2)
  have hL : L.card ≤ 1 := lim _ _ _ H.range.low_forbidden
  have hM : M.card ≤ 1 := lim _ _ _ H.range.high_forbidden
  have hN : N.card ≤ 1 := lim _ _ _ H.range.other_forbidden
  have hs : V ⊆ L ∪ (M ∪ N) := by
    intro x hx
    obtain ⟨hxX,hx'⟩ := mem_sdiff.mp hx
    have he (z : Pt) (hz : z ∈ A) : z ≠ x := fun e => hx' (e ▸ hz)
    have h := H.range.classify (H.color ha hxX (he a (by simp [A])))
      (H.color hb hxX (he b (by simp [A]))) (H.color hc hxX (he c (by simp [A]))) (E.coordinates x)
    simp only [L,M,N,U,mem_union,mem_filter,hx,true_and]
    exact h
  have hl := (card_le_card hs).trans (card_union_le _ _)
  have hm := card_union_le M N
  have ha' : A ⊆ X := by simp [A,insert_subset_iff,ha,hb,hc]
  have he : V.card = X.card - 3 := by
    unfold V
    rw [card_sdiff_of_subset ha']
    simp [A,E.ab_ne,E.ac_ne,E.bc_ne]
  have := H.seven
  omega

end Three
end
end

section
variable {X : Finset Pt} {a b c x y : Pt} {d s D t : ℝ}

section
namespace Three
variable (H : Three X D s d)
include H

lemma chord (ha : a ∈ shell X x s) (hb : b ∈ shell X x s) (hx : x ∈ X) (hab : a ≠ b) :
    dist a b = d ∨ dist a b = D := by
  obtain ⟨ha,hxa⟩ := mem_shell.mp ha
  obtain ⟨hb,hxb⟩ := mem_shell.mp hb
  rcases H.palette3 _ ha _ hb hab with h|h|h
  · exact Or.inl h
  · exact (H.no_equi hx ha hb ⟨H.positive,hxa,hxb,h⟩).elim
  exact Or.inr h

lemma chord_repeat (ha : a ∈ shell X x s) (hb : b ∈ shell X x s) (hc : c ∈ shell X x s)
    (hx : x ∈ X) (hab : a ≠ b) (hac : a ≠ c) (h : dist a b = dist b c) : False := by
  have e := arc_formula hac rfl h.symm ((dist_comm _ _).trans (mem_shell.mp ha).2)
    ((dist_comm _ _).trans (mem_shell.mp hb).2) ((dist_comm _ _).trans (mem_shell.mp hc).2)
  have H' := H.range
  rcases H.chord ha hb hx hab with hd|hd
  · rw [hd] at e
    rcases H.chord ha hc hx hac with he|he
    · rw [he] at e
      nlinarith only [e,mul_lt_mul_of_pos_left H'.lt H'.pos,sq_pos_of_pos H'.pos]
    rw [he] at e
    nlinarith only [e,sq_pos_of_pos (sub_pos.mpr H'.lt),mul_le_mul_of_nonneg_left H'.gap H'.middle.le]
  rw [hd] at e
  have hu := sq_cap (H.bound _ (shell_sub ha) _ (shell_sub hc))
  nlinarith only [e,mul_lt_mul_of_pos_left H'.hi H'.big,mul_le_mul_of_nonneg_left hu H'.middle.le]

theorem impossible : False := by
  obtain ⟨x,hx,he⟩ := deg_three H.positive H.many
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := choose_three he
  by_cases hu : dist a b = dist b c
  · exact H.chord_repeat ha hb hc hx hab hac hu
  by_cases hv : dist a c = dist b c
  · exact H.chord_repeat ha hc hb hx hac hab (hv.trans (dist_comm _ _))
  apply H.chord_repeat hb ha hc hx hab.symm hbc
  rw [dist_comm b a]
  rcases H.chord ha hb hx hab with h₁|h₁ <;>
    rcases H.chord ha hc hx hac with h₂|h₂ <;>
    rcases H.chord hb hc hx hbc with h₃|h₃ <;> grind

end Three

lemma Bad.four_colors (H : Bad X D) : 4 ≤ (distSet X).card := by
  by_contra! h
  obtain ⟨s,T⟩ := H.top
  obtain ⟨_,H'⟩ := T.three (by omega)
  exact H'.impossible

lemma Bad.nine (H : Bad X D) : 9 ≤ X.card := by
  have := H.four_colors
  have := H.palette
  omega

theorem first_eight (hlo : 5 ≤ X.card) (hhi : X.card ≤ 8) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨_,H⟩ := bad_of_failure hlo h
  have := H.nine
  omega

theorem first_triangular (hlo : 5 ≤ X.card)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : dist a b = D) (hac : dist a c = D) (hbc : dist b c = D)
    (hD : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) :
    2 ≤ (OMA.S_erdos_132.rareDistances X).card := by
  by_contra h
  obtain ⟨d,H⟩ := bad_of_failure hlo h
  have hd : d = D := by
    apply le_antisymm
    · obtain ⟨x,hx,y,hy,_,he⟩ := (mem_distSet_iff _ _).mp H.mem
      exact he.symm.trans_le (hD x hx y hy)
    exact hab.symm.trans_le (H.bound _ ha _ hb)
  subst d
  exact H.no_triangle ha hb hc hab hac hbc
end
end

section
structure Third (X : Finset Pt) (D s t : ℝ) : Prop extends Top X D s where
  third : t ∈ smaller X D s
  largest : ∀ u ∈ smaller X D s, u ≤ t

def lower (X : Finset Pt) (D s t : ℝ) := (smaller X D s).erase t

variable {X : Finset Pt} {D s t d : ℝ} {x y : Pt}

lemma Top.third_top (T : Top X D s) : ∃ t, Third X D s t :=
  ⟨_,T,max'_mem _ T.smaller_nonempty,fun _ hd => le_max' _ _ hd⟩

namespace Third

variable (H : Third X D s t)
include H

lemma realized : t ∈ distSet X := (mem_smaller.mp H.third).2.2
lemma tpos : 0 < t := pos_of_mem_distSet H.realized
lemma lt : t < s := H.below H.third
lemma many_t : X.card + 1 ≤ distMult X t := H.frequent _ H.realized (H.lt.trans H.gap).ne

lemma low_card : (lower X D s t).card + 3 = (distSet X).card := by
  have := H.smaller_card
  have := card_erase_add_one H.third
  unfold lower
  omega

lemma low (h : d ∈ lower X D s t) : d < t :=
  lt_of_le_of_ne (H.largest _ (mem_erase.mp h).2) (mem_erase.mp h).1

lemma cap_t (hx : x ∈ X) (hy : y ∈ X) (h : dist x y < s) : dist x y ≤ t := by
  by_cases he : x = y
  · rw [he,dist_self]
    exact H.tpos.le
  exact H.largest _ (mem_smaller.mpr ⟨h.ne,(h.trans H.gap).ne,realize hx hy he⟩)

lemma next (hx : x ∈ X) (hy : y ∈ X) (h : dist x y ≤ s) (ht : t < dist x y) :
    dist x y = s := h.eq_or_lt.resolve_right (fun h => ht.not_ge (H.cap_t hx hy h))

lemma low_spread (hx : ∀ x ∈ rim X D s, ∀ y ∈ rim X D s, dist x y < t) :
    Spread (rim X D s) (lower X D s t) := by
  refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp (mem_erase.mp hd).2).2.2,?_⟩
  intro a ha b hb hn
  have hl := hx _ ha _ hb
  exact mem_erase.mpr ⟨hl.ne,mem_smaller.mpr ⟨(hl.trans H.lt).ne,
    ((hl.trans H.lt).trans H.gap).ne,realize (rim_subset ha) (rim_subset hb) hn⟩⟩

lemma inner_eight (h : ∀ a ∈ rest X D, ∀ b ∈ rest X D, dist a b ≠ s)
    (hn : distMult (active X D) s + 2 * (centers X D s).card ≤ X.card)
    (hx : ∀ x ∈ rim X D s, ∀ y ∈ rim X D s, dist x y < t) :
    (rim X D s).card + 8 ≤ X.card := by
  have := H.rim_surplus hn h (H.low_spread hx)
  have := H.palette
  have := H.low_card
  omega

end Third
end

section
variable {W Y X : Finset Pt} {P : Finset ℝ} {p : ℕ → Pt} {m : ℕ} {D s t : ℝ}

section
lemma Tight.odd_active (H : Tight W P p m D) (hw : W.card = 2*m+1)
    (h : p 0 ∈ active W D) : ∀ x ∈ W, ∃ y ∈ W, dist x y = D := by
  have ht (i : ℕ) : dist (p i) (p (i+m)) = D := by
    induction i with
    | zero => exact H.opposite_of_active _ h
    | succ i ih =>
      apply H.opposite_of_active
      have hr : dist (p (i+m)) (p (i+W.card)) = D := by rw [H.walk.period,dist_comm,ih]
      have h' := (H.full hr (by omega)).2
      rw [H.walk.period] at h'
      have hr' : dist (p i) (p (i+m+1)) = D := (dist_comm _ _).trans h'
      have hk := (H.full hr' rfl).2
      exact mem_active.mpr ⟨H.walk.mem _, p (i+m+1), H.walk.mem _, hk⟩
  intro x hx
  obtain ⟨i,_,_,rfl⟩ := H.walk.onto 0 hx
  exact ⟨p (i+m),H.walk.mem _,ht i⟩

lemma Held.odd_uniform (H : Held W) (S : Spread W P) (hw : 2 ≤ W.card)
    (h : 2 * P.card < W.card) : Uniform W P := by
  obtain ⟨x,y,B,hmax⟩ := H.base hw
  obtain ⟨p,A,hp⟩ := H.walk hw B.left
  let D := dist x y
  have hD : D ∈ P := S.cover _ B.left _ B.right B.ne
  have T : Tight W P p P.card D := ⟨A,S,rfl,h.le,hD,hmax⟩
  have ht : p 0 ∈ active W D := by
    rw [hp]
    exact mem_active.mpr ⟨B.left,y,B.right,rfl⟩
  have hc := T.range
  have he : W.card = 2*P.card+1 := by omega
  have hl (d) (hd : d ∈ P) : d ≤ D := by
    by_contra! hlt
    have hw' : W.card ≤ 2 * (P.erase d).card + 1 := by
      apply H.altman
      refine ⟨fun _ hd => S.positive _ (mem_erase.mp hd).2,?_⟩
      exact fun _ ha _ hb hn => mem_erase.mpr
        ⟨((hmax _ ha _ hb).trans_lt hlt).ne,S.cover _ ha _ hb hn⟩
    have := card_erase_add_one hd
    omega
  exact (force_uniform S hD hl hmax (T.odd_active he ht) h).2

theorem Held.extra (H : Held W) (S : Spread Y P) (h : W ⊆ Y) (hY : W.card < Y.card) :
    W.card ≤ 2 * P.card := by
  by_contra! hh
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card hY
  have hw : 2 ≤ W.card := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < W.card by omega)
    have := card_pos.mpr (show P.Nonempty from
      ⟨dist z u,S.cover _ hz _ (h hu) (fun e => hout (e ▸ hu))⟩)
    omega
  have S' : Spread W P := ⟨S.positive,fun _ ha _ hb hn => S.cover _ (h ha) _ (h hb) hn⟩
  apply (H.odd_uniform S' hw hh).cannot_add (z := z) hh
  exact fun _ hu => S.cover _ hz _ (h hu) (fun e => hout (e ▸ hu))

lemma Third.rest_low (H : Third X D s t)
    (hx : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y < t) :
    Spread (rest X D) (lower X D s t) := by
  refine ⟨fun _ hd => pos_of_mem_distSet (mem_smaller.mp (mem_erase.mp hd).2).2.2,?_⟩
  intro a ha b hb hn
  have hl := hx _ ha _ hb
  exact mem_erase.mpr ⟨hl.ne,mem_smaller.mpr ⟨(hl.trans H.lt).ne,
    ((hl.trans H.lt).trans H.gap).ne,realize (rest_sub ha) (rest_sub hb) hn⟩⟩

lemma Third.extra_low (H : Third X D s t)
    (hv : (active X D).card ≤ 5)
    (hx : ∀ x ∈ rest X D, ∀ y ∈ rest X D, dist x y < t) :
    (rim X D s).card + 7 ≤ X.card := by
  have hy := card_rest X D
  have hw := H.rim_held.altman (H.low_spread (fun _ h _ k => hx _ (rim_sub h) _ (rim_sub k)))
  have hp := H.palette
  have hl := H.low_card
  have := H.rim_held.extra (H.rest_low hx) rim_sub (by omega)
  omega
end
end

section

def Nonbip (X : Finset Pt) (D : ℝ) : Prop :=
  ∀ f : Pt → Bool, ∃ a ∈ X, ∃ b ∈ X, dist a b = D ∧ f a = f b

variable {X : Finset Pt} {D s t : ℝ} {x y : Pt}

lemma stretch (hp : 0 < dist x y) (h : dist x y ≤ D) :
    ∃ a b : Pt, dist a b = D ∧ dist a x = (D-dist x y)/2 ∧ dist b y = (D-dist x y)/2 := by
  let r := (D-dist x y) / (2*dist x y)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h) (by positivity)
  have he : r * dist x y = (D-dist x y)/2 := by unfold r;field_simp
  let a := blend x y (-r)
  let b := blend y x (-r)
  have ee : dist a b ^ 2 = ((1+2*r)*dist x y) ^ 2 := by
    rw [mul_pow,dist_sq_pt,dist_sq_pt]
    simp only [a,b,blend,mkPt_zero,mkPt_one]
    ring
  have ab : dist a b = (1+2*r)*dist x y :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp ee).resolve_right
      (by have := dist_nonneg (x := a) (y := b); nlinarith)
  have small (u v : Pt) : dist (blend u v (-r)) u = r*dist u v := by
    have hsq : dist (blend u v (-r)) u ^ 2 = (r*dist u v)^2 := by
      rw [mul_pow,dist_sq_pt,dist_sq_pt]
      simp only [blend,mkPt_zero,mkPt_one]
      ring
    have hn := mul_nonneg hr (dist_nonneg (x := u) (y := v))
    exact le_antisymm ((sq_le_sq₀ dist_nonneg hn).mp hsq.le) ((sq_le_sq₀ hn dist_nonneg).mp hsq.ge)
  exact ⟨a,b,by linarith only [ab,he],(small x y).trans he,by unfold b;rw [small,dist_comm y x,he]⟩

lemma Nonbip.obstruct (N : Nonbip X D) (hp : 0 < D) (h : dist x y = D)
    (hl : ∀ a ∈ X, dist x a < D) (hr : ∀ a ∈ X, dist y a < D) : False := by
  obtain ⟨a,ha,b,hb,he,hs⟩ := N (fun z => decide (0 ≤ turn x y z))
  have ht : (0 ≤ turn x y a) ↔ 0 ≤ turn x y b := by simpa using hs
  have hx : x ≠ y := ne_of_length h hp
  have cut (e : ℝ) (he' : e^2 = 1) (ha' : 0 ≤ e * turn x y a) (hb' : 0 ≤ e * turn x y b) :
      False := by
    have ne (u : Pt) (hu : u ∈ X) : u ≠ x ∧ u ≠ y := by
      constructor
      · rintro rfl
        exact (hr _ hu).ne ((dist_comm _ _).trans h)
      · rintro rfl
        exact (hl _ hu).ne h
    rw [← h] at hl hr he
    rcases side_opposite he' hx (hl _ ha).le (hr _ ha).le (hl _ hb).le (hr _ hb).le
        ha' hb' he.ge with h'|h'|h'|h'
    · exact (ne _ ha).1 h'
    · exact (ne _ ha).2 h'
    · exact (ne _ hb).1 h'
    · exact (ne _ hb).2 h'
  by_cases h' : 0 ≤ turn x y a
  · exact cut 1 (by norm_num) (by simpa) (by simpa using ht.mp h')
  have hh := mt ht.mpr h'
  exact cut (-1) (by norm_num) (by linarith) (by linarith)

lemma Nonbip.width (N : Nonbip X D) (T : Top X D s) (hx : x ∈ rest X D)
    (hy : y ∈ rest X D) : dist x y ≤ 2*s-D := by
  have hd := T.ratio
  have hh : D < 2*s := by nlinarith only [hd,T.pos,T.positive]
  by_contra! hl
  have hp : 0 < dist x y := by linarith
  obtain ⟨a,b,hab,hax,hby⟩ := stretch hp (T.bound _ (rest_sub hx) _ (rest_sub hy))
  apply N.obstruct T.pos hab
  · intro z hz
    linarith only [dist_triangle a x z,T.rest_limit hx hz,hax,hl]
  · intro z hz
    linarith only [dist_triangle b y z,T.rest_limit hy hz,hby,hl]

lemma Nonbip.inside (N : Nonbip X D) (T : Top X D s) (hx : x ∈ rest X D)
    (hy : y ∈ rest X D) : dist x y < s := by
  linarith only [N.width T hx hy,T.gap]

lemma Top.rest_far (T : Top X D s) (hx : x ∈ rest X D) (hy : y ∈ active X D) :
    D-s ≤ dist x y := by
  obtain ⟨z,hz,he⟩ := active_support hy
  linarith only [dist_triangle y x z,T.rest_limit hx (active_sub hz),dist_comm y x,he]

lemma Top.rest_diam (T : Top X D s) (hc : 2 ≤ (rest X D).card) :
    ∃ x ∈ rest X D, ∃ y ∈ rest X D, D-s ≤ dist x y := by
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hc
  have hp : (distSet (rest X D)).Nonempty := ⟨_,realize hu hv hn⟩
  let d := (distSet (rest X D)).max' hp
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := (mem_distSet_iff _ d).mp (max'_mem _ hp)
  refine ⟨x,hx,y,hy,?_⟩
  rw [hxy]
  by_contra! hs
  have hd : d ∈ distSet X := hxy ▸ realize (rest_sub hx) (rest_sub hy) hne
  have hlt : d < D := by linarith only [T.positive,hs]
  have hpos := pos_of_mem_distSet hd
  have hv' := T.limit hpos hlt
  have hw' : distMult (rest X D) d ≤ (rest X D).card := by
    apply hopf_pannwitz_aux _ _ rfl _ hpos
    intro a ha b hb
    by_cases h : a = b
    · simpa [h] using hpos.le
    exact le_max' _ _ (realize ha hb h)
  have hz : betweenCount (rest X D) (active X D) d = 0 := by
    apply sum_eq_zero
    intro a ha
    apply card_eq_zero.mpr
    ext b
    simp only [mem_shell,notMem_empty,iff_false]
    exact fun h => (hs.trans_le (T.rest_far ha h.1)).ne h.2.symm
  have hf : distMult X d = distMult (active X D) d + distMult (rest X D) d +
      betweenCount (active X D) (rest X D) d := split_mult active_sub hpos
  rw [between_comm,hz] at hf
  have := T.frequent _ hd hlt.ne
  have := card_rest X D
  omega

theorem Nonbip.ratio (N : Nonbip X D) (T : Top X D s) (hc : 2 ≤ (rest X D).card) :
    2*D ≤ 3*s := by
  obtain ⟨x,hx,y,hy,h⟩ := T.rest_diam hc
  linarith only [h,N.width T hx hy]
end

section

def scaled (r d : ℝ) := d^2 / r^2

structure Chart (r : ℝ) where
  pos : 0 < r
  u : Pt → ℝ
  v : Pt → ℝ
  metric : ∀ x y, scaled r (dist x y) = (u x - u y)^2 + (v x - v y)^2

variable {a b c x y : Pt} {r d s : ℝ}

lemma scaled_le (hr : 0 < r) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    scaled r d ≤ scaled r s ↔ d ≤ s :=
  (div_le_div_iff_of_pos_right (sq_pos_of_pos hr)).trans (sq_le_sq₀ hd hs)

lemma scaled_lt (hr : 0 < r) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    scaled r d < scaled r s ↔ d < s :=
  (div_lt_div_iff_of_pos_right (sq_pos_of_pos hr)).trans (sq_lt_sq₀ hd hs)

lemma scaled_eq (hr : 0 < r) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    scaled r d = scaled r s ↔ d = s :=
  ⟨fun he => le_antisymm ((scaled_le hr hd hs).mp he.le) ((scaled_le hr hs hd).mp he.ge),
    fun h => congrArg _ h⟩

lemma scaled_twice (hr : 0 < r) : scaled (r/2) r = 4 := by
  unfold scaled
  field_simp
  <;> ring

namespace Chart

def mirror (C : Chart r) : Chart r where
  pos := C.pos
  u x := -C.u x
  v := C.v
  metric x y := by rw [C.metric];ring

def swap (C : Chart r) : Chart r where
  pos := C.pos
  u := C.v
  v := C.u
  metric x y := by rw [C.metric,add_comm]

def flip (C : Chart r) : Chart r := C.swap.mirror.swap

lemma inj (C : Chart r) (hu : C.u x = C.u y) (hv : C.v x = C.v y) : x = y := by
  have hh := C.metric x y
  rw [hu,hv] at hh
  have hr := C.pos.ne'
  simpa [scaled,hr] using hh

lemma axis (hr : 0 < r) (he : dist a b = 2*r) :
    ∃ C : Chart r, C.u a = -1 ∧ C.v a = 0 ∧ C.u b = 1 ∧ C.v b = 0 := by
  let u (z : Pt) := along a b z / (2*r^2) - 1
  let v (z : Pt) := turn a b z / (2*r^2)
  have h (x y : Pt) : scaled r (dist x y) = (u x - u y)^2 + (v x - v y)^2 := by
    have hh := coords_dist a b x y
    rw [he] at hh
    unfold u v scaled
    field_simp
    <;> linarith only [hh]
  refine ⟨⟨hr,u,v,h⟩,?_,?_,?_,?_⟩ <;> dsimp [u,v] <;> simp only [along_first,along_last,
    turn_first,turn_last,zero_div,he] <;> first | norm_num | skip
  field_simp
  <;> ring

end Chart

structure Loose (X : Finset Pt) (D s : ℝ) (a b c p : Pt) : Prop extends
    Top X D s, TwoBars X D a b c p where
  ac_le : dist a c ≤ s
  ad_le : dist a p ≤ s
  bc_le : dist b c ≤ s
  bd_le : dist b p ≤ s

variable {X : Finset Pt} {D : ℝ} {p : Pt}

namespace Loose

variable (L : Loose X D s a b c p)
include L

lemma short_ratio : D^2 ≤ 2*s^2 := by
  have he := four_le a b c p
  rw [L.ab,L.cd] at he
  linarith only [he,sq_cap L.ac_le,sq_cap L.ad_le,sq_cap L.bc_le,sq_cap L.bd_le]

lemma square (h : 2*s^2 ≤ D^2) :
    D^2 = 2*s^2 ∧ dist a c = s ∧ dist a p = s ∧ dist b c = s ∧ dist b p = s := by
  have he := four_le a b c p
  rw [L.ab,L.cd] at he
  have f (x y : Pt) (hxy : dist x y ^ 2 = s^2) : dist x y = s :=
    le_antisymm ((sq_le_sq₀ dist_nonneg L.positive.le).mp hxy.le)
      ((sq_le_sq₀ L.positive.le dist_nonneg).mp hxy.ge)
  refine ⟨le_antisymm L.short_ratio h,f _ _ ?_,f _ _ ?_,f _ _ ?_,f _ _ ?_⟩ <;>
    linarith only [he,h,sq_cap L.ac_le,sq_cap L.ad_le,sq_cap L.bc_le,sq_cap L.bd_le]

end Loose
end

section
def box (a b c p : Pt) : Finset Pt := {a,b,c,p}

def sqR (u v : ℝ) := u^2 + v^2
def arm (u v : ℝ) := 1 + sqR u v + 2*u
def toe (u v : ℝ) := 1 + sqR u v - 2*u

structure Square (X : Finset Pt) (D s : ℝ) (a b c p : Pt) (C : Chart (D/2)) : Prop
    extends Loose X D s a b c p where
  norm : scaled (D/2) s = 2
  ua : C.u a = -1
  va : C.v a = 0
  ub : C.u b = 1
  vb : C.v b = 0
  uc : C.u c = 0
  vc : C.v c = -1
  up : C.u p = 0
  vp : C.v p = 1

variable {X : Finset Pt} {D s r : ℝ} {a b c p x y : Pt} {C : Chart (D/2)}

lemma Loose.frame (L : Loose X D s a b c p) (h : 2*s^2 ≤ D^2) :
    ∃ C : Chart (D/2), Square X D s a b c p C := by
  have h₀ := L.pos
  obtain ⟨C,ha,h₁,hb,h₂⟩ := Chart.axis (half_pos h₀) (a := a) (b := b) (by rw [L.ab];ring)
  obtain ⟨he,hac,hap,hbc,hbp⟩ := L.square h
  have hs : scaled (D/2) s = 2 := by
    unfold scaled
    rw [div_pow,he]
    have hp := L.positive
    field_simp
    <;> ring
  have aux (x : Pt) (hx : dist a x = s) (hx' : dist b x = s) :
      C.u x = 0 ∧ (C.v x)^2 = 1 := by
    have f := C.metric a x
    have g := C.metric b x
    rw [ha,h₁,hx,hs] at f
    rw [hb,h₂,hx',hs] at g
    have hi : C.u x = 0 := by linarith only [f,g]
    rw [hi] at f
    exact ⟨hi,by linarith only [f]⟩
  obtain ⟨huc,hvc⟩ := aux c hac hbc
  obtain ⟨hup,hvp⟩ := aux p hap hbp
  have hh : C.v c = -C.v p :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (hvc.trans hvp.symm)).resolve_left
      (fun e => ne_of_length L.cd L.pos (C.inj (huc.trans hup.symm) e))
  rcases sq_eq_one_iff.mp hvc with hv | hv
  · exact ⟨C.flip,L,hs,ha,by change -C.v a = 0;linarith,hb,by change -C.v b = 0;linarith,
      huc,by change -C.v c = -1;linarith,hup,by change -C.v p = 1;linarith⟩
  exact ⟨C,L,hs,ha,h₁,hb,h₂,huc,hv,hup,by linarith⟩

namespace Square

variable (Q : Square X D s a b c p C)
include Q

lemma mirror : Square X D s b a c p C.mirror := by
  refine ⟨⟨Q.toTop,⟨Q.hb,Q.ha,Q.hc,Q.hd,(dist_comm _ _).trans Q.ab,Q.cd,
    Q.bc,Q.bd,Q.ac,Q.ad⟩,Q.bc_le,Q.bd_le,Q.ac_le,Q.ad_le⟩,
    Q.norm,?_,Q.vb,?_,Q.va,?_,Q.vc,?_,Q.vp⟩ <;> simp [Chart.mirror,Q.ua,Q.ub,Q.uc,Q.up]

lemma flip : Square X D s a b p c C.flip := by
  refine ⟨⟨Q.toTop,⟨Q.ha,Q.hb,Q.hd,Q.hc,Q.ab,(dist_comm _ _).trans Q.cd,
    Q.ad,Q.ac,Q.bd,Q.bc⟩,Q.ad_le,Q.ac_le,Q.bd_le,Q.bc_le⟩,
    Q.norm,Q.ua,?_,Q.ub,?_,Q.up,?_,Q.uc,?_⟩ <;> simp [Chart.flip,Chart.mirror,Chart.swap,Q.va,Q.vb,Q.vc,Q.vp]

lemma ab_ne : a ≠ b := ne_of_length Q.ab Q.pos
lemma cp_ne : c ≠ p := ne_of_length Q.cd Q.pos

lemma sub : box a b c p ⊆ active X D :=
  insert_subset_iff.mpr ⟨mem_pin Q.ha Q.hb Q.ab,insert_subset_iff.mpr
    ⟨mem_pin' Q.ha Q.hb Q.ab,insert_subset_iff.mpr
    ⟨mem_pin Q.hc Q.hd Q.cd,singleton_subset_iff.mpr (mem_pin' Q.hc Q.hd Q.cd)⟩⟩⟩

lemma card : (box a b c p).card = 4 := by
  simp [box,Q.ab_ne,Q.ac,Q.ad,Q.bc,Q.bd,Q.cp_ne]

lemma left (x : Pt) : scaled (D/2) (dist x a) = arm (C.u x) (C.v x) := by
  rw [C.metric,Q.ua,Q.va]; unfold arm sqR;ring

lemma right (x : Pt) : scaled (D/2) (dist x b) = toe (C.u x) (C.v x) := by
  rw [C.metric,Q.ub,Q.vb]; unfold toe sqR;ring

lemma bottom (x : Pt) : scaled (D/2) (dist x c) = arm (C.v x) (C.u x) := by
  rw [C.metric,Q.uc,Q.vc]; unfold arm sqR;ring

lemma upper (x : Pt) : scaled (D/2) (dist x p) = toe (C.v x) (C.u x) := by
  rw [C.metric,Q.up,Q.vp]; unfold toe sqR;ring

lemma scaled_pair : D^2 = 2*s^2 := by
  have h := Q.norm
  unfold scaled at h
  rw [div_eq_iff (sq_pos_of_pos C.pos).ne'] at h
  linarith only [h]

lemma sides : dist a c = s ∧ dist a p = s ∧ dist b c = s ∧ dist b p = s :=
  (Q.square Q.scaled_pair.ge).2

end Square
end

section
def summits (k u v : ℝ) : Prop := sqR u v + 2*|u| ≤ k ∧ sqR u v + 2*|v| ≤ k
def InBox (u v : ℝ) := summits 1 u v
def corner : ℝ := (Real.sqrt 3 - 1)/2
def apex : ℝ := (Real.sqrt 7 - 1)/2
def bottomSq : ℝ := 8*corner^2

variable {k r u v x y t : ℝ}

lemma corner_prop : 2*corner^2 + 2*corner = 1 := by
  unfold corner
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma apex_prop : 2*apex^2 + 2*apex = 3 := by
  unfold apex
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

lemma corner_range : 0.366 < corner ∧ corner < 0.367 := by
  have h : 0 ≤ corner + 1/2 := by unfold corner;linarith [Real.sqrt_nonneg 3]
  constructor <;> nlinarith only [h,corner_prop]

lemma apex_range : 0.8228 < apex ∧ apex < 0.8229 := by
  have h : 0 ≤ apex + 1/2 := by unfold apex;linarith [Real.sqrt_nonneg 7]
  constructor <;> nlinarith only [h,apex_prop]

lemma bottom_range : 1 < bottomSq ∧ bottomSq < 1.1 := by
  unfold bottomSq
  constructor <;> nlinarith only [corner_range.1,corner_range.2]

lemma sqR_swap (u v : ℝ) : sqR u v = sqR v u := add_comm _ _
lemma sqR_nonneg (u v : ℝ) : 0 ≤ sqR u v := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma summits_of_bounds (ha : arm u v ≤ 1+k) (hb : toe u v ≤ 1+k)
    (hc : arm v u ≤ 1+k) (hp : toe v u ≤ 1+k) : summits k u v := by
  unfold arm at ha hc
  unfold toe at hb hp
  rw [sqR_swap v] at hc hp
  constructor <;> rw [abs_eq_max_neg,max_def] <;> split <;> linarith

lemma summits.limit (H : summits k u v) (ht : 0 ≤ t) (he : 2*t^2+2*t=k) :
    sqR u v ≤ 2*t^2 ∧ (sqR u v = 2*t^2 → |u| = t ∧ |v| = t) := by
  have hh : ∀ w z : ℝ, sqR w z ≤ 2*t^2 ∨ t < |w| ∨ t < |z| := by
    intro w z
    by_contra! h
    have h₁ := (sq_le_sq₀ (abs_nonneg _) ht).mpr h.2.1
    have h₂ := (sq_le_sq₀ (abs_nonneg _) ht).mpr h.2.2
    rw [sq_abs] at h₁ h₂
    unfold sqR at h
    linarith [h.1]
  constructor
  · rcases hh u v with h|h|h
    · exact h
    · linarith only [he,h,H.1]
    linarith only [he,h,H.2]
  intro h
  have h₁ : |u| ≤ t := by linarith only [he,h,H.1]
  have h₂ : |v| ≤ t := by linarith only [he,h,H.2]
  have hu := (sq_le_sq₀ (abs_nonneg _) ht).mpr h₁
  have hv := (sq_le_sq₀ (abs_nonneg _) ht).mpr h₂
  unfold sqR at h
  rw [← sq_abs u,← sq_abs v] at h
  constructor
  · exact le_antisymm h₁ ((sq_le_sq₀ ht (abs_nonneg _)).mp (by linarith only [hv,h]))
  exact le_antisymm h₂ ((sq_le_sq₀ ht (abs_nonneg _)).mp (by linarith only [hu,h]))

lemma InBox.bound (H : InBox u v) : sqR u v ≤ 2*corner^2 :=
  (summits.limit H (by linarith [corner_range.1] : 0 ≤ corner) corner_prop).1

lemma InBox.equality (H : InBox u v) (h : sqR u v = 2*corner^2) :
    |u| = corner ∧ |v| = corner :=
  (summits.limit H (by linarith [corner_range.1] : 0 ≤ corner) corner_prop).2 h

lemma InBox.small (H : InBox u v) : sqR u v < 0.27 := by
  linarith only [H.bound,corner_prop,corner_range.1]

lemma norm_flip (u v x y : ℝ) :
    sqR (u-x) (v-y) + sqR (u+x) (v+y) = 2*sqR u v + 2*sqR x y := by
  unfold sqR
  ring

lemma InBox.dual (H : InBox u v) (h : summits 3 x y) : sqR (u-x) (v-y) < 4 := by
  have hl := (h.limit (by linarith [apex_range.1] : 0 ≤ apex) apex_prop).1
  linarith only [H.small,hl,apex_prop,apex_range.1,norm_flip u v x y,sqR_nonneg (u+x) (v+y)]

lemma InBox.pair (H : InBox u v) (h : InBox x y) : sqR (u-x) (v-y) ≤ bottomSq := by
  unfold bottomSq
  linarith only [H.bound,h.bound,norm_flip u v x y,sqR_nonneg (u+x) (v+y)]

lemma InBox.far (H : InBox u v) (h : InBox x y) (hf : bottomSq ≤ sqR (u-x) (v-y)) :
    |u| = corner ∧ |v| = corner ∧ x = -u ∧ y = -v := by
  unfold bottomSq at hf
  have hi := norm_flip u v x y
  have hh : sqR (u+x) (v+y) ≤ 0 := by linarith only [hf,H.bound,h.bound,hi]
  have hm : sqR u v = 2*corner^2 := by
    linarith only [hf,H.bound,h.bound,hi,sqR_nonneg (u+x) (v+y)]
  obtain ⟨hu,hv⟩ := H.equality hm
  unfold sqR at hh
  have h₁ : u+x = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (u+x),sq_nonneg (v+y)])
  have h₂ : v+y = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (u+x),sq_nonneg (v+y)])
  exact ⟨hu,hv,by linarith,by linarith⟩
end

end
end Erdos132.First
