import Conjectures.Erdos.P124.Part11
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPQBoundaries
open Finset

variable (M : epqBase)

def epqBase.group (E : Finset epqKey) := E.biUnion M.block
def epqBase.G (i : ℕ) := M.group (epfPlaces M.B 0 i)

lemma epqBase.labels_pos {b : ℕ} (h : b ∈ M.B) :
    ∃ p ∈ M.labels b, epValue p = 1 := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact ⟨(d,0),M.mem_labels.mpr ⟨hd,rfl,M.pos d hd⟩,pow_zero _⟩

lemma epqBase.label_value {b : ℕ} {p : epLabel} (h : p ∈ M.labels b) :
    1 ≤ epValue p ∧ epValue p < b := by
  obtain ⟨hd,rfl,hl⟩ := M.mem_labels.mp h
  have hh := M.min _ hd
  rw [← M.radix _ hd]
  exact ⟨Nat.pow_pos (by omega),Nat.pow_lt_pow_right (by omega) hl⟩

lemma epqBase.lift_value {b : ℕ} {p : epLabel} (h : p ∈ M.labels b) (t : ℕ) :
    epValue (M.lift t p) = epValue p * b^t := by
  obtain ⟨hd,rfl,_⟩ := M.mem_labels.mp h
  simp only [epValue,lift,pow_add,pow_mul,M.radix _ hd]

lemma epqBase.block_value {k : epqKey} {p : epLabel} (h : p ∈ M.block k) :
    k.1^k.2 ≤ epValue p ∧ epValue p < k.1^(k.2+1) := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  obtain ⟨h₁,h₂⟩ := M.label_value hq
  have hp : 0 < k.1 := by omega
  rw [M.lift_value hq,pow_succ']
  exact ⟨Nat.le_mul_of_pos_left _ h₁,Nat.mul_lt_mul_of_pos_right h₂ (by positivity)⟩

lemma epqBase.mem_group {E : Finset epqKey} {p : epLabel} :
    p ∈ M.group E ↔ p.1 ∈ M.D ∧ M.idx p ∈ E := by
  simp only [group,mem_biUnion,M.mem_block]
  exact ⟨fun ⟨k,hk,hp,he⟩ => ⟨hp,he.symm ▸ hk⟩,fun h => ⟨_,h.2,h.1,rfl⟩⟩

lemma epqBase.keys_group (E : Finset epqKey) : M.keys (M.group E) ⊆ E := by
  intro k hk
  obtain ⟨p,hp,hp'⟩ := M.keys_mem.mp hk
  rw [← (M.mem_block.mp hp').2]
  exact (M.mem_group.mp hp).2

lemma epqBase.block_group {E : Finset epqKey} {k : epqKey} (hk : k ∈ E) :
    M.block k ⊆ M.group E := fun _ h => mem_biUnion.mpr ⟨k,hk,h⟩

lemma epqBase.group_piece {U : Finset epLabel} {E : Finset epqKey}
    (hu : U ⊆ M.group E) {k : epqKey} (hk : k ∉ E) : M.piece k U = ∅ :=
  M.piece_empty (fun h => hk (M.keys_group E (M.keys_mono hu h)))

lemma epqBase.places {k : epqKey} {i j : ℕ} :
    k ∈ epfPlaces M.B i j ↔ k.1 ∈ M.B ∧ 2^i ≤ k.1^k.2 ∧ k.1^k.2 < 2^j := by
  simp only [epfPlaces,mem_filter,mem_product,mem_range]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨hk,hv⟩ => ⟨⟨hk,?_⟩,hv⟩⟩
  have hl : 2^k.2 < (2:ℕ)^j := (Nat.pow_le_pow_left (by have := M.bmin hk; omega) _).trans_lt hv.2
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl |>.trans (Nat.lt_succ_self _)

lemma epqBase.place_zero {k : epqKey} {j : ℕ} :
    k ∈ epfPlaces M.B 0 j ↔ k.1 ∈ M.B ∧ k.1^k.2 < 2^j := by
  rw [M.places,pow_zero]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
    ⟨h.1,Nat.pow_pos (by have := M.bmin h.1; omega),h.2⟩⟩

lemma epqBase.group_gap (i j : ℕ) :
    M.G j \ M.G i = M.group (epfPlaces M.B i j) := by
  ext p
  simp only [G,mem_sdiff,M.mem_group,M.place_zero,M.places,not_and,not_lt]
  tauto

lemma epqBase.Gstart : M.G 0 = ∅ := by
  ext p
  simp only [G,M.mem_group,M.place_zero,notMem_empty,iff_false,pow_zero]
  rintro ⟨_,hk,h⟩
  exact h.not_ge (Nat.pow_pos (by have := M.bmin hk; omega))

lemma epqBase.Gmono : Monotone M.G := by
  intro i j h p hp
  obtain ⟨hd,hk⟩ := M.mem_group.mp hp
  obtain ⟨h₁,h₂⟩ := M.place_zero.mp hk
  exact M.mem_group.mpr ⟨hd,M.place_zero.mpr
    ⟨h₁,h₂.trans_le (Nat.pow_le_pow_right (by decide) h)⟩⟩

lemma epqBase.sub_G (i : ℕ) : epgCut M.D i ⊆ M.G i := by
  intro p hp
  obtain ⟨hd,_,hv⟩ := (ep_mem M.min).mp hp
  have hu := M.block_value ((M.mem_block (k:=M.idx p)).mpr ⟨hd,rfl⟩)
  exact M.mem_group.mpr ⟨hd,M.place_zero.mpr
    ⟨mem_image_of_mem _ hd,hu.1.trans_lt hv⟩⟩

lemma epqBase.Gfull {p : epLabel} (hp : p.1 ∈ M.D) : ∃ i, p ∈ M.G i :=
  ⟨epValue p,M.sub_G _ ((ep_mem M.min).mpr ⟨hp,Nat.zero_le _,Nat.lt_two_pow_self⟩)⟩

lemma epqBase.at_cut {p : epLabel} {i : ℕ} (hp : p ∈ epgCut M.D i) :
    (M.idx p).1^(M.idx p).2 < 2^i :=
  (M.place_zero.mp (M.mem_group.mp (M.sub_G i hp)).2).2

lemma epqBase.key_cut {k : epqKey} {i : ℕ} (hk : k ∈ M.keys (epgCut M.D i)) :
    k.1 ∈ M.B ∧ k.1^k.2 < 2^i :=
  M.place_zero.mp (M.keys_group _ (M.keys_mono (M.sub_G i) hk))

lemma epqBase.covers {k : epqKey} {i : ℕ} (h : k.1^(k.2+1) ≤ 2^i) :
    M.block k ⊆ epgCut M.D i :=
  fun _ hp => (ep_mem M.min).mpr
    ⟨(M.mem_block.mp hp).1,Nat.zero_le _,(M.block_value hp).2.trans_le h⟩

end EPQBoundaries

section EPQWeight
open Finset

structure epqWeight (M : epqBase) where
  r : ℕ → epgWeight
  empty : ∀ b, r b ∅ = 1
  pos : ∀ b, ∀ U ⊆ M.labels b, 0 < r b U
  symm : ∀ b, ∀ U ⊆ M.labels b, r b U = r b (M.labels b \ U)

variable {M : epqBase} (W : epqWeight M)

def epqWeight.part (S : Finset epLabel) (k : epqKey) := W.r k.1 (M.piece k S)

noncomputable def epqWeight.w : epgWeight := fun S => ∏ k ∈ M.keys S, W.part S k

lemma epqWeight.pos_part (S : Finset epLabel) (k : epqKey) :
    0 < W.part S k := W.pos _ _ (M.sub_piece k S)

lemma epqWeight.one_part {S : Finset epLabel} {k : epqKey} (hk : k ∉ M.keys S) :
    W.part S k = 1 := by rw [part,M.piece_empty hk,W.empty]

lemma epqWeight.pos_w (S : Finset epLabel) :
    0 < W.w S := prod_pos fun k _ => W.pos_part S k

lemma epqWeight.w_eq {U : Finset epLabel} {E : Finset epqKey} (h : M.keys U ⊆ E) :
    W.w U = ∏ k ∈ E, W.part U k :=
  prod_subset h (fun _ _ hk => W.one_part hk)

lemma epqWeight.at_union {U V : Finset epLabel} {k : epqKey}
    (h : k ∉ M.keys U ∩ M.keys V) :
    W.part (U ∪ V) k = W.part U k * W.part V k := by
  simp only [mem_inter,not_and] at h
  by_cases hk : k ∈ M.keys U
  · rw [W.one_part (h hk),mul_one,part,part,M.piece_union,M.piece_empty (h hk),union_empty]
  · rw [W.one_part hk,one_mul,part,part,M.piece_union,M.piece_empty hk,empty_union]

lemma epqWeight.w_group {U V : Finset epLabel} {E : Finset epqKey}
    (hu : U ⊆ M.group E) (hv : Disjoint V (M.group E)) :
    W.w (U ∪ V) = W.w U * W.w V := by
  have hh : M.keys U ⊆ E := (M.keys_mono hu).trans (M.keys_group E)
  rw [W.w_eq (Subset.refl (M.keys (U ∪ V))),W.w_eq (M.keys_mono (subset_union_left (s₂:=V))),
      W.w_eq (M.keys_mono (subset_union_right (s₁:=U))),← prod_mul_distrib]
  refine prod_congr rfl fun k _ => W.at_union ?_
  intro h
  obtain ⟨hk₁,hk₂⟩ := mem_inter.mp h
  obtain ⟨p,hp,hp'⟩ := M.keys_mem.mp hk₂
  exact disjoint_left.mp hv hp (M.block_group (hh hk₁) hp')

theorem epqWeight.exhaustion : epgProduct M.D W.w M.G where
  start := M.Gstart
  mono := M.Gmono
  all := fun _ _ hp => (M.mem_group.mp hp).1
  full := fun _ hp => M.Gfull hp
  split := fun _ _ _ hu hv => W.w_group hu hv

noncomputable def epqWeight.N :=
  1 + ∑ b ∈ M.B, ∑ U ∈ (M.labels b).powerset, (W.r b U + (W.r b U)⁻¹)

lemma epqWeight.term_pos (b : ℕ) {U : Finset epLabel} (h : U ∈ (M.labels b).powerset) :
    0 ≤ W.r b U + (W.r b U)⁻¹ := by
  have := W.pos _ _ (mem_powerset.mp h)
  positivity

lemma epqWeight.one_N : 1 ≤ W.N :=
  le_add_of_nonneg_right (sum_nonneg fun b _ => sum_nonneg fun _ h => W.term_pos b h)

lemma epqWeight.pos_N : 0 < W.N := zero_lt_one.trans_le W.one_N

lemma epqWeight.bound {b : ℕ} (hb : b ∈ M.B) {U : Finset epLabel}
    (h : U ⊆ M.labels b) : W.r b U ≤ W.N ∧ 1 ≤ W.N * W.r b U := by
  have hp := W.pos _ _ h
  have h₁ : W.r b U + (W.r b U)⁻¹ ≤ W.N := by
    refine le_trans (single_le_sum (f:=fun U => W.r b U + (W.r b U)⁻¹)
      (fun _ hu => W.term_pos b hu) (mem_powerset.mpr h)) ?_
    unfold N
    exact (single_le_sum (f:=fun d => ∑ V ∈ (M.labels d).powerset, (W.r d V + (W.r d V)⁻¹))
      (fun d _ => sum_nonneg fun _ hv => W.term_pos d hv) hb).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(le_add_of_nonneg_right (inv_nonneg.mpr hp.le)).trans h₁,
    (inv_le_iff_one_le_mul₀ hp).mp ((le_add_of_nonneg_left hp.le).trans h₁)⟩

lemma epqWeight.hi {k : epqKey} (hk : k.1 ∈ M.B) (S : Finset epLabel) :
    W.part S k ≤ W.N := (W.bound hk (M.sub_piece _ _)).1

lemma epqWeight.lo {k : epqKey} (hk : k.1 ∈ M.B) (S : Finset epLabel) :
    1 ≤ W.N * W.part S k := (W.bound hk (M.sub_piece _ _)).2

end EPQWeight

section EPQBounds
open Finset

lemma epq_prod_bound {ι : Type*} [DecidableEq ι] {E X : Finset ι}
    {f g : ι → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (hp : ∀ i, 0 ≤ f i) (hq : ∀ i, 0 ≤ g i)
    (h : ∀ i ∈ E, f i ≤ a * g i) (he : ∀ i ∈ E, i ∉ X → f i = g i) :
    (∏ i ∈ E, f i) ≤ a^X.card * ∏ i ∈ E, g i := by
  let c (i : ι) := if i ∈ X then a else 1
  have hh : ∀ i ∈ E, f i ≤ c i * g i := by
    intro i hi
    by_cases hx : i ∈ X
    · simpa [c,hx] using h i hi
    simp [c,hx,he i hi hx]
  apply (prod_le_prod₀ (fun i _ => hp i) hh).trans
  rw [prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hq i)
  unfold c
  rw [← prod_filter,prod_const]
  exact pow_le_pow_right₀ ha (card_le_card fun _ h => (mem_filter.mp h).2)

variable (M : epqBase)

def epqBase.edge (i : ℕ) :=
  (M.keys (epgCut M.D i)).filter fun k => 2^i < k.1^(k.2+1)

lemma epqBase.edge_card (i : ℕ) : (M.edge i).card ≤ M.B.card := by
  have h (k : epqKey) (hk : k ∈ M.edge i) :
      k.1 ∈ M.B ∧ k.2 + 1 = Nat.clog k.1 (2^i) := by
    obtain ⟨hl,hu⟩ := mem_filter.mp hk
    obtain ⟨hb,hk'⟩ := M.key_cut hl
    have hh : 1 < k.1 := by have := M.bmin hb; omega
    exact ⟨hb,le_antisymm ((Nat.lt_clog_iff_pow_lt hh).mpr hk')
      ((Nat.clog_le_iff_le_pow hh).mpr hu.le)⟩
  apply card_le_card_of_injOn Prod.fst (fun k hk => (h k hk).1)
  intro k hk t ht he
  exact Prod.ext he (Nat.add_right_cancel ((h k hk).2.trans
    ((congrArg (fun b => Nat.clog b (2^i)) he).trans (h t ht).2.symm)))

lemma epqBase.clean {k : epqKey} {i : ℕ} (h : k ∈ M.keys (epgCut M.D i))
    (hk : k ∉ M.edge i) : M.block k ⊆ epgCut M.D i :=
  M.covers (le_of_not_gt (fun hl => hk (mem_filter.mpr ⟨h,hl⟩)))

lemma epqBase.straddle {U V : Finset epLabel} {i : ℕ}
    (hu : U ⊆ epgCut M.D i) (hv : Disjoint V (epgCut M.D i)) :
    M.keys U ∩ M.keys V ⊆ M.edge i := by
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_inter.mp hk
  obtain ⟨p,hp,hp'⟩ := M.keys_mem.mp hk₂
  exact by_contra fun h => disjoint_left.mp hv hp (M.clean (M.keys_mono hu hk₁) h hp')

lemma epqBase.gap_card (i j : ℕ) (h : i ≤ j) :
    (epgCut M.D j \ epgCut M.D i).card ≤ M.D.card * (j-i) := by
  have hv : ∀ k ≥ i, (epgCut M.D k).card ≤ (epgCut M.D i).card + M.D.card * (k-i) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hh := epg_band_card M.min k
      rw [epgBand,card_sdiff_of_subset (epg_cut_mono M.D (Nat.le_succ k))] at hh
      change (epgCut M.D (k+1)).card - (epgCut M.D k).card ≤ M.D.card at hh
      rw [show k+1-i = k-i+1 by omega,Nat.mul_add,Nat.mul_one]
      omega
  rw [card_sdiff_of_subset (epg_cut_mono M.D h)]
  have := hv j h
  omega

variable {M} (W : epqWeight M)

lemma epqWeight.parts_compare (k : epqKey) (hk : k.1 ∈ M.B)
    (U V : Finset epLabel) :
    W.part (U ∪ V) k ≤ W.N^3 * (W.part U k * W.part V k) ∧
    W.part U k * W.part V k ≤ W.N^3 * W.part (U ∪ V) k := by
  have hn := W.pos_N
  have hh := one_le_mul_of_one_le_of_one_le
    (W.lo (k:=k) hk U) (W.lo (k:=k) hk V)
  constructor
  · apply (W.hi hk (U ∪ V)).trans
    exact (le_mul_of_one_le_right hn.le hh).trans_eq (by ring)
  · apply (mul_le_mul (W.hi hk U) (W.hi hk V) (W.pos_part V k).le hn.le).trans
    exact (le_mul_of_one_le_right (by positivity)
      (W.lo (k:=k) hk (U ∪ V))).trans_eq (by ring)

lemma epqWeight.compare {U V : Finset epLabel} {i : ℕ}
    (hu : U ⊆ epgCut M.D i) (hv : Disjoint V (epgCut M.D i)) :
    W.w (U ∪ V) ≤ (W.N^3)^M.B.card * (W.w U * W.w V) ∧
    W.w U * W.w V ≤ (W.N^3)^M.B.card * W.w (U ∪ V) := by
  let E := M.keys (U ∪ V)
  let f (k : epqKey) := W.part (U ∪ V) k
  let g (k : epqKey) := W.part U k * W.part V k
  have hn := one_le_pow₀ (n:=3) W.one_N
  have hf : ∀ k, 0 ≤ f k := fun k => (W.pos_part _ k).le
  have hg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (W.pos_part _ k).le (W.pos_part _ k).le
  have hh : ∀ k ∈ E, f k ≤ W.N^3 * g k ∧ g k ≤ W.N^3 * f k :=
    fun k hk => W.parts_compare k (M.key_mem hk) U V
  have he : ∀ k ∈ E, k ∉ M.edge i → f k = g k :=
    fun _ _ h => W.at_union (fun hk => h (M.straddle hu hv hk))
  rw [W.w_eq (Subset.refl (M.keys (U ∪ V))),W.w_eq (M.keys_mono (subset_union_left (s₂:=V))),
      W.w_eq (M.keys_mono (subset_union_right (s₁:=U))),← prod_mul_distrib]
  exact ⟨(epq_prod_bound hn hf hg (fun k hk => (hh k hk).1) he).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (M.edge_card i)) (prod_nonneg fun k _ => hg k)),
    (epq_prod_bound hn hg hf (fun k hk => (hh k hk).2) (fun k hk h => (he k hk h).symm)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (M.edge_card i)) (prod_nonneg fun k _ => hf k))⟩

end EPQBounds

section EPQRegular
open Finset

variable {M : epqBase} (W : epqWeight M)

lemma epqWeight.flip {i : ℕ} {S : Finset epLabel} (hs : S ⊆ epgCut M.D i) :
    W.w S ≤ (W.N^3)^M.B.card * W.w (epgCut M.D i \ S) := by
  let T := epgCut M.D i \ S
  let E := M.keys (epgCut M.D i)
  have he (k : epqKey) (hk : k ∈ E) (hn : k ∉ M.edge i) : W.part S k = W.part T k := by
    unfold part T
    rw [M.piece_sdiff,M.piece_full (M.clean hk hn)]
    exact W.symm _ _ (M.sub_piece k S)
  have ha := W.pos_N
  have hn := one_le_pow₀ (n:=3) W.one_N
  have hh (k : epqKey) (hk : k ∈ E) : W.part S k ≤ W.N^3 * W.part T k := by
    have hb := M.key_mem hk
    refine (W.hi hb S).trans ?_
    have h₁ := le_mul_of_one_le_right ha.le (W.lo (k:=k) hb T)
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ W.one_N (by decide : 2 ≤ 3)) (W.pos_part T k).le
    exact h₁.trans (le_trans (le_of_eq (by ring)) h₂)
  rw [W.w_eq (M.keys_mono hs),W.w_eq (M.keys_mono (show T ⊆ epgCut M.D i from sdiff_subset))]
  exact (epq_prod_bound hn (fun k => (W.pos_part _ k).le)
    (fun k => (W.pos_part _ k).le) hh he).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (M.edge_card i))
      (prod_nonneg fun k _ => (W.pos_part _ k).le))

lemma epqBase.keys_card (M : epqBase) (S : Finset epLabel) :
    (M.keys S).card ≤ S.card := card_image_le.trans (card_filter_le _ _)

lemma epqWeight.upper (S : Finset epLabel) : W.w S ≤ W.N^S.card := by
  apply le_trans _ (pow_le_pow_right₀ W.one_N (M.keys_card S))
  rw [← prod_const]
  exact prod_le_prod₀ (fun k _ => (W.pos_part _ k).le) fun k h => W.hi (M.key_mem h) S

lemma epqWeight.lower (S : Finset epLabel) : 1 ≤ W.N^S.card * W.w S := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ W.one_N (M.keys_card S)) (W.pos_w S).le)
  rw [← prod_const,w,← prod_mul_distrib]
  simpa using prod_le_prod₀ (s:=M.keys S) (f:=fun k => (1:ℝ))
    (fun _ _ => zero_le_one) (fun k h => W.lo (M.key_mem h) S)

theorem epqWeight.floor : epkFloor M.D W.w (W.N^M.D.card) := by
  refine ⟨one_le_pow₀ W.one_N,fun i j h V hv => ?_⟩
  rw [← pow_mul]
  have hh := (card_le_card hv).trans (M.gap_card i j h)
  exact (W.lower V).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ W.one_N hh) (W.pos_w _).le)

lemma epqWeight.band (i : ℕ) :
    ∑ S ∈ (epgBand M.D i).powerset, W.w S ≤ (2*W.N)^M.D.card := by
  let E := epgBand M.D i
  have h : E.card ≤ M.D.card := epg_band_card M.min i
  have hn := W.pos_N
  apply le_trans (b:=∑ _ ∈ E.powerset, W.N^M.D.card) (sum_le_sum
    (fun S hS => (W.upper S).trans (pow_le_pow_right₀ W.one_N
      ((card_le_card (mem_powerset.mp hS)).trans h))))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

noncomputable def epqWeight.A : ℝ := max ((W.N^3)^M.B.card) ((2*W.N)^M.D.card)

theorem epqWeight.regular : epgRegular M.D W.w W.A where
  one := (one_le_pow₀ (one_le_pow₀ W.one_N)).trans (le_max_left _ _)
  pos := W.pos_w
  high := fun _ _ _ hu hv => (W.compare hu hv).1.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (W.pos_w _).le (W.pos_w _).le))
  low := fun _ _ _ hu hv => (W.compare hu hv).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (W.pos_w _).le)
  flip := fun _ _ hs => (W.flip hs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (W.pos_w _).le)
  band := fun i => (W.band i).trans (le_max_right _ _)

end EPQRegular

section EPQDigit
open Finset

def epqBase.valid (M : epqBase) := ∀ b ∈ M.B, epWeight (M.labels b) < b

def epqBase.independent (M : epqBase) :=
  ∀ b ∈ M.B, ∀ d ∈ M.B, b ≠ d → ∀ i j : ℕ, 0 < i → 0 < j → b^i ≠ d^j

variable {M : epqBase} (W : epqWeight M)

lemma epqBase.gcd (M : epqBase) (hg : M.D.gcd id = 1) : M.B.gcd id = 1 := by
  by_contra hn
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hn
  have hh : p ∣ M.D.gcd id := by
    refine dvd_gcd (fun d hd => ?_)
    have he : p ∣ M.R d := hp'.trans (gcd_dvd (mem_image_of_mem M.R hd))
    rw [← M.radix d hd] at he
    exact hp.dvd_of_dvd_pow he
  rw [hg] at hh
  exact hp.not_dvd_one hh

lemma epqBase.subtotal (hm : M.valid) {b : ℕ} (hb : b ∈ M.B)
    {U : Finset epLabel} (h : U ⊆ M.labels b) : epWeight U < b :=
  lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)) (hm b hb)

noncomputable def epqWeight.Z (b : ℕ) := ∑ U ∈ (M.labels b).powerset, W.r b U
noncomputable def epqWeight.digit (b x : ℕ) :=
  ∑ U ∈ (M.labels b).powerset with epWeight U = x, W.r b U
noncomputable def epqWeight.p (b x : ℕ) := W.digit b x / W.Z b

lemma epqWeight.one_Z (b : ℕ) : 1 ≤ W.Z b := by
  rw [← W.empty b]
  exact single_le_sum (f:=W.r b) (fun _ h => (W.pos _ _ (mem_powerset.mp h)).le)
    (mem_powerset.mpr (empty_subset _))

lemma epqWeight.pos_Z (b : ℕ) : 0 < W.Z b := zero_lt_one.trans_le (W.one_Z b)

lemma epqWeight.digit_nn (b x : ℕ) : 0 ≤ W.digit b x :=
  sum_nonneg fun U hu => (W.pos _ _ (mem_powerset.mp (mem_filter.mp hu).1)).le

lemma epqWeight.digit_pos {b x : ℕ} {S : Finset epLabel}
    (hs : S ⊆ M.labels b) (he : epWeight S = x) : 0 < W.digit b x :=
  (W.pos _ _ hs).trans_le (single_le_sum (f:=W.r b)
    (fun U hu => (W.pos _ _ (mem_powerset.mp (mem_filter.mp hu).1)).le)
    (mem_filter.mpr ⟨mem_powerset.mpr hs,he⟩))

lemma epqWeight.nn (b x : ℕ) : 0 ≤ W.p b x :=
  div_nonneg (W.digit_nn b x) (W.pos_Z b).le

lemma epqWeight.mass (hm : M.valid) {b : ℕ} (hb : b ∈ M.B) :
    ∑ x ∈ range b, W.p b x = 1 := by
  unfold p digit
  rw [← sum_div,sum_fiberwise_of_maps_to (g:=epWeight)
    (fun U hu => mem_range.mpr (epqBase.subtotal hm hb (mem_powerset.mp hu))) (W.r b)]
  exact div_self (W.pos_Z b).ne'

lemma epqWeight.digit_zero (b : ℕ) : W.digit b 0 = 1 := by
  have he : ((M.labels b).powerset.filter (fun U => epWeight U = 0)) = {∅} := by
    ext U
    simp only [mem_filter,mem_powerset,mem_singleton]
    constructor
    · rintro ⟨hu,hu'⟩
      by_contra hn
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
      have hh := (M.label_value (hu hp)).1
      have hv : epValue p ≤ epWeight U := single_le_sum (f:=epValue) (fun _ _ => Nat.zero_le _) hp
      omega
    · rintro rfl
      simp [epWeight]
  rw [digit,he,sum_singleton,W.empty]

lemma epqWeight.left (b : ℕ) : W.p b 0 = (W.Z b)⁻¹ := by
  rw [p,W.digit_zero,one_div]

lemma epqWeight.next {b : ℕ} (hb : b ∈ M.B) : 0 < W.p b 1 := by
  obtain ⟨p,hp,hv⟩ := M.labels_pos hb
  exact div_pos (W.digit_pos (singleton_subset_iff.mpr hp) (by simpa [epWeight] using hv)) (W.pos_Z b)

theorem epqWeight.model (hm : M.valid) (hi : M.independent) (hg : M.D.gcd id = 1) :
    epfModel M.B W.p where
  radix := fun _ h => le_trans (by decide : 2 ≤ 3) (M.bmin h)
  independent := hi
  gcd := M.gcd hg
  nonneg := fun b _ => W.nn b
  mass := fun _ hb => W.mass hm hb
  left := fun b _ => by rw [W.left]; exact inv_pos.mpr (W.pos_Z b)
  next := fun _ h => W.next h

end EPQDigit

section EPQWords
open Finset

abbrev epqTuple (E : Finset epqKey) := E → Finset epLabel

variable (M : epqBase) {E : Finset epqKey}

def epqBase.pack (E : Finset epqKey) (S : Finset epLabel) : epqTuple E :=
  fun k => M.piece k S

def epqBase.unpack (z : epqTuple E) :=
  (M.group E).filter fun p => ∀ k : E, M.idx p = k.val → M.pat p ∈ z k

def epqBase.tuples (E : Finset epqKey) :=
  Fintype.piFinset (fun k : E => (M.labels k.1.1).powerset)

lemma epqBase.mem_tuples {z : epqTuple E} :
    z ∈ M.tuples E ↔ ∀ k : E, z k ⊆ M.labels k.1.1 := by
  simp only [tuples,Fintype.mem_piFinset,mem_powerset]

lemma epqBase.pack_mem (E : Finset epqKey) (U : Finset epLabel) :
    M.pack E U ∈ M.tuples E := M.mem_tuples.mpr fun k => M.sub_piece k U

lemma epqBase.unpack_sub (z : epqTuple E) : M.unpack z ⊆ M.group E := filter_subset _ _

lemma epqBase.unpack_pack {U : Finset epLabel} (h : U ⊆ M.group E) :
    M.unpack (M.pack E U) = U := by
  ext p
  simp only [unpack,mem_filter,pack,M.mem_piece]
  constructor
  · intro hp
    have hu := hp.2 ⟨M.idx p,(M.mem_group.mp hp.1).2⟩ rfl
    simpa [M.lift_pat] using hu.2
  · intro hp
    refine ⟨h hp,fun k he => ?_⟩
    rw [← he,M.lift_pat]
    exact ⟨M.pat_mem (M.mem_group.mp (h hp)).1,hp⟩

lemma epqBase.pack_unpack {z : epqTuple E} (h : z ∈ M.tuples E) :
    M.pack E (M.unpack z) = z := by
  funext k
  ext p
  simp only [pack,M.mem_piece,unpack,mem_filter]
  constructor
  · intro hp
    have ht := hp.2.2 k (M.idx_lift hp.1 k.1.2)
    rwa [M.pat_lift hp.1] at ht
  · intro hp
    have hh := M.mem_tuples.mp h k hp
    refine ⟨hh,M.block_group k.property (mem_image_of_mem _ hh),?_⟩
    intro l he
    have hkl : k = l := Subtype.ext ((M.idx_lift hh k.1.2).symm.trans he)
    rwa [M.pat_lift hh,← hkl]

def epqTotal (z : epqTuple E) : ℕ :=
  ∑ k : E, epWeight (z k) * k.1.1^k.1.2

lemma epqBase.total_piece {U : Finset epLabel} (hu : ∀ p ∈ U, p.1 ∈ M.D) (k : epqKey) :
    epWeight (M.piece k U) * k.1^k.2 = ∑ p ∈ U with M.idx p = k, epValue p := by
  have he : U ∩ M.block k = U.filter (fun p => M.idx p = k) := by
    ext p
    simp only [mem_inter,M.mem_block,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu _ h.1,h.2⟩⟩
  have h (p : epLabel) (hp : p ∈ U ∩ M.block k) :
      M.lift k.2 (M.pat p) = p ∧ M.pat p ∈ M.labels k.1 := by
    obtain ⟨hd,rfl⟩ := M.mem_block.mp (mem_inter.mp hp).2
    exact ⟨M.lift_pat _,M.pat_mem hd⟩
  have hi : Set.InjOn M.pat (↑(U ∩ M.block k) : Set epLabel) := by
    intro p hp q hq he
    exact (h p hp).1.symm.trans ((congrArg (M.lift k.2) he).trans (h q hq).1)
  rw [epWeight,piece,sum_image hi,sum_mul,← he]
  exact sum_congr rfl fun p hp => (M.lift_value (h p hp).2 k.2).symm.trans
    (congrArg epValue (h p hp).1)

lemma epqBase.total_pack {U : Finset epLabel} (hu : U ⊆ M.group E) :
    epqTotal (M.pack E U) = epWeight U := by
  have hv := fun p hp => M.mem_group.mp (hu (x:=p) hp)
  unfold epqTotal pack
  rw [sum_coe_sort E (fun k => epWeight (M.piece k U) * k.1^k.2)]
  simp_rw [M.total_piece (fun p hp => (hv p hp).1)]
  exact sum_fiberwise_of_maps_to (fun p hp => (hv p hp).2) epValue

noncomputable def epqWeight.raw {M : epqBase} (W : epqWeight M) (z : epqTuple E) : ℝ :=
  ∏ k : E, W.r k.1.1 (z k)

variable {M} (W : epqWeight M)

lemma epqWeight.raw_pack {U : Finset epLabel} (hu : U ⊆ M.group E) :
    W.raw (M.pack E U) = W.w U := by
  rw [W.w_eq ((M.keys_mono hu).trans (M.keys_group E))]
  exact prod_coe_sort _ (W.part U)

theorem epqWeight.sum_pack (E : Finset epqKey) (f : ℕ → ℝ) :
    ∑ S ∈ (M.group E).powerset, W.w S * f (epWeight S) =
      ∑ z ∈ M.tuples E, W.raw z * f (epqTotal z) := by
  refine sum_bij' (fun U _ => M.pack E U) (fun z _ => M.unpack z)
    (fun U _ => M.pack_mem E U) (fun z _ => mem_powerset.mpr (M.unpack_sub z))
    (fun _ hu => M.unpack_pack (mem_powerset.mp hu)) (fun _ hz => M.pack_unpack hz) ?_
  intro U hu
  rw [M.total_pack (mem_powerset.mp hu),W.raw_pack (mem_powerset.mp hu)]

end EPQWords

section EPQProduct
open Finset
open scoped Classical

variable {M : epqBase} {E : Finset epqKey}

def epqBase.record (M : epqBase) (h : ∀ k ∈ E, k.1 ∈ M.B) (z : epqTuple E) :
    epfWord E :=
  fun k => ⟨epWeight (z k) % k.1.1,Nat.mod_lt _ (by have := M.bmin (h k k.property); omega)⟩

lemma epqBase.record_apply (hm : M.valid) (h : ∀ k ∈ E, k.1 ∈ M.B)
    {z : epqTuple E} (hz : z ∈ M.tuples E) (k : E) :
    (M.record h z k).val = epWeight (z k) :=
  Nat.mod_eq_of_lt (epqBase.subtotal hm (h _ k.property) (M.mem_tuples.mp hz k))

lemma epqBase.record_value (hm : M.valid) (h : ∀ k ∈ E, k.1 ∈ M.B)
    {z : epqTuple E} (hz : z ∈ M.tuples E) :
    epfValue (M.record h z) = epqTotal z := by
  apply sum_congr rfl
  intro k _
  rw [epqBase.record_apply hm h hz k]

lemma epqBase.record_fiber (hm : M.valid) (h : ∀ k ∈ E, k.1 ∈ M.B)
    (u : epfWord E) :
    (M.tuples E).filter (fun z => M.record h z = u) =
      Fintype.piFinset (fun k : E =>
        (M.labels k.1.1).powerset.filter (fun S => epWeight S = (u k).val)) := by
  ext z
  rw [mem_filter,Fintype.mem_piFinset]
  constructor
  · rintro ⟨hz,rfl⟩ k
    exact mem_filter.mpr ⟨mem_powerset.mpr (M.mem_tuples.mp hz k),
      (epqBase.record_apply hm h hz k).symm⟩
  · intro hu
    have hz := M.mem_tuples.mpr (fun k => mem_powerset.mp (mem_filter.mp (hu k)).1)
    exact ⟨hz,funext fun k => Fin.ext
      ((epqBase.record_apply hm h hz k).trans (mem_filter.mp (hu k)).2)⟩

variable (W : epqWeight M)

noncomputable def epqWeight.vol (E : Finset epqKey) := ∏ k ∈ E, W.Z k.1

lemma epqWeight.pos_vol (E : Finset epqKey) : 0 < W.vol E :=
  prod_pos fun _ _ => W.pos_Z _

lemma epqWeight.record_sum (hm : M.valid) (h : ∀ k ∈ E, k.1 ∈ M.B) (u : epfWord E) :
    ∑ z ∈ M.tuples E with M.record h z = u, W.raw z = W.vol E * epfProb W.p u := by
  rw [epqBase.record_fiber hm h u]
  unfold raw vol epfProb
  rw [← prod_coe_sort E (fun k => W.Z k.1),← prod_mul_distrib]
  have hw (k : E) : W.Z k.1.1 * W.p k.1.1 (u k).val = W.digit k.1.1 (u k).val :=
    mul_div_cancel₀ _ (W.pos_Z _).ne'
  simp_rw [hw]
  exact (prod_univ_sum (fun k : E =>
    (M.labels k.1.1).powerset.filter (fun S => epWeight S = (u k).val))
    (fun k S => W.r k.1.1 S)).symm

theorem epqWeight.sum_records (hm : M.valid) (h : ∀ k ∈ E, k.1 ∈ M.B) (f : ℕ → ℝ) :
    ∑ S ∈ (M.group E).powerset, W.w S * f (epWeight S) =
      ∑ u : epfWord E, epfProb W.p u * (W.vol E * f (epfValue u)) := by
  rw [W.sum_pack,← sum_fiberwise_of_maps_to (s:=M.tuples E) (g:=M.record h)
    (fun z _ => mem_univ _) (fun z => W.raw z * f (epqTotal z))]
  apply sum_congr rfl
  intro u _
  rw [mul_left_comm,← mul_assoc,← W.record_sum hm h u,sum_mul]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hz',rfl⟩ := mem_filter.mp hz
  rw [epqBase.record_value hm h hz']

lemma epqWeight.sum_dyadic (hm : M.valid) (i j : ℕ) (f : ℕ → ℝ) :
    ∑ S ∈ (M.G j \ M.G i).powerset, W.w S * f (epWeight S) =
      W.vol (epfPlaces M.B i j) *
        ∑ u : epfWord (epfPlaces M.B i j), epfProb W.p u * f (epfValue u) := by
  rw [M.group_gap,W.sum_records hm (fun k hk => (M.places.mp hk).1),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end EPQProduct

section EPQProfile
open Finset Filter
open scoped Pointwise

variable {M : epqBase} {W : epqWeight M} {f : epgFunc} {a : ℝ}

theorem epq_profile (hm : M.valid) (hf : epgProfile W.w M.G f) (i : ℕ) (hz : f i 0 = 0) :
    epfProfile M.B W.p i (f i) := by
  refine ⟨hf.nonneg i,hz,hf.nonzero i,?_,?_⟩
  · intro q hq
    obtain ⟨C,_,hc⟩ := hf.growth i q hq
    exact ⟨C,hc⟩
  · intro u hu
    let E := epfPlaces M.B i u
    refine ⟨fun z => W.vol E * f u z,fun z =>
      mul_nonneg (W.pos_vol E).le (hf.nonneg u z),?_⟩
    intro n
    rw [hf.convolve i u hu n,M.group_gap]
    exact W.sum_records hm (E:=E) (fun k hk => (M.places.mp hk).1)
      (fun z => f u (n-z))

theorem epq_failure (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹)
    (hg : M.D.gcd id = 1) (hm : M.valid)
    (ha : 1 < a) (hu : epkUpper M.D W.w a) (hl : epkMany M.D W.w a)
    {k : ℕ} (h : ¬ ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k) :
    ∃ (i : ℕ) (g : ℤ → ℝ), epfProfile M.B W.p i g := by
  have hr := epk_rates M.min hs hg W.regular W.floor ha hu hl
  obtain ⟨L,C,h₂⟩ := hr 2 (by norm_num)
  obtain ⟨f,i,hf,hi,_⟩ := epg_obstruction M.min W.regular (epg_harnack M.min hs W.regular hr)
    W.exhaustion (fun _ hn => epg_pos_of_rates M.min hs h₂ hn) h
  exact ⟨i,f i,epq_profile hm hf i hi⟩

def epqStrong (B : Finset ℕ) (p : ℕ → ℕ → ℝ) :=
  ∃ ζ : ℕ → ℝ, 1 < ∑ b ∈ B, ζ b ∧
    ∀ b ∈ B, 0 ≤ ζ b ∧ ∀ z < b, p b z ≤ Real.exp (-ζ b * Real.log b)

lemma epq_admissible {B : Finset ℕ} {p : ℕ → ℕ → ℝ}
    (hp : epfModel B p) (h : epqStrong B p) : epBAdmissible B p := by
  obtain ⟨ζ,hζ,hζ'⟩ := h
  refine ⟨⟨fun i => hp.radix _ i.property,?_⟩,fun b hb z _ => hp.nonneg b hb z,hp.mass,
    ζ,hζ.le,fun b hb => (hζ' b hb).2⟩
  intro i j hne
  exact hp.independent _ i.property _ j.property (fun e => hne (Subtype.ext e))

end EPQProfile

section EPQIndex
open Finset

variable (M : epqBase) {i u : ℕ}

def epqBase.lo (i : ℕ) (b : M.B) := Nat.clog b.1 (2^i)
def epqBase.len (i u : ℕ) (b : M.B) := M.lo u b - M.lo i b
abbrev epqBase.slots (i u : ℕ) := Σ b : M.B, Fin (M.len i u b)

lemma epqBase.lo_bound (i : ℕ) (b : M.B) :
    2^i ≤ b.val^(M.lo i b) ∧ b.val^(M.lo i b) < b.val * 2^i := by
  have hb : 1 < b.val := by have := M.bmin b.property; omega
  refine ⟨Nat.le_pow_clog hb _,?_⟩
  unfold lo
  cases h : Nat.clog b.val (2^i) with
  | zero =>
    rw [pow_zero]
    exact hb.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  | succ m =>
    have hh := (Nat.lt_clog_iff_pow_lt hb).mp
      (show m < Nat.clog b.val (2^i) by omega)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hh (by omega)

lemma epqBase.lo_len (h : i ≤ u) (b : M.B) :
    M.lo i b + M.len i u b = M.lo u b :=
  Nat.add_sub_of_le (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by decide) h))

lemma epqBase.pos_slot (i u : ℕ) (b : M.B) (j : Fin (M.len i u b)) :
    (b.val,M.lo i b+j.val) ∈ epfPlaces M.B i u := by
  have hb : 1 < b.val := by have := M.bmin b.property; omega
  have hh : M.lo i b + j.val < M.lo u b := by
    have := j.isLt
    unfold len at this
    omega
  exact M.places.mpr ⟨b.property,(Nat.clog_le_iff_le_pow hb).mp (Nat.le_add_right _ _),
    (Nat.lt_clog_iff_pow_lt hb).mp hh⟩

def epqBase.slot (i u : ℕ) (s : M.slots i u) : ↥(epfPlaces M.B i u) :=
  ⟨(s.1.val,M.lo i s.1+s.2.val),M.pos_slot i u _ _⟩

lemma epqBase.slot_inj (i u : ℕ) : Function.Injective (M.slot i u) := by
  rintro ⟨b,j⟩ ⟨c,k⟩ h
  have h₁ : b = c := Subtype.ext (congrArg (fun z => z.1.1) h)
  subst c
  have h₂ : j = k := Fin.ext (Nat.add_left_cancel
    (show M.lo i b + j.val = M.lo i b + k.val from congrArg (fun z => z.1.2) h))
  subst k
  rfl

lemma epqBase.slot_surj (i u : ℕ) : Function.Surjective (M.slot i u) := by
  rintro ⟨⟨b,t⟩,ht⟩
  obtain ⟨hb,h₁,h₂⟩ := M.places.mp ht
  have hb' : 1 < b := by have := M.bmin hb; exact lt_of_lt_of_le (by decide : 1 < 3) this
  have hl := (Nat.clog_le_iff_le_pow hb').mpr h₁
  have hu := (Nat.lt_clog_iff_pow_lt hb').mpr h₂
  let c : M.B := ⟨b,hb⟩
  change M.lo i c ≤ t at hl
  change t < M.lo u c at hu
  refine ⟨⟨c,⟨t-M.lo i c,by unfold len; omega⟩⟩,Subtype.ext ?_⟩
  exact Prod.ext rfl (Nat.add_sub_of_le hl)

noncomputable def epqBase.slotsEquiv (i u : ℕ) : M.slots i u ≃ ↥(epfPlaces M.B i u) :=
  Equiv.ofBijective (M.slot i u) ⟨M.slot_inj i u,M.slot_surj i u⟩

def epqBase.read (z : epfWord (epfPlaces M.B i u)) : epBWord M.B (M.len i u) :=
  fun b j => z (M.slot i u ⟨b,j⟩)

lemma epqBase.read_inj (i u : ℕ) :
    Function.Injective (M.read (i:=i) (u:=u)) := by
  intro z y h
  funext k
  obtain ⟨⟨b,j⟩,rfl⟩ := M.slot_surj i u k
  exact congrFun (congrFun h b) j

lemma epqBase.read_value (z : epfWord (epfPlaces M.B i u)) :
    epBValue (M.lo i) (M.read z) = epfValue z := by
  unfold epfValue
  rw [← (M.slotsEquiv i u).sum_comp,Fintype.sum_sigma]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  exact Nat.mul_comm _ _

lemma epqBase.read_prob (p : ℕ → ℕ → ℝ) (z : epfWord (epfPlaces M.B i u)) :
    epBWeight p (M.read z) = epfProb p z := by
  unfold epfProb
  rw [← (M.slotsEquiv i u).prod_comp,Fintype.prod_sigma]
  rfl

lemma epqBase.volume (f : ℕ → ℝ) (i u : ℕ) :
    ∏ k ∈ epfPlaces M.B i u, f k.1 = ∏ b : M.B, f b.1 ^ M.len i u b := by
  rw [← prod_coe_sort _ (fun k : epqKey => f k.1),← (M.slotsEquiv i u).prod_comp,Fintype.prod_sigma]
  apply prod_congr rfl
  intro b _
  change (∏ _ : Fin (M.len i u b), f b.1) = _
  simp

end EPQIndex

section EPQVolume
open Finset Real

variable {M : epqBase} (W : epqWeight M)

noncomputable def epqWeight.s := ∑ b ∈ M.B, log (W.Z b) / log b

noncomputable def epqWeight.rate := exp ((W.s-1)*log 2)

noncomputable def epqWeight.reserve := ∏ b ∈ M.B, W.Z b

lemma epqBase.log_pos {b : ℕ} (M : epqBase) (hb : b ∈ M.B) : 0 < log b :=
  Real.log_pos (by exact_mod_cast (show 1 < b by have := M.bmin hb; omega))

lemma epqWeight.s_gt (h : epqStrong M.B W.p) : 1 < W.s := by
  obtain ⟨ζ,hζ,hζ'⟩ := h
  apply hζ.trans_le
  apply sum_le_sum
  intro b hb
  have hp := W.pos_Z b
  have hh := (hζ' b hb).2 0 (by have := M.bmin hb; omega)
  rw [W.left,← log_le_log_iff (by positivity) (exp_pos _),log_inv,log_exp] at hh
  rw [le_div_iff₀ (M.log_pos hb)]
  linarith

lemma epqWeight.rate_pos : 0 < W.rate := exp_pos _

lemma epqWeight.rate_gt (h : epqStrong M.B W.p) : 1 < W.rate :=
  one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr (W.s_gt h)) (Real.log_pos (by norm_num)))

lemma epqWeight.log_rate (n : ℕ) :
    log ((2*W.rate)^n) = (n:ℝ)*log 2 * W.s := by
  rw [log_pow,log_mul (by norm_num) W.rate_pos.ne',rate,log_exp]
  ring

lemma epqWeight.reserve_pos : 0 < W.reserve := prod_pos fun _ _ => W.pos_Z _

lemma epqBase.len_bounds (M : epqBase) {i u : ℕ} (h : i ≤ u) (b : M.B) :
    let a := ((u:ℝ)-i) * log 2
    let x := (M.len i u b:ℝ) * log b.val
    a ≤ x + log b.val ∧ x ≤ a + log b.val := by
  have hb : (0:ℝ) < b.val := by exact_mod_cast (show 0 < b.val by have := M.bmin b.property; omega)
  have he (j : ℕ) :
      (j:ℝ)*log 2 ≤ (M.lo j b:ℝ)*log b.val ∧
        (M.lo j b:ℝ)*log b.val ≤ log b.val + (j:ℝ)*log 2 := by
    obtain ⟨h₁,h₂⟩ := M.lo_bound j b
    have hu := log_le_log (by positivity : 0 < (2:ℝ)^j)
      (by exact_mod_cast h₁ : (2:ℝ)^j ≤ (b.val:ℝ)^(M.lo j b))
    have hv := log_le_log (by positivity : 0 < (b.val:ℝ)^(M.lo j b))
      (by exact_mod_cast h₂.le : (b.val:ℝ)^(M.lo j b) ≤ b.val * (2:ℝ)^j)
    rw [log_mul (by positivity) (by positivity)] at hv
    simpa only [log_pow] using And.intro hu hv
  obtain ⟨h₁,h₂⟩ := he i
  obtain ⟨h₃,h₄⟩ := he u
  rw [← M.lo_len h b,Nat.cast_add] at h₃ h₄
  dsimp only
  constructor <;> linarith

lemma epqWeight.log_change {i u : ℕ} (h : i ≤ u) (b : M.B) :
    let z := log (W.Z b.val)
    let y := ((u:ℝ)-i) * log 2 * (z / log b.val)
    let x := (M.len i u b:ℝ) * z
    y ≤ x+z ∧ x ≤ y+z := by
  obtain ⟨h₁,h₂⟩ := M.len_bounds h b
  have hb := M.log_pos b.property
  have hZ := log_nonneg (W.one_Z b.val)
  dsimp only
  rw [← mul_div_assoc]
  constructor
  · rw [div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_right h₁ hZ]
  · have hh := mul_le_mul_of_nonneg_right h₂ hZ
    rw [← sub_le_iff_le_add,le_div_iff₀ hb]
    linarith

lemma epqWeight.vol_control {i u : ℕ} (h : i ≤ u) :
    (2*W.rate)^(u-i) ≤ W.vol (epfPlaces M.B i u) * W.reserve ∧
    W.vol (epfPlaces M.B i u) ≤ (2*W.rate)^(u-i) * W.reserve := by
  have ha := W.rate_pos
  have hb := W.reserve_pos
  have hc := W.pos_vol (epfPlaces M.B i u)
  rw [← log_le_log_iff (by positivity) (by positivity),← log_le_log_iff hc (by positivity),
    W.log_rate,log_mul hc.ne' hb.ne',log_mul (by positivity) hb.ne',W.log_rate,
    Nat.cast_sub h]
  unfold vol reserve s
  rw [M.volume W.Z,log_prod (fun b _ => (pow_pos (W.pos_Z b.1) _).ne'),
    log_prod (fun b _ => (W.pos_Z b).ne'),
    ← sum_coe_sort M.B (fun b => log (W.Z b) / log b),
    ← sum_coe_sort M.B (fun b => log (W.Z b)),mul_sum,← sum_add_distrib,← sum_add_distrib]
  simp only [log_pow]
  exact ⟨sum_le_sum (fun b _ => (W.log_change h b).1),sum_le_sum (fun b _ => (W.log_change h b).2)⟩

end EPQVolume

section EPQTube
open Finset Real

def epqNarrow (S : Finset (Finset epLabel)) (i : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, epWeight x ≤ epWeight y + 2^i

def epqTube (w : epgWeight) (G : epgBlocks) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∃ C : ℝ, 0 < C ∧ ∀ i u, i ≤ u →
    ∀ S ⊆ (G u \ G i).powerset, epqNarrow S i → ∑ V ∈ S, w V ≤ C * b^(u-i)

variable {M : epqBase} {W : epqWeight M} {i u : ℕ}

lemma epq_read_bound (hp : epBUpper M.B W.p) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ i u : ℕ, i ≤ u → ∀ T : Finset ℕ,
      (∀ a ∈ T, ∀ b ∈ T, a ≤ b + 2^i) →
        ∑ v : epfWord (epfPlaces M.B i u), epfProb W.p v * (if epfValue v ∈ T then 1 else 0)
          ≤ C * exp ((ε-1) * ((u:ℝ)-i) * log 2) := by
  obtain ⟨C,hC,h⟩ := hp ε he
  refine ⟨C,hC,fun i u hu T ht => ?_⟩
  let S := (univ : Finset (epfWord (epfPlaces M.B i u))).filter fun v => epfValue v ∈ T
  have hs (v : epfWord (epfPlaces M.B i u)) (hv : v ∈ S) : epfValue v ∈ T := by
    unfold S at hv
    rw [mem_filter] at hv
    exact hv.2
  have hh : ∀ x ∈ S.image M.read, ∀ y ∈ S.image M.read,
      epBValue (M.lo i) x ≤ epBValue (M.lo i) y + 2^i := by
    intro x hx y hy
    obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy₁,rfl⟩ := mem_image.mp hy
    rw [M.read_value,M.read_value]
    exact ht (epfValue x) (hs x hx₁) (epfValue y) (hs y hy₁)
  have h₁ := h i u hu (M.lo i) (M.len i u) (M.lo_bound i)
    (fun b => by rw [M.lo_len hu]; exact M.lo_bound u b) (S.image M.read) hh
  rw [sum_image (M.read_inj i u).injOn] at h₁
  simpa only [M.read_prob,S,sum_filter,mul_ite,mul_one,mul_zero] using h₁

lemma epq_grow {b : ℝ} (h : W.rate < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i u : ℕ, i ≤ u →
      (2*W.rate)^(u-i) * exp ((ε-1) * ((u:ℝ)-i) * log 2) ≤ b^(u-i) := by
  have ha := W.rate_pos
  have hb := ha.trans h
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := log_lt_log ha h
  let ε := (log b - log W.rate) / log 2
  refine ⟨ε,div_pos (sub_pos.mpr he) hl,fun i u hu => ?_⟩
  have hε : ε * log 2 = log b - log W.rate := div_mul_cancel₀ _ hl.ne'
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_pow,log_exp,
    log_mul (by norm_num) ha.ne',Nat.cast_sub hu]
  linarith only [congrArg (((u:ℝ)-i)*·) hε]

lemma epq_mass_test {S : Finset (Finset epLabel)} {E : Finset epLabel}
    (hs : S ⊆ E.powerset) :
    ∑ U ∈ S, W.w U ≤ ∑ U ∈ E.powerset, W.w U * (if epWeight U ∈ S.image epWeight then 1 else 0) := by
  apply le_trans (b:=∑ U ∈ S, W.w U * (if epWeight U ∈ S.image epWeight then 1 else 0))
  · exact le_of_eq (sum_congr rfl fun U hu => by simp [mem_image_of_mem epWeight hu])
  · apply sum_le_sum_of_subset_of_nonneg hs
    intro U _ _
    split <;> simp [(W.pos_w U).le]

theorem epq_group_tube (hm : M.valid) (hp : epBUpper M.B W.p) :
    epqTube W.w M.G W.rate := by
  intro b hb
  obtain ⟨ε,he,he'⟩ := epq_grow hb
  obtain ⟨C,hC,hC'⟩ := epq_read_bound hp he
  have hv := W.reserve_pos
  refine ⟨W.reserve*C,by positivity,fun i u hu S hs hn => ?_⟩
  let T := S.image epWeight
  have ht : ∀ a ∈ T, ∀ b ∈ T, a ≤ b + 2^i := by
    intro a ha b hb
    obtain ⟨x,hx₁,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy₁,rfl⟩ := mem_image.mp hb
    exact hn x hx₁ y hy₁
  apply (epq_mass_test hs).trans
  rw [W.sum_dyadic hm i u (fun z => if z ∈ T then 1 else 0)]
  have ha := W.rate_pos
  apply (mul_le_mul_of_nonneg_left (hC' i u hu T ht) (W.pos_vol _).le).trans
  apply (mul_le_mul_of_nonneg_right (W.vol_control hu).2 (by positivity)).trans
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left (he' i u hu) (by positivity))

end EPQTube

section EPQEdge
open Finset

variable {M : epqBase} (W : epqWeight M)

def epqBase.width (M : epqBase) := M.B.sup id

lemma epqBase.above (M : epqBase) (i : ℕ) :
    M.G i ⊆ epgCut M.D (i + M.width) := by
  intro p hp
  obtain ⟨hd,hk⟩ := M.mem_group.mp hp
  obtain ⟨hb,hk'⟩ := M.place_zero.mp hk
  let k := M.idx p
  have hh : k.1 ≤ M.width := le_sup (f:=id) hb
  have hh' := M.block_value ((M.mem_block (k:=k)).mpr ⟨hd,rfl⟩)
  apply (ep_mem M.min).mpr
  rw [pow_add]
  refine ⟨hd,Nat.zero_le _,hh'.2.trans_le ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul hk'.le (hh.trans Nat.lt_two_pow_self.le)

lemma epqBase.excess_card (M : epqBase) (i : ℕ) :
    (M.G i \ epgCut M.D i).card ≤ M.D.card * M.width := by
  have hh := M.gap_card i (i+M.width) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at hh
  exact (card_le_card (sdiff_subset_sdiff (M.above _) (Subset.refl _))).trans hh

noncomputable def epqWeight.edgeLoss := (2*W.N)^(M.D.card * M.width)

lemma epqWeight.edge_pos : 0 < W.edgeLoss := by
  have := W.pos_N
  unfold edgeLoss
  positivity

lemma epqWeight.small_total {E : Finset epLabel} {n : ℕ} (h : E.card ≤ n) :
    ∑ S ∈ E.powerset, W.w S ≤ (2*W.N)^n := by
  have hn := W.pos_N
  apply le_trans (b:=∑ _ ∈ E.powerset, W.N^n) (sum_le_sum
    (fun S hS => (W.upper S).trans (pow_le_pow_right₀ W.one_N
      ((card_le_card (mem_powerset.mp hS)).trans h))))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

lemma epqWeight.edge_total (i : ℕ) :
    ∑ S ∈ (M.G i \ epgCut M.D i).powerset, W.w S ≤ W.edgeLoss :=
  W.small_total (M.excess_card i)

lemma epq_join {G X U : Finset epLabel} (h : X ∩ G = U) :
    U ∪ (X \ G) = X := by
  subst U
  ext p
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

lemma epq_joint_weight {G X U : Finset epLabel} (h : X ∩ G = U) :
    epWeight U + epWeight (X \ G) = epWeight X := by
  have hv : Disjoint U (X \ G) := by
    subst U
    exact disjoint_left.mpr fun _ hp hh => (mem_sdiff.mp hh).2 (mem_inter.mp hp).2
  rw [epWeight,epWeight,← sum_union hv,epq_join h]
  rfl

variable {W} {i u : ℕ} {a b C : ℝ} {S : Finset (Finset epLabel)}

lemma epq_fiber (h : ∀ F ⊆ (M.G u \ M.G i).powerset, epqNarrow F i → ∑ V ∈ F, W.w V ≤ a)
    (hs : S ⊆ (epgCut M.D u \ epgCut M.D i).powerset) (hn : epqNarrow S i)
    {U : Finset epLabel} (hu : U ⊆ M.G i) :
    ∑ X ∈ S with X ∩ M.G i = U, W.w X ≤ W.w U * a := by
  let T := S.filter fun X => X ∩ M.G i = U
  let v (X : Finset epLabel) := X \ M.G i
  have ht (X : Finset epLabel) (hx : X ∈ T) : X ∈ S ∧ X ∩ M.G i = U := mem_filter.mp hx
  have hv : T.image v ⊆ (M.G u \ M.G i).powerset := by
    intro V hV
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hV
    have hh := (mem_powerset.mp (hs (ht X hx).1)).trans (sdiff_subset.trans (M.sub_G u))
    exact mem_powerset.mpr (sdiff_subset_sdiff hh (Subset.refl _))
  have hi : Set.InjOn v (↑T : Set (Finset epLabel)) := by
    intro X hx Y hy he
    exact (epq_join (ht _ hx).2).symm.trans ((congrArg (U ∪ ·) he).trans (epq_join (ht _ hy).2))
  have hv' : epqNarrow (T.image v) i := by
    intro V hV V' hV'
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hV
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hV'
    have hh := hn X (ht _ hx).1 Y (ht _ hy).1
    rw [← epq_joint_weight (ht X hx).2,← epq_joint_weight (ht Y hy).2] at hh
    unfold v
    omega
  have h₁ := mul_le_mul_of_nonneg_left (h _ hv hv') (W.pos_w U).le
  rw [sum_image hi,mul_sum] at h₁
  apply le_trans _ h₁
  exact le_of_eq (sum_congr rfl fun X hx => by
    have hh : Disjoint (v X) (M.G i) := disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
    rw [← W.exhaustion.split i _ _ hu hh,epq_join (ht X hx).2])

lemma epq_raw_tube (h : epqTube W.w M.G a) (ha : 0 < a) :
    epqTube W.w (epgCut M.D) a := by
  intro b hb
  obtain ⟨C,hC,hC'⟩ := h b hb
  have hb' := ha.trans hb
  have he := W.edge_pos
  refine ⟨W.edgeLoss*C,by positivity,fun i u hu S hs hn => ?_⟩
  have hm : ∀ X ∈ S, X ∩ M.G i ∈ (M.G i \ epgCut M.D i).powerset := by
    intro X hx
    refine mem_powerset.mpr (fun p hp => ?_)
    obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
    exact mem_sdiff.mpr ⟨hp₂,(mem_sdiff.mp (mem_powerset.mp (hs hx) hp₁)).2⟩
  rw [← sum_fiberwise_of_maps_to hm W.w, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (W.edge_total i) (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun U hU => epq_fiber (hC' i u hu) hs hn ((mem_powerset.mp hU).trans sdiff_subset)

theorem epq_upper (hm : M.valid) (hp : epBUpper M.B W.p) :
    epkUpper M.D W.w W.rate := by
  intro b hb
  obtain ⟨C,hC,hC'⟩ := epq_raw_tube (epq_group_tube hm hp) W.rate_pos b hb
  have hb' := W.rate_pos.trans hb
  refine ⟨max C 1,le_max_right _ _,fun i t ht => ?_⟩
  rw [← epg_stable_empty M.min ht]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h := hC' 0 i (Nat.zero_le _) (epgWords (epgCut M.D i) t) (by
    simp only [epg_cut_zero M.min,sdiff_empty]
    exact filter_subset _ _) (by
      intro U hu V hv
      have := (epg_mem.mp hu).2
      have := (epg_mem.mp hv).2
      omega)
  rw [Nat.sub_zero] at h
  exact h

end EPQEdge

section EPQMass
open Finset

noncomputable def epqMass (w : epgWeight) (E : Finset epLabel) :=
  ∑ U ∈ E.powerset, w U

lemma epq_expand {E F : Finset epLabel} (he : E ⊆ F) (w : epgWeight) :
    epqMass w F =
      ∑ U ∈ E.powerset, ∑ V ∈ (F \ E).powerset, w (U ∪ V) := by
  rw [← sum_product' E.powerset (F \ E).powerset (fun U V => w (U ∪ V))]
  refine sum_bij' (fun Z _ => (Z ∩ E,Z \ E)) (fun uv _ => uv.1 ∪ uv.2) ?_ ?_ ?_ ?_ ?_
  · intro Z hZ
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr
      (sdiff_subset_sdiff (mem_powerset.mp hZ) (Subset.refl _))⟩
  · intro uv huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp hu).trans he)
      ((mem_powerset.mp hv).trans sdiff_subset))
  · intro Z _
    exact epq_join rfl
  · rintro ⟨U,V⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have hh : Disjoint V E :=
      disjoint_left.mpr fun _ hp => (mem_sdiff.mp ((mem_powerset.mp hv) hp)).2
    exact Prod.ext (epg_inter_eq (mem_powerset.mp hu) hh) (epg_sdiff_eq (mem_powerset.mp hu) hh)
  · intro Z _
    exact congrArg w (epq_join (G:=E) (X:=Z) rfl).symm

lemma epq_mass_mono {E F : Finset epLabel} (h : E ⊆ F) {w : epgWeight} (hw : ∀ S, 0 ≤ w S) :
    epqMass w E ≤ epqMass w F :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) (fun _ _ _ => hw _)

lemma epq_mass_join {D : Finset ℕ} {w : epgWeight} {A : ℝ} (hw : epgRegular D w A)
    {i : ℕ} {F : Finset epLabel} (he : epgCut D i ⊆ F) :
    epqMass w F ≤ A * epqMass w (epgCut D i) * epqMass w (F \ epgCut D i) ∧
    epqMass w (epgCut D i) * epqMass w (F \ epgCut D i) ≤ A * epqMass w F := by
  have hh (V : Finset epLabel) (hv : V ∈ (F \ epgCut D i).powerset) : Disjoint V (epgCut D i) :=
    disjoint_left.mpr fun _ hp => (mem_sdiff.mp (mem_powerset.mp hv hp)).2
  rw [epq_expand he]
  unfold epqMass
  constructor
  · rw [mul_assoc,mul_sum]
    simp only [sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun U hu => sum_le_sum fun V hv => hw.high _ _ _ (mem_powerset.mp hu) (hh V hv)
  · simp only [sum_mul,mul_sum]
    conv_lhs => rw [sum_comm]
    exact sum_le_sum fun U hu => sum_le_sum fun V hv => hw.low _ _ _ (mem_powerset.mp hu) (hh V hv)

variable {M : epqBase} (W : epqWeight M)

lemma epqWeight.mass_pos (E : Finset epLabel) : 0 < epqMass W.w E :=
  sum_pos (fun _ _ => W.pos_w _) ⟨∅,mem_powerset.mpr (empty_subset _)⟩

lemma epqWeight.mass_group (E : Finset epqKey) :
    epqMass W.w (M.group E) = W.vol E := by
  have hh := W.sum_pack E (fun _ => 1)
  simp only [mul_one] at hh
  apply hh.trans
  rw [vol,← prod_coe_sort E (fun k => W.Z k.1)]
  exact (prod_univ_sum (fun k : E => (M.labels k.1.1).powerset)
    (fun k S => W.r k.1.1 S)).symm

noncomputable def epqWeight.prefixLoss := W.reserve * W.A * W.edgeLoss

lemma epqWeight.prefix_pos : 0 < W.prefixLoss :=
  mul_pos (mul_pos W.reserve_pos W.regular.Apos) W.edge_pos

lemma epqWeight.prefix_mass (i : ℕ) :
    (2*W.rate)^i ≤ W.prefixLoss * epqMass W.w (epgCut M.D i) ∧
    epqMass W.w (epgCut M.D i) ≤ (2*W.rate)^i * W.reserve := by
  have hu := W.vol_control (Nat.zero_le i)
  rw [Nat.sub_zero,← W.mass_group] at hu
  have ha := W.regular.Apos
  have hv := W.mass_pos (epgCut M.D i)
  refine ⟨hu.1.trans ?_,(epq_mass_mono (M.sub_G i) W.regular.nonneg).trans hu.2⟩
  have hb : epqMass W.w (M.G i) ≤ W.A * epqMass W.w (epgCut M.D i) * W.edgeLoss :=
    (epq_mass_join W.regular (M.sub_G i)).1.trans
      (mul_le_mul_of_nonneg_left (W.edge_total i) (by positivity))
  exact (mul_le_mul_of_nonneg_right hb W.reserve_pos.le).trans_eq (by unfold prefixLoss; ring)

end EPQMass

section EPQScale
open Finset Filter

def epqShell (D : Finset ℕ) (i j : ℕ) := epgCut D j \ epgCut D i
noncomputable def epqTotalMass (D : Finset ℕ) (w : epgWeight) (i j : ℕ) :=
  epqMass w (epqShell D i j)

def epqGrowth (D : Finset ℕ) (w : epgWeight) (a C : ℝ) :=
  1 ≤ C ∧ ∀ i j, i ≤ j →
    (2*a)^(j-i) ≤ C * epqTotalMass D w i j ∧ epqTotalMass D w i j ≤ C * (2*a)^(j-i)

variable {M : epqBase} (W : epqWeight M)

lemma epqWeight.mass_control {i u : ℕ} (h : i ≤ u) :
    let C := W.prefixLoss*W.A*W.reserve
    (2*W.rate)^(u-i) ≤ C * epqTotalMass M.D W.w i u ∧
    epqTotalMass M.D W.w i u ≤ C * (2*W.rate)^(u-i) := by
  let R := 2*W.rate
  have ha := W.regular.Apos
  have hb := W.prefix_pos
  have hc := W.reserve_pos
  have hd := W.rate_pos
  have hr : 0 < R := by unfold R; positivity
  have hh : R^i * R^(u-i) = R^u := by rw [← pow_add,Nat.add_sub_of_le h]
  let X := epqTotalMass M.D W.w i u
  have hx : 0 < X := W.mass_pos _
  obtain ⟨hl,hu⟩ := epq_mass_join W.regular (epg_cut_mono M.D h)
  let C := W.prefixLoss*W.A*W.reserve
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos hr i)
    calc
      R^i*R^(u-i) = R^u := hh
      _ ≤ W.prefixLoss * epqMass W.w (epgCut M.D u) := (W.prefix_mass u).1
      _ ≤ W.prefixLoss * (W.A * epqMass W.w (epgCut M.D i) * X) :=
        mul_le_mul_of_nonneg_left hl hb.le
      _ ≤ W.prefixLoss * (W.A * (R^i * W.reserve) * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (W.prefix_mass i).2 ha.le) hx.le) hb.le
      _ = R^i * (C * X) := by unfold C; ring
  · apply le_of_mul_le_mul_left _ (pow_pos hr i)
    calc
      R^i * X ≤ W.prefixLoss * epqMass W.w (epgCut M.D i) * X :=
        mul_le_mul_of_nonneg_right (W.prefix_mass i).1 hx.le
      _ = W.prefixLoss * (epqMass W.w (epgCut M.D i) * X) := by ring
      _ ≤ W.prefixLoss * (W.A * epqMass W.w (epgCut M.D u)) := mul_le_mul_of_nonneg_left hu hb.le
      _ ≤ W.prefixLoss * (W.A * (R^u * W.reserve)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (W.prefix_mass u).2 ha.le) hb.le
      _ = R^i * (C * R^(u-i)) := by rw [← hh]; unfold C; ring

theorem epqWeight.growth :
    ∃ C : ℝ, epqGrowth M.D W.w W.rate C := by
  let C := W.prefixLoss * W.A * W.reserve
  refine ⟨max C 1,le_max_right _ _,fun i u hu => ?_⟩
  have hv := W.rate_pos
  exact ⟨(W.mass_control hu).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (W.mass_pos _).le),
    (W.mass_control hu).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

end EPQScale

section EPQSuccess
open Finset Filter
open scoped Classical Pointwise

noncomputable def epqHits (D : Finset ℕ) (H i u : ℕ) (t : ℤ) :=
  (epqShell D i u).powerset.filter fun V => epkInterior D H i (t - epWeight V)

noncomputable def epqSuccess (D : Finset ℕ) (w : epgWeight) (H i u : ℕ) (t : ℤ) :=
  (∑ V ∈ epqHits D H i u t, w V) / epqTotalMass D w i u

def epqStep (D : Finset ℕ) (w : epgWeight) (q : ℝ) (G H h u : ℕ) :=
  h ≤ u ∧ ∀ t : ℤ, epkInterior D G u t →
    1 ≤ (2*q)^h * epqSuccess D w H (u-h) u t

def epqMany (D : Finset ℕ) (w : epgWeight) :=
  ∀ q : ℝ, 1 < q → ∀ r : ℕ, 1 ≤ r → ∃ G₀ : ℕ, ∀ G ≥ G₀, ∀ N : ℕ,
    ∃ H h : ℕ, 3 ≤ H ∧ r*(H+1)+N ≤ h ∧
      ∀ᶠ i in atTop, ∃ S ⊆ range (i+1), r*i ≤ r*S.card + i ∧
        ∀ j ∈ S, epqStep D w q G H h j

variable {D : Finset ℕ} {w : epgWeight} {q a b A C : ℝ}

lemma epq_mass_positive (hw : epgRegular D w A) (i u : ℕ) :
    0 < epqTotalMass D w i u :=
  sum_pos (fun _ _ => hw.pos _) ⟨∅,mem_powerset.mpr (empty_subset _)⟩

lemma epq_success_weight (hw : epgRegular D w A)
    {i u H : ℕ} {t : ℤ} {B : ℝ} (h : 1 ≤ B * epqSuccess D w H i u t) :
    epqTotalMass D w i u ≤ B * ∑ V ∈ epqHits D H i u t, w V := by
  rw [epqSuccess,← mul_div_assoc,one_le_div (epq_mass_positive hw _ _)] at h
  exact h

lemma epq_weight_step (hw : epgRegular D w A) (hg : epqGrowth D w a C)
    (hq : 1 < q) (hb : 1 < b) {G H h u : ℕ}
    (hc : C * (q*b)^h ≤ a^h) (hs : epqStep D w q G H h u) :
    epkStep D w b G H h u := by
  refine ⟨hs.1,fun t ht => ⟨epqHits D H (u-h) u t,filter_subset _ _,?_,
    fun V hv => (mem_filter.mp hv).2⟩⟩
  have hh := hs.1
  have hx := (hg.2 (u-h) u (Nat.sub_le _ _)).1
  rw [Nat.sub_sub_self hh] at hx
  have he := epq_success_weight hw (hs.2 t ht)
  have hc' := zero_lt_one.trans_le hg.1
  have hq' := zero_lt_one.trans hq
  apply le_of_mul_le_mul_left _ (show 0 < C * (2*q)^h from by positivity)
  calc
    C * (2*q)^h * b^h = 2^h * (C * (q*b)^h) := by rw [mul_pow,mul_pow]; ring
    _ ≤ 2^h * a^h := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (2*a)^h := (mul_pow _ _ _).symm
    _ ≤ C * epqTotalMass D w (u-h) u := hx
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hc'.le).trans_eq (by ring)

lemma epq_many_to_weight (hw : epgRegular D w A) (hg : epqGrowth D w a C)
    (h : epqMany D w) : epkMany D w a := by
  intro b hb hb' r hr
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨q,hq,hq'⟩ := exists_between ((one_lt_div hb₀).mpr hb')
  have hq₀ := zero_lt_one.trans hq
  have ht := (one_lt_div (show 0 < q*b by positivity)).mpr ((lt_div_iff₀ hb₀).mp hq')
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C ht
  obtain ⟨G₀,hG₀⟩ := h q hq r hr
  refine ⟨G₀,fun G hG => ?_⟩
  obtain ⟨H,n,hH,hn,hs⟩ := hG₀ G hG N
  have hh := hN.le.trans (pow_le_pow_right₀ ht.le (by omega : N ≤ n))
  rw [div_pow,le_div_iff₀ (by positivity)] at hh
  refine ⟨H,n,hH,by omega,?_⟩
  filter_upwards [hs] with i hi
  obtain ⟨S,hS,hS',hS''⟩ := hi
  exact ⟨S,hS,hS',fun j hj => epq_weight_step hw hg hq hb hh (hS'' j hj)⟩

def epqPositive (B : Finset ℕ) (p : ℕ → ℕ → ℝ) :=
  ∀ (i : ℕ) (f : ℤ → ℝ), ¬ epfProfile B p i f

theorem ep_suffices_product {M : epqBase} {W : epqWeight M}
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1) (hm : M.valid)
    (ha : epqStrong M.B W.p) (hu : epBUpper M.B W.p) (hl : epqMany M.D W.w)
    (hp : epqPositive M.B W.p) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k := by
  obtain ⟨C,hC⟩ := W.growth
  by_contra h
  obtain ⟨i,f,hf⟩ := epq_failure hs hg hm (W.rate_gt ha) (epq_upper hm hu)
    (epq_many_to_weight W.regular hC hl) h
  exact hp i f hf

end EPQSuccess

section EPResidues
open Filter

lemma ep_fs_mono {E F : Finset epLabel} (h : E ⊆ F) : epFS E ⊆ epFS F := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,hs.trans h,rfl⟩

lemma ep_fs_bound {E : Finset epLabel} {x : ℕ} (h : x ∈ epFS E) : x ≤ epWeight E := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ep_weight_mono hs

def epPeriod {q : ℕ} (P : ZMod q → Prop) (b : ℕ) := ∀ t, P t ↔ P (t + b)

lemma ep_period_of_imp {q : ℕ} (hq : 0 < q) {P : ZMod q → Prop} {b : ℕ}
    (h : ∀ t, P t → P (t + b)) : epPeriod P b := by
  intro t
  refine ⟨h t,fun ht => ?_⟩
  have hn : ∀ i : ℕ, P (t + (↑(i+1:ℕ) : ZMod q) * b) := by
    intro i
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact h _ ih
  have hh := hn (q-1)
  rwa [Nat.sub_add_cancel hq, ZMod.natCast_self, zero_mul, add_zero] at hh

lemma ep_period_sub {q a b : ℕ} {P : ZMod q → Prop} (ha : epPeriod P a)
    (hb : epPeriod P b) (h : b ≤ a) : epPeriod P (a-b) := by
  intro t
  rw [hb (t + ↑(a-b:ℕ)), add_assoc, ← Nat.cast_add, Nat.sub_add_cancel h]
  exact ha t

lemma ep_period_gcd {q : ℕ} {P : ZMod q → Prop} (a b : ℕ) (ha : epPeriod P a)
    (hb : epPeriod P b) : epPeriod P (Nat.gcd a b) := by
  by_cases ha' : a = 0
  · simpa [ha'] using hb
  by_cases hb' : b = 0
  · simpa [hb'] using ha
  rcases le_total b a with h|h
  · rw [← Nat.gcd_sub_self_left h]
    exact ep_period_gcd (a-b) b (ep_period_sub ha hb h) hb
  · rw [← Nat.gcd_sub_self_right h]
    exact ep_period_gcd a (b-a) ha (ep_period_sub hb ha h)
termination_by a + b
decreasing_by all_goals omega

lemma ep_period_all {q : ℕ} {P : ZMod q → Prop} (D : Finset ℕ) (m : ℕ)
    (h : ∀ d ∈ D, epPeriod P (d^m)) : epPeriod P (D.gcd (fun d => d^m)) := by
  induction D using Finset.induction_on with
  | empty => intro t; simp
  | @insert a D ha ih =>
    rw [Finset.gcd_insert]
    exact ep_period_gcd _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun d hd => h d (Finset.mem_insert_of_mem hd))

lemma ep_gcd_pow (D : Finset ℕ) (m : ℕ) (h : D.gcd id = 1) :
    D.gcd (fun d => d^m) = 1 := by
  by_contra hn
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hn
  apply hp.not_dvd_one
  rw [← h]
  refine Finset.dvd_gcd fun d hd => hp.dvd_of_dvd_pow (n:=m) ?_
  exact dvd_trans hp' (Finset.gcd_dvd hd)

theorem ep_residues (D : Finset ℕ) (k : ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    (hg : D.gcd id = 1) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ x in atTop, ∀ n : ℕ, ∃ t ∈ epFS (epCoins D k x), t ≡ n [MOD q] := by
  let : NeZero q := ⟨hq.ne'⟩
  let P (r : ZMod q) := ∃ y, ∃ t ∈ epFS (epCoins D k y), (t : ZMod q) = r
  have hev : ∀ᶠ x in atTop, ∀ r : ZMod q, P r → ∃ t ∈ epFS (epCoins D k x), (t : ZMod q) = r := by
    refine eventually_all.mpr fun r => ?_
    by_cases h : P r
    · obtain ⟨y,t,ht,hr⟩ := h
      filter_upwards [eventually_ge_atTop y] with x hx _
      exact ⟨t,ep_fs_mono (ep_mono _ _ hx) ht,hr⟩
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨x,hx⟩ := hev.exists
  let m := max k x
  have hper : ∀ d ∈ D, epPeriod P (d^m) := by
    intro d hmem
    apply ep_period_of_imp hq
    intro r hr
    obtain ⟨t,ht,rfl⟩ := hx r hr
    have hlt : x < d^m := (le_max_right k x).trans_lt
      (m.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by have := hd d hmem; omega) m))
    have h₂ : d^m ∈ epFS (epCoins D k (d^m+1) \ epCoins D k x) := by
      refine ⟨{(d,m)}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨?_,?_⟩),?_⟩
      · exact (ep_mem hd).mpr ⟨hmem,le_max_left _ _,Nat.lt_succ_self _⟩
      · intro h'
        exact hlt.asymm ((ep_mem hd).mp h').2.2
      · rw [epWeight, Finset.sum_singleton]; rfl
    exact ⟨_,_,ep_join (ep_mono _ _ (Nat.le_succ_of_le hlt.le)) ht h₂,Nat.cast_add _ _⟩
  have hp := ep_period_all D m hper
  rw [ep_gcd_pow D m hg] at hp
  have hn : ∀ n : ℕ, P n := by
    intro n
    induction n with
    | zero => exact ⟨0,0,⟨∅,Finset.empty_subset _,Finset.sum_empty⟩,rfl⟩
    | succ n ih =>
      rw [Nat.cast_add]
      exact (hp _).mp ih
  filter_upwards [hev] with y hy n
  obtain ⟨t,ht,ht'⟩ := hy _ (hn n)
  exact ⟨t,ht,(ZMod.natCast_eq_natCast_iff _ _ _).mp ht'⟩

end EPResidues

section EPWGrowth
open Finset

def epwIndependent (D : Finset ℕ) :=
  (∀ b ∈ D, 0 < b) ∧ ∀ b ∈ D, ∀ c ∈ D, b ≠ c → ∀ i j : ℕ, 0 < i → 0 < j → b^i ≠ c^j

def epwPower (b t : ℕ) := b ^ Nat.clog b (2^t)

def epwStep (b x y : ℕ) := b ^ (Nat.clog b (2^y) - Nat.clog b (2^x))

lemma epw_valuation {n h : ℕ} (hn : 0 < n) (hh : n ≤ 2^h) (p : ℕ) :
    n.factorization p ≤ h := by
  by_cases hp : p.Prime
  · have hle : p^(n.factorization p) ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp
      (((Nat.pow_le_pow_left hp.two_le _).trans hle).trans hh)
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

lemma epw_cross {m n h c x y r s : ℕ}
    (h₁ : m*x ≤ n*r+2*h) (h₂ : n*s ≤ m*y+2*h) (hr : r ≤ c) (hs : s ≤ c)
    (hm : 4*c*h < m) : x*s ≤ y*r := by
  by_contra! hxy
  have ha := Nat.mul_le_mul_right s h₁
  have hb := Nat.mul_le_mul_right r h₂
  have hc := Nat.mul_le_mul_left m hxy
  have hd := Nat.mul_le_mul_left (2*h) hr
  have he := Nat.mul_le_mul_left (2*h) hs
  rw [Nat.mul_succ] at hc
  linarith only [ha,hb,hc,hd,he,hm]

lemma epw_height {b c u v m n h : ℕ} (hb : 1 < b) (hc : 1 < c)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → b^i ≠ c^j)
    (hu : 0 < u) (hu' : u ≤ 2^(2*h)) (hv : 0 < v) (hv' : v ≤ 2^(2*h))
    (hm : 4*c*h < m) : b^m*u ≠ c^n*v := by
  intro heq
  have hval (p : ℕ) : m*b.factorization p ≤ n*c.factorization p+2*h ∧
      n*c.factorization p ≤ m*b.factorization p+2*h := by
    have hh := congrArg (fun x : ℕ => x.factorization p) heq
    rw [Nat.factorization_mul (by positivity) hu.ne',Nat.factorization_mul (by positivity) hv.ne',
      Nat.factorization_pow,Nat.factorization_pow] at hh
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh
    have := epw_valuation hu hu' p
    have := epw_valuation hv hv' p
    omega
  have hcross (p q : ℕ) : b.factorization p * c.factorization q ≤
      b.factorization q * c.factorization p :=
    epw_cross (hval p).1 (hval q).2 (Nat.factorization_lt _ (by omega)).le
      (Nat.factorization_lt _ (by omega)).le hm
  obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  have hc' := hp.factorization_pos_of_dvd (by omega : c ≠ 0) hpc
  have he : b^(c.factorization p) = c^(b.factorization p) := by
    apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
    intro q
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    rw [mul_comm (c.factorization p)]
    exact le_antisymm (hcross q p) (hcross p q)
  have hb' : 0 < b.factorization p := by
    by_contra! h
    rw [show b.factorization p = 0 by omega,pow_zero] at he
    exact (Nat.one_lt_pow hc'.ne' hb).ne he.symm
  exact hi _ _ hc' hb' he

lemma epw_power_lo {b : ℕ} (hb : 1 < b) (x : ℕ) : 2^x ≤ epwPower b x :=
  (Nat.clog_le_iff_le_pow hb).mp le_rfl

lemma epw_power_hi {b : ℕ} (hb : 0 < b) (x : ℕ) : epwPower b x ≤ b*2^x := by
  rcases (show 1 ≤ b from hb).eq_or_lt with h | h
  · rw [← h,epwPower,one_pow,one_mul]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold epwPower
  cases hh : Nat.clog b (2^x) with
  | zero => rw [pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ k =>
    rw [pow_succ']
    apply Nat.mul_le_mul_left
    exact ((Nat.lt_clog_iff_pow_lt h).mp (show k < Nat.clog b (2^x) by omega)).le

lemma epw_step {x y : ℕ} (b : ℕ) (h : x ≤ y) :
    epwStep b x y * epwPower b x = epwPower b y :=
  Nat.pow_sub_mul_pow b (Nat.clog_mono_right _ (Nat.pow_le_pow_right (by omega) h))

lemma epw_chain {b x y z : ℕ} (hb : 0 < b) (h : x ≤ y) (h' : y ≤ z) :
    epwStep b x y * epwStep b y z = epwStep b x z := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < epwPower b x from Nat.pow_pos hb)
  rw [mul_comm (epwStep b x y),mul_assoc,epw_step b h,epw_step b h',epw_step b (h.trans h')]

lemma epw_step_hi {b x y : ℕ} (hb : 0 < b) (h : x ≤ y) :
    epwStep b x y ≤ 2^(b+(y-x)) := by
  rcases (show 1 ≤ b from hb).eq_or_lt with h₁ | h₁
  · rw [← h₁,epwStep,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < epwPower b x from Nat.pow_pos hb)
  rw [epw_step b h,pow_add,mul_assoc]
  have hx : 2^y ≤ 2^(y-x)*epwPower b x := by
    simpa only [← pow_add,Nat.sub_add_cancel h] using
      Nat.mul_le_mul_left (2^(y-x)) (epw_power_lo h₁ x)
  exact (epw_power_hi hb _).trans (Nat.mul_le_mul b.lt_two_pow_self.le hx)

def epwGap (B : ℕ) := (B+1)*(4*B+4)

lemma epw_step_lo {B b x y h : ℕ} (hb : 1 < b) (hB : b ≤ B)
    (hh : 0 < h) (hxy : x + epwGap B*h ≤ y) :
    4*B*h < Nat.clog b (2^y) - Nat.clog b (2^x) := by
  by_contra! hm
  have hx : x ≤ y := by omega
  have hstep : epwStep b x y ≤ 2^(b*(4*B*h)) := by
    rw [epwStep,pow_mul]
    exact (Nat.pow_le_pow_right (by omega) hm).trans (Nat.pow_le_pow_left b.lt_two_pow_self.le _)
  have hr := epw_power_lo hb y
  rw [← epw_step b hx] at hr
  have hl := hr.trans (Nat.mul_le_mul hstep ((epw_power_hi (by omega) x).trans
    (Nat.mul_le_mul_right _ b.lt_two_pow_self.le)))
  rw [← pow_add,← pow_add] at hl
  have hu := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hl
  have hv := Nat.mul_le_mul_right (4*B*h) hB
  have hw := Nat.le_mul_of_pos_right B hh
  unfold epwGap at hxy
  linarith only [hxy,hu,hv,hw,hB,hh,Nat.zero_le (B*h)]

end EPWGrowth

section EPWCompare
open Finset

lemma epw_step_big {B b x y h : ℕ} (hb : 1 < b) (hB : b ≤ B)
    (hh : 0 < h) (hxy : x + epwGap B*h ≤ y) : 2^(2*h) < epwStep b x y := by
  have hm := epw_step_lo hb hB hh hxy
  have : 2*h ≤ 4*B*h := Nat.mul_le_mul_right _ (by omega)
  exact (Nat.pow_lt_pow_right (by omega : 1 < 2) (this.trans_lt hm)).trans_le
    (Nat.pow_le_pow_left hb _)

lemma epw_compare {D : Finset ℕ} {B b c x y h u v : ℕ}
    (hi : epwIndependent D) (hB : ∀ b ∈ D, b ≤ B)
    (hb : b ∈ D) (hc : c ∈ D) (hbc : b ≠ c) (hh : 0 < h)
    (hxy : x + epwGap B*h ≤ y) (hu : 0 < u) (hu' : u ≤ 2^(2*h))
    (hv : 0 < v) (hv' : v ≤ 2^(2*h)) :
    epwStep b x y * u ≠ epwStep c x y * v := by
  have hb' : 1 ≤ b := hi.1 b hb
  have hc' : 1 ≤ c := hi.1 c hc
  by_cases he : b = 1
  · have hl := epw_step_big (by omega : 1 < c) (hB c hc) hh hxy
    rw [he,epwStep,one_pow,one_mul]
    exact (hu'.trans_lt (hl.trans_le (Nat.le_mul_of_pos_right _ hv))).ne
  by_cases he' : c = 1
  · have hl := epw_step_big (by omega : 1 < b) (hB b hb) hh hxy
    rw [he',epwStep,epwStep,one_pow,one_mul]
    exact (hv'.trans_lt (hl.trans_le (Nat.le_mul_of_pos_right _ hu))).ne'
  have hm := epw_step_lo (by omega : 1 < b) (hB b hb) hh hxy
  exact epw_height (by omega) (by omega) (hi.2 b hb c hc hbc) hu hu' hv hv'
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (hB c hc))) hm)

def epwRel (s : Finset ℕ) (x h : ℕ) (f : ℕ → ℤ) :=
  s.Nonempty ∧ (∀ b ∈ s, f b ≠ 0 ∧ (f b).natAbs ≤ 2^h) ∧
    ∑ b ∈ s, f b * (epwPower b x : ℤ) = 0

def epwLift (f : ℕ → ℤ) (x y b : ℕ) := f b * (epwStep b x y : ℤ)

variable {D s : Finset ℕ} {B x y t h m : ℕ} {f g : ℕ → ℤ}

lemma epw_lift_sum (hf : epwRel s y h f) (hxy : x ≤ y) :
    ∑ b ∈ s, epwLift f x y b * (epwPower b x : ℤ) = 0 := by
  refine Eq.trans (sum_congr rfl ?_) hf.2.2
  intro b _
  rw [epwLift,mul_assoc,← Nat.cast_mul,epw_step b hxy]

lemma epw_lift_bound (hi : epwIndependent D) (hB : ∀ b ∈ D, b ≤ B)
    (hs : s ⊆ D) (hf : epwRel s y h f) (hxy : x ≤ y) (hy : y ≤ x+m)
    {b : ℕ} (hb : b ∈ s) : (epwLift f x y b).natAbs ≤ 2^(h+B+m) := by
  rw [epwLift,Int.natAbs_mul,Int.natAbs_natCast]
  have hl := Nat.mul_le_mul (hf.2.1 b hb).2 (epw_step_hi (hi.1 _ (hs hb)) hxy)
  rw [← pow_add] at hl
  have := hB b (hs hb)
  exact hl.trans (Nat.pow_le_pow_right (by omega) (by omega))

lemma epw_two (hi : epwIndependent D) (hs : s ⊆ D) (hf : epwRel s x h f) :
    ∃ b ∈ s, ∃ c ∈ s, b ≠ c := by
  obtain ⟨b,hb⟩ := hf.1
  refine ⟨b,hb,?_⟩
  by_contra! h
  have hs' : s = {b} :=
    Finset.Subset.antisymm (fun c hc => mem_singleton.mpr (h c hc).symm)
      (singleton_subset_iff.mpr hb)
  have he := hf.2.2
  rw [hs',sum_singleton] at he
  have hpos : 0 < epwPower b x := Nat.pow_pos (hi.1 _ (hs hb))
  exact mul_ne_zero (hf.2.1 b hb).1 (by positivity) he

lemma epw_minor (hi : epwIndependent D) (hB : ∀ b ∈ D, b ≤ B)
    (hs : s ⊆ D) (hf : epwRel s x h f) (hg : epwRel s y h g) (ht : t ≤ x)
    (hh : 0 < h) (hxy : x + epwGap B*h ≤ y)
    {b c : ℕ} (hb : b ∈ s) (hc : c ∈ s) (hbc : b ≠ c) :
    epwLift f t x c * epwLift g t y b ≠ epwLift g t y c * epwLift f t x b := by
  have hle : x ≤ y := by omega
  have huv (a d : ℕ) (ha : a ∈ s) (hd : d ∈ s) :
      0 < (f a).natAbs * (g d).natAbs ∧ (f a).natAbs * (g d).natAbs ≤ 2^(2*h) := by
    refine ⟨Nat.mul_pos (Int.natAbs_pos.mpr (hf.2.1 _ ha).1)
      (Int.natAbs_pos.mpr (hg.2.1 _ hd).1),?_⟩
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (hf.2.1 _ ha).2 (hg.2.1 _ hd).2
  have hh' := epw_compare hi hB (hs hb) (hs hc) hbc hh hxy
    (huv c b hc hb).1 (huv c b hc hb).2 (huv b c hb hc).1 (huv b c hb hc).2
  have hp (u : ℕ) (hu : u ∈ s) : 0 < epwStep u t x := Nat.pow_pos (hi.1 _ (hs hu))
  intro he
  apply hh'
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hp b hb) (hp c hc))
  have hx := congrArg Int.natAbs he
  simp only [epwLift,Int.natAbs_mul,Int.natAbs_natCast] at hx
  rw [← epw_chain (hi.1 _ (hs hb)) ht hle, ← epw_chain (hi.1 _ (hs hc)) ht hle] at hx
  linarith only [hx]

end EPWCompare

section EPWWindows
open Finset

def epwFree (D : Finset ℕ) (x h n : ℕ) :=
  ∀ s ⊆ D, s.card ≤ n → ∀ f, ¬ epwRel s x h f

variable {D s : Finset ℕ} {B x y t h m n : ℕ} {f g : ℕ → ℤ}

lemma epw_drop (hi : epwIndependent D) (hB : ∀ b ∈ D, b ≤ B)
    (hs : s ⊆ D) (hf : epwRel s x h f) (hg : epwRel s y h g) (ht : t ≤ x)
    (hh : 0 < h) (hxy : x + epwGap B*h ≤ y) (hy : y ≤ t+m) :
    ∃ r : Finset ℕ, r ⊂ s ∧ ∃ a : ℕ → ℤ, epwRel r t (2*(h+B+m)+1) a := by
  obtain ⟨b,hb,c,hc,hbc⟩ := epw_two hi hs hf
  let F := epwLift f t x
  let G := epwLift g t y
  let a := fun d => F d * G b - G d * F b
  let r := s.filter (fun d => a d ≠ 0)
  have hty : t ≤ y := by omega
  have hc' : c ∈ r := mem_filter.mpr ⟨hc,sub_ne_zero.mpr
    (epw_minor hi hB hs hf hg ht hh hxy hb hc hbc)⟩
  have hb' : a b = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have hr : r ⊂ s := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hb)).2 hb'⟩
  have hu (d : ℕ) (hd : d ∈ s) : (F d).natAbs ≤ 2^(h+B+m) :=
    epw_lift_bound hi hB hs hf ht (by omega) hd
  have hv (d : ℕ) (hd : d ∈ s) : (G d).natAbs ≤ 2^(h+B+m) :=
    epw_lift_bound hi hB hs hg hty hy hd
  refine ⟨r,hr,a,⟨c,hc'⟩,?_,?_⟩
  · intro d hd
    obtain ⟨hd,hne⟩ := mem_filter.mp hd
    refine ⟨hne,(Int.natAbs_sub_le _ _).trans ?_⟩
    rw [Int.natAbs_mul,Int.natAbs_mul,pow_succ,mul_two,two_mul,pow_add]
    exact Nat.add_le_add (Nat.mul_le_mul (hu d hd) (hv b hb))
      (Nat.mul_le_mul (hv d hd) (hu b hb))
  · have hj : ∑ d ∈ s, a d * (epwPower d t : ℤ) = 0 := by
      have hf' : ∑ d ∈ s, F d * (epwPower d t : ℤ) = 0 := epw_lift_sum hf ht
      have hg' : ∑ d ∈ s, G d * (epwPower d t : ℤ) = 0 := epw_lift_sum hg hty
      calc
        _ = ∑ d ∈ s, ((F d * (epwPower d t : ℤ))*G b - (G d * epwPower d t)*F b) :=
          sum_congr rfl fun d _ => by unfold a; ring
        _ = 0 := by rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hf', hg']; simp
    refine Eq.trans (sum_subset hr.1 ?_) hj
    intro d hd hd'
    have hz : a d = 0 := by_contra fun h => hd' (mem_filter.mpr ⟨hd,h⟩)
    rw [hz,zero_mul]

lemma epw_free_mono (hfree : epwFree D x h n) {k : ℕ} (hk : k ≤ h) :
    epwFree D x k n := by
  rintro s hs hc f ⟨hne,hf,he⟩
  apply hfree s hs hc f
  exact ⟨hne,fun b hb => ⟨(hf b hb).1,(hf b hb).2.trans (Nat.pow_le_pow_right (by omega) hk)⟩,he⟩

lemma epw_next (hi : epwIndependent D) (hB : ∀ b ∈ D, b ≤ B)
    (hh : 0 < h) (hfree : epwFree D t
      (2*(h+B+(D.powerset.card*epwGap B)*h)+1) n) :
    ∃ x, t ≤ x ∧ x ≤ t + (D.powerset.card*epwGap B)*h ∧ epwFree D x h (n+1) := by
  classical
  let R := D.powerset.card
  let u := fun j => t + j * (epwGap B*h)
  have hu (j : ℕ) (hj : j ≤ R) : t ≤ u j ∧ u j ≤ t + (D.powerset.card*epwGap B)*h := by
    refine ⟨Nat.le_add_right _ _,?_⟩
    unfold u
    rw [mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  by_contra! hbad
  have he (j : ℕ) (hj : j ∈ range (R+1)) :
      ∃ s : Finset ℕ, s ⊆ D ∧ s.card ≤ n+1 ∧ ∃ f, epwRel s (u j) h f := by
    obtain ⟨h₁,h₂⟩ := hu j (Nat.le_of_lt_succ (mem_range.mp hj))
    have hj' := hbad _ h₁ h₂
    unfold epwFree at hj'
    push Not at hj'
    exact hj'
  choose! s hs hs' hf using he
  obtain ⟨i,hi',j,hj',hne,hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range (R+1)) (t:=D.powerset) (f:=s) (by rw [card_range]; exact Nat.lt_succ_self _)
    (fun j hj => mem_powerset.mpr (hs j hj))
  have contra (a b : ℕ) (ha : a ∈ range (R+1)) (hb : b ∈ range (R+1))
      (hab : a < b) (heq : s a = s b) : False := by
    obtain ⟨f,hf'⟩ := hf a ha
    obtain ⟨g,hg'⟩ := hf b hb
    rw [← heq] at hg'
    have hv : u a + epwGap B*h ≤ u b := by
      unfold u
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _
    obtain ⟨r,hr,k,hk⟩ := epw_drop hi hB (hs a ha) hf' hg' (hu a (Nat.le_of_lt_succ (mem_range.mp ha))).1 hh hv
      (hu b (Nat.le_of_lt_succ (mem_range.mp hb))).2
    have hc := (card_lt_card hr).trans_le (hs' a ha)
    exact hfree r (hr.1.trans (hs a ha)) (Nat.le_of_lt_succ hc) k hk
  rcases hne.lt_or_gt with h | h
  · exact contra i j hi' hj' h hij
  · exact contra j i hj' hi' h hij.symm

lemma epw_windows_aux (hi : epwIndependent D) (n : ℕ) :
    ∃ K : ℕ, ∀ x h : ℕ, 0 < h → ∃ t, x ≤ t ∧ t ≤ x+K*h ∧ epwFree D t h n := by
  induction n with
  | zero =>
    refine ⟨0,fun x h _ => ⟨x,le_rfl,by omega,?_⟩⟩
    intro s _ hs f hf
    exact (not_lt_of_ge hs) (card_pos.mpr hf.1)
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    let B := D.sup id
    have hB (b : ℕ) (hb : b ∈ D) : b ≤ B := le_sup (f:=id) hb
    let A := D.powerset.card * epwGap B
    let M := 2*(1+B+A)+1
    refine ⟨K*M + A,?_⟩
    intro x h hh
    have hm : 2*(h+B+A*h)+1 ≤ M*h := by
      have := Nat.le_mul_of_pos_right B hh
      unfold M
      linarith
    obtain ⟨t,ht,ht',htf⟩ := hK x (M*h) (by omega)
    obtain ⟨y,hy,hy',hyf⟩ := epw_next hi hB hh (epw_free_mono htf hm)
    refine ⟨y,ht.trans hy,?_,hyf⟩
    rw [add_mul,mul_assoc,← add_assoc]
    exact hy'.trans (Nat.add_le_add_right ht' _)

theorem epw_windows (D : Finset ℕ) (hi : epwIndependent D) :
    ∃ K : ℕ, ∀ x h : ℕ, 0 < h → ∃ t, x ≤ t ∧ t ≤ x+K*h ∧
      ∀ f : ℕ → ℤ, (∀ b ∈ D, (f b).natAbs ≤ 2^h) →
      (∑ b ∈ D, f b * (epwPower b t : ℤ) = 0) → ∀ b ∈ D, f b = 0 := by
  obtain ⟨K,hK⟩ := epw_windows_aux hi D.card
  refine ⟨K,?_⟩
  intro x h hh
  obtain ⟨t,ht,ht',hf⟩ := hK x h hh
  refine ⟨t,ht,ht',?_⟩
  intro f ha he b hb
  by_contra hne
  let s := D.filter (fun b => f b ≠ 0)
  have hs : s ⊆ D := filter_subset _ _
  apply hf s hs (card_le_card hs) f
  refine ⟨⟨b,mem_filter.mpr ⟨hb,hne⟩⟩,fun i h' => ⟨(mem_filter.mp h').2,ha _ (hs h')⟩,?_⟩
  refine Eq.trans (sum_subset hs ?_) he
  intro i hi hnot
  have hz : f i = 0 := by_contra fun h' => hnot (mem_filter.mpr ⟨hi,h'⟩)
  rw [hz,zero_mul]

end EPWWindows

section EPWSeparation
open Finset

def epwSeparated (D : Finset ℕ) (t h : ℕ) :=
  ∀ z : ℕ → ℤ, (∀ b ∈ D, (epwPower b t : ℤ) ∣ z b ∧ (z b).natAbs ≤ 2^(t+h)) →
    (∃ b ∈ D, z b ≠ 0) → 2^h < (∑ b ∈ D, z b).natAbs

lemma epw_add_one {D : Finset ℕ} (hi : epwIndependent D) (hd : ∀ b ∈ D, 1 < b) :
    epwIndependent (insert 1 D) := by
  constructor
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact Nat.one_pos
    · exact hi.1 b hb
  · intro b hb c hc hne i j hi' hj'
    rcases mem_insert.mp hb with rfl | hb <;> rcases mem_insert.mp hc with rfl | hc
    · contradiction
    · rw [one_pow]; exact (Nat.one_lt_pow hj'.ne' (hd c hc)).ne
    · rw [one_pow]; exact (Nat.one_lt_pow hi'.ne' (hd b hb)).ne'
    · exact hi.2 b hb c hc hne i j hi' hj'

theorem epw_separated_windows (D : Finset ℕ) (hi : epwIndependent D) (hd : ∀ b ∈ D, 1 < b) :
    ∃ K : ℕ, ∀ x h : ℕ, 0 < h → ∃ t, x ≤ t ∧ t ≤ x+K*h ∧ epwSeparated D t h := by
  classical
  have hn : 1 ∉ D := fun h => (lt_irrefl _) (hd _ h)
  obtain ⟨K,hK⟩ := epw_windows _ (epw_add_one hi hd)
  refine ⟨K,?_⟩
  intro x h hh
  obtain ⟨t,ht,ht',hf⟩ := hK x h hh
  refine ⟨t,ht,ht',?_⟩
  intro z hz hne
  by_contra! hsmall
  have hu (b : ℕ) (hb : b ∈ D) :
      ∃ u : ℤ, z b = (epwPower b t : ℤ) * u ∧ u.natAbs ≤ 2^h := by
    obtain ⟨u,hu⟩ := (hz b hb).1
    have hh := (hz b hb).2
    rw [hu,Int.natAbs_mul,Int.natAbs_natCast,pow_add] at hh
    exact ⟨u,hu,Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ (epw_power_lo (hd b hb) t)).trans hh) (by positivity)⟩
  choose! u hu hu' using hu
  let f := fun b => if b = 1 then -(∑ i ∈ D, z i) else u b
  have hf' (b : ℕ) (hb : b ∈ D) : f b * (epwPower b t : ℤ) = z b := by
    unfold f
    rw [ite_eq_right (hd b hb).ne',mul_comm,← hu b hb]
  have h₁ : ∀ b ∈ insert 1 D, (f b).natAbs ≤ 2^h := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · simpa only [f,ite_true,Int.natAbs_neg] using hsmall
    · simpa only [f,ite_eq_right (hd b hb).ne'] using hu' b hb
  have h₂ : ∑ b ∈ insert 1 D, f b * (epwPower b t : ℤ) = 0 := by
    rw [sum_insert hn,sum_congr rfl hf']
    simp [f,epwPower]
  obtain ⟨b,hb,hb'⟩ := hne
  exact hb' (by rw [← hf' b hb,hf f h₁ h₂ b (mem_insert_of_mem hb),zero_mul])

end EPWSeparation

section EPWClasses
open Finset

noncomputable def epwRoot (d : ℕ) : ℕ := if h : 1 < d then Classical.choose (et_root h) else 1

lemma epw_root {d : ℕ} (h : 1 < d) : etRoot d (epwRoot d) := by
  rw [epwRoot,dite_eq_left h]
  exact Classical.choose_spec (et_root h)

lemma epw_primitive {b c u i : ℕ} (hb : etRoot u b) (h : b = c^i) : b = c := by
  have hb' : 1 < b := hb.1
  have hi : i ≠ 0 := by intro hi; rw [hi,pow_zero] at h; omega
  have hc : 1 < c := (Nat.one_lt_pow_iff hi).mp (h ▸ hb')
  have : ¬2 ≤ i := fun hi' => et_root_not_power hb hc hi' h
  rwa [show i = 1 by omega,pow_one] at h

lemma epw_independent {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) :
    epwIndependent (D.image epwRoot) ∧ (∀ b ∈ D.image epwRoot, 1 < b) := by
  have hh (b : ℕ) (hb : b ∈ D.image epwRoot) : ∃ d, etRoot d b := by
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hb
    exact ⟨d,epw_root (by have := hd d hd'; omega)⟩
  have hpos (b : ℕ) (hb : b ∈ D.image epwRoot) : 1 < b := by
    obtain ⟨d,h⟩ := hh _ hb
    exact h.1
  refine ⟨⟨fun b hb => (hpos b hb).trans' (by omega),?_⟩,hpos⟩
  intro b hb c hc hbc i j hi hj he
  obtain ⟨d,hd'⟩ := hh _ hb
  obtain ⟨e,he'⟩ := hh _ hc
  obtain ⟨a,ha,ha'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi.ne') he
  exact hbc ((epw_primitive hd' ha).trans (epw_primitive he' ha').symm)

noncomputable def epwClass (E : Finset epLabel) (b : ℕ) :=
  epWeight (E.filter fun p => epwRoot p.1 = b)

lemma epw_class_le (E : Finset epLabel) (b : ℕ) : epwClass E b ≤ epWeight E :=
  ep_weight_mono (filter_subset _ _)

lemma epw_classes {D : Finset ℕ} {E : Finset epLabel} (he : ∀ p ∈ E, p.1 ∈ D) :
    ∑ b ∈ D.image epwRoot, epwClass E b = epWeight E :=
  sum_fiberwise_of_maps_to (g:=fun p : epLabel => epwRoot p.1)
    (fun p hp => mem_image_of_mem epwRoot (he p hp)) epValue

lemma epw_class_dvd {D : Finset ℕ} {E : Finset epLabel} {x : ℕ}
    (hd : ∀ d ∈ D, 3 ≤ d) (he : ∀ p ∈ E, p.1 ∈ D ∧ 2^x ≤ epValue p) (b : ℕ) :
    epwPower b x ∣ epwClass E b := by
  apply Finset.dvd_sum
  intro p hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  obtain ⟨hd',hval⟩ := he p hp
  obtain ⟨hb',⟨i,hi⟩,_⟩ := epw_root (by have := hd _ hd'; omega : 1 < p.1)
  rw [hb] at hb' hi
  unfold epValue at hval ⊢
  rw [← hi,← pow_mul] at hval ⊢
  exact Nat.pow_dvd_pow _ ((Nat.clog_le_iff_le_pow hb').mpr hval)

def epwIn (D : Finset ℕ) (t h : ℕ) (E : Finset epLabel) :=
  (∀ p ∈ E, p.1 ∈ D ∧ 2^t ≤ epValue p) ∧ epWeight E ≤ 2^(t+h)

lemma epw_separate_labels {D : Finset ℕ} {t h : ℕ}
    (hd : ∀ d ∈ D, 3 ≤ d) (hs : epwSeparated (D.image epwRoot) t h)
    {E F : Finset epLabel} (he : epwIn D t h E) (hf : epwIn D t h F)
    (hne : ∃ b ∈ D.image epwRoot, epwClass E b ≠ epwClass F b) :
    2^h < Nat.dist (epWeight E) (epWeight F) := by
  let z := fun b => (epwClass E b:ℤ) - epwClass F b
  have hu (b : ℕ) (_ : b ∈ D.image epwRoot) :
      (epwPower b t:ℤ) ∣ z b ∧ (z b).natAbs ≤ 2^(t+h) := by
    constructor
    · exact dvd_sub (by exact_mod_cast epw_class_dvd hd he.1 b : (epwPower b t:ℤ) ∣ (epwClass E b:ℤ))
        (by exact_mod_cast epw_class_dvd hd hf.1 b)
    · have h₁ := (epw_class_le E b).trans he.2
      have h₂ := (epw_class_le F b).trans hf.2
      unfold z
      omega
  obtain ⟨b,hb,hb'⟩ := hne
  have hh := hs z hu ⟨b,hb,sub_ne_zero.mpr (by exact_mod_cast hb')⟩
  unfold z at hh
  rw [sum_sub_distrib,← Nat.cast_sum, ← Nat.cast_sum,epw_classes (fun p hp => (he.1 p hp).1),
    epw_classes (fun p hp => (hf.1 p hp).1)] at hh
  unfold Nat.dist
  omega

theorem epw_label_windows (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d) :
    ∃ K : ℕ, ∀ x h : ℕ, 0 < h → ∃ t, x ≤ t ∧ t ≤ x+K*h ∧
      ∀ E F, epwIn D t h E → epwIn D t h F →
      (∃ b ∈ D.image epwRoot, epwClass E b ≠ epwClass F b) →
      2^h < Nat.dist (epWeight E) (epWeight F) := by
  obtain ⟨hi,hl⟩ := epw_independent hd
  obtain ⟨K,hK⟩ := epw_separated_windows _ hi hl
  refine ⟨K,?_⟩
  intro x h hh
  obtain ⟨t,ht,ht',hs⟩ := hK x h hh
  exact ⟨t,ht,ht',fun _ _ => epw_separate_labels hd hs⟩

end EPWClasses

section EPBLanding
open Finset
open scoped Pointwise

abbrev epbW (D : Finset ℕ) (k x : ℕ) := epWeight (epCoins D k x)

lemma epb_erase_sum {A : Finset epLabel} {a : epLabel} (ha : a ∈ A) :
    epWeight (A.erase a) + epValue a = epWeight A :=
  sum_erase_add _ _ ha

lemma epb_weight_union {E F : Finset epLabel} (h : Disjoint E F) :
    epWeight (E ∪ F) = epWeight E + epWeight F := sum_union h

lemma epb_landing {E F : Finset epLabel} {r : ℕ} (h : E ⊆ F)
    (hu : ∀ a ∈ F \ E, ∃ U ⊆ F, (∀ b ∈ U, epValue b < epValue a) ∧
       epValue a + 2*r ≤ epWeight U)
    (n : ℕ) (hn : r ≤ n) (hn' : n + r ≤ epWeight F) :
    ∃ T ⊆ F \ E, epWeight T + r ≤ n ∧ n + r ≤ epWeight T + epWeight E := by
  induction F using Finset.strongInductionOn generalizing n with
  | _ F ih =>
    by_cases hEq : E = F
    · subst F
      exact ⟨∅,empty_subset _,by simpa [epWeight] using hn,
        by simpa [epWeight] using hn'⟩
    have hex : (F \ E).Nonempty := by
      obtain ⟨a,ha,ha'⟩ := (ssubset_iff_of_subset h).mp
        ⟨h,fun h' => hEq (Finset.Subset.antisymm h h')⟩
      exact ⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩
    obtain ⟨a,ha,hmax⟩ := exists_max_image _ epValue hex
    obtain ⟨haF,haE⟩ := mem_sdiff.mp ha
    have hs : E ⊆ F.erase a :=
      fun b hb => mem_erase.mpr ⟨fun he => haE (he ▸ hb),h hb⟩
    have hv (b : epLabel) (hb : b ∈ F \ E) :
        ∃ U ⊆ F.erase a, (∀ c ∈ U, epValue c < epValue b) ∧
        epValue b + 2*r ≤ epWeight U := by
      obtain ⟨U,hU,hU',hh⟩ := hu b hb
      refine ⟨U,?_,hU',hh⟩
      intro c hc
      exact mem_erase.mpr ⟨fun he => (hU' c hc).not_ge
        ((hmax _ hb).trans (congrArg epValue he.symm).le),hU hc⟩
    have hi : F.erase a \ E ⊆ F \ E :=
      fun b hb => mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2⟩
    have iht := ih _ (erase_ssubset haF) hs (fun b hb => hv b (hi hb))
    by_cases hsmall : n + r ≤ epWeight (F.erase a)
    · obtain ⟨T,hT,hh⟩ := iht n hn hsmall
      exact ⟨T,hT.trans hi,hh⟩
    obtain ⟨U,hU,_,hm⟩ := hv a ha
    have hl := hm.trans (ep_weight_mono hU)
    have hw := epb_erase_sum haF
    obtain ⟨T,hT,h₁,h₂⟩ := iht (n - epValue a) (by omega) (by omega)
    have hna : a ∉ T := fun ht => (mem_erase.mp (mem_sdiff.mp (hT ht)).1).1 rfl
    have he : epWeight (insert a T) = epValue a + epWeight T := sum_insert hna
    exact ⟨_,insert_subset ha (hT.trans hi),by omega,by omega⟩

lemma epb_terminal {D : Finset ℕ} {k x n : ℕ} {F : Finset epLabel}
    (hd : ∀ d ∈ D, 3 ≤ d) (h : epCoins D k x ⊆ F)
    (hdown : ∀ a ∈ F, a.1 ∈ D ∧ k ≤ a.2 ∧ epCoins D k (epValue a) ⊆ F)
    (hn : n + epbW D k x < epWeight F) (hn' : n ∉ epFS F) :
    ∃ T ⊆ F \ epCoins D k x, epWeight T ≤ n ∧
       n - epWeight T ∉ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  classical
  induction F using Finset.strongInductionOn generalizing n with
  | _ F ih =>
    have hne : epCoins D k x ≠ F := by
      intro he
      unfold epbW at hn
      rw [he] at hn
      omega
    obtain ⟨b,hb,hb'⟩ := (ssubset_iff_of_subset h).mp
      ⟨h,fun h' => hne (Finset.Subset.antisymm h h')⟩
    obtain ⟨a,ha,hmax⟩ := exists_max_image _ epValue ⟨b,hb⟩
    have hax : x ≤ epValue a := by
      obtain ⟨h₁,h₂,_⟩ := hdown b hb
      exact (le_of_not_gt fun h' => hb' ((ep_mem hd).mpr ⟨h₁,h₂,h'⟩)).trans (hmax _ hb)
    have hsub : epCoins D k (epValue a) ⊆ F.erase a := by
      intro c hc
      exact mem_erase.mpr ⟨fun he => ((ep_mem hd).mp hc).2.2.ne (congrArg epValue he),
        (hdown a ha).2.2 hc⟩
    by_cases hlt : n < epValue a
    · refine ⟨∅,empty_subset _,by simp [epWeight],?_⟩
      simp only [epWeight,sum_empty,Nat.sub_zero]
      exact fun he => hn' (ep_fs_mono (hdown a ha).2.2 ((ep_relation hd hlt).mpr he))
    have hw := epb_erase_sum ha
    have hh : n - epValue a ∉ epFS (F.erase a) := by
      rintro ⟨s,hs,hh⟩
      apply hn'
      have hna : a ∉ s := fun ha => (mem_erase.mp (hs ha)).1 rfl
      refine ⟨insert a s,insert_subset ha (hs.trans (erase_subset _ _)),?_⟩
      rw [epWeight,sum_insert hna,show ∑ c ∈ s, epValue c = _ from hh]
      omega
    obtain ⟨T,hT,hT',hh'⟩ := ih _ (erase_ssubset ha) ((ep_mono _ _ hax).trans hsub)
      (by
        intro c hc
        have hcf := mem_of_mem_erase hc
        exact ⟨(hdown _ hcf).1,(hdown _ hcf).2.1,(ep_mono _ _ (hmax c hcf)).trans hsub⟩)
      (n := n - epValue a) (by omega) hh
    have hna : a ∉ T := fun ht => (mem_erase.mp (mem_sdiff.mp (hT ht)).1).1 rfl
    have he : epWeight (insert a T) = epValue a + epWeight T := sum_insert hna
    refine ⟨insert a T,?_,by omega,by rwa [he,← Nat.sub_sub]⟩
    refine insert_subset (mem_sdiff.mpr ⟨ha,fun h' => ((ep_mem hd).mp h').2.2.not_ge hax⟩) ?_
    intro c hc
    exact mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp (hT hc)).1,(mem_sdiff.mp (hT hc)).2⟩

end EPBLanding

section EPBCompat
open Finset

def epbSync (D : Finset ℕ) (k v b : ℕ) :=
  ∀ d ∈ D, epwRoot d = b → ∃ j : ℕ, k ≤ j ∧ d^j = v

lemma epb_sync {D : Finset ℕ} {k d v : ℕ} (hd : ∀ e ∈ D, 3 ≤ e) (hd' : d ∈ D)
    (hc : ∀ e ∈ D, ∀ l m : ℕ, 0 < l → 0 < m → e^l = d^m →
       ∃ j : ℕ, k ≤ j ∧ e^j = v) :
    epbSync D k v (epwRoot d) := by
  intro e he h
  have hd'' := hd d hd'
  have he' := hd e he
  obtain ⟨i,hi⟩ := (epw_root (show 1 < d by omega)).2.1
  obtain ⟨j,hj⟩ := (epw_root (show 1 < e by omega)).2.1
  rw [h] at hj
  refine hc e he i j ?_ ?_ ?_
  · by_contra! h
    rw [show i = 0 by omega,pow_zero] at hi
    omega
  · by_contra! h
    rw [show j = 0 by omega,pow_zero] at hj
    omega
  · exact (congrArg (· ^ i) hj.symm).trans (by
      rw [← pow_mul,mul_comm,pow_mul,hi])

lemma epb_sync_low {D : Finset ℕ} {k v b : ℕ} (hd : ∀ e ∈ D, 3 ≤ e)
    (hv : 1 < v) (hc : epbSync D k v b) :
    epwClass (epCoins D k v) b < v := by
  classical
  let A := D.filter (fun d => epwRoot d = b)
  have ha (d : ℕ) (hd' : d ∈ A) := hd d (mem_filter.mp hd').1
  have hh (d : ℕ) (hd' : d ∈ A) : ∃ j : ℕ, k ≤ j ∧ d^j = v :=
    hc d (mem_filter.mp hd').1 (mem_filter.mp hd').2
  have he : (epCoins D k v).filter (fun p => epwRoot p.1 = b) = epCoins A k v := by
    ext p
    simp only [mem_filter,ep_mem hd,ep_mem ha,A]
    tauto
  have hw : (∑ d ∈ A, (d - 1 : ℚ)⁻¹) ≤ 683/1000 := by
    apply le_trans _ (etW_max hd hv)
    unfold etW
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd'
      obtain ⟨j,_,hj⟩ := hh d hd'
      exact mem_filter.mpr ⟨(mem_filter.mp hd').1,j,hj⟩
    · intro d hd' _
      exact (et_weight_pos (hd _ (mem_filter.mp hd').1)).le
  have hw' : 0 ≤ ∑ d ∈ A, (d:ℚ)^k * (d - 1 : ℚ)⁻¹ :=
    sum_nonneg fun d hd' => mul_nonneg (by positivity) (et_weight_pos (ha d hd')).le
  have hM : (∑ d ∈ A, ((epNext d k v:ℚ) - v) * (d - 1 : ℚ)⁻¹) = 0 := by
    refine sum_eq_zero fun d hd' => ?_
    obtain ⟨j,hjk,hj⟩ := hh d hd'
    have h' : 1 < d := by have := ha d hd'; omega
    have hn : epNext d k v = v := le_antisymm (by
      unfold epNext
      exact (Nat.pow_le_pow_right (by omega) (max_le hjk
        ((Nat.clog_le_iff_le_pow h').mpr hj.ge))).trans_eq hj) (ep_le_next (ha d hd') k v)
    rw [hn,sub_self,zero_mul]
  have hsum := ep_sum_exact A k v ha
  rw [hM] at hsum
  have hv' : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  have hl := mul_le_mul_of_nonneg_left hw hv'.le
  rw [epwClass,he,epWeight]
  exact_mod_cast (show (↑(∑ a ∈ epCoins A k v, epValue a) : ℚ) < v by linarith)

lemma epb_wide {D : Finset ℕ} {k v y : ℕ} {E : Finset epLabel}
    (hd : ∀ e ∈ D, 3 ≤ e) (he : E ⊆ epCoins D k y \ epCoins D k v) :
    ∀ a ∈ E, a.1 ∈ D ∧ k ≤ a.2 ∧ v ≤ epValue a := by
  intro a ha
  obtain ⟨ha',ha''⟩ := mem_sdiff.mp (he ha)
  obtain ⟨h₁,h₂,_⟩ := (ep_mem hd).mp ha'
  exact ⟨h₁,h₂,le_of_not_gt (fun h => ha'' ((ep_mem hd).mpr ⟨h₁,h₂,h⟩))⟩

lemma epb_sync_dvd {D : Finset ℕ} {k v b y : ℕ} {E : Finset epLabel}
    (hd : ∀ e ∈ D, 3 ≤ e) (hc : epbSync D k v b)
    (he : E ⊆ epCoins D k y \ epCoins D k v) :
    v ∣ epwClass E b := by
  apply Finset.dvd_sum
  intro p hp
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨h₁,_,h₃⟩ := epb_wide hd he _ hp'
  obtain ⟨j,_,hj⟩ := hc _ h₁ hp''
  have hp1 := hd _ h₁
  rw [←hj] at h₃ ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by omega : 1 < p.1)).mp h₃)

lemma epb_sync_strong {D : Finset ℕ} {k v b y : ℕ} {E : Finset epLabel}
    (hd : ∀ e ∈ D, 3 ≤ e) (hc : epbSync D k v b)
    (he : E ⊆ epCoins D k y \ epCoins D k v)
    (hn : ∀ p ∈ E, epValue p ≠ v) :
    b*v ∣ epwClass E b := by
  apply Finset.dvd_sum
  intro p hp
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨h₁,_,h₃⟩ := epb_wide hd he _ hp'
  obtain ⟨j,_,hj⟩ := hc _ h₁ hp''
  have hp1 := hd _ h₁
  have hj' : j < p.2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < p.1)).mp
    (hj.trans_lt (lt_of_le_of_ne h₃ (Ne.symm (hn p hp'))))
  obtain ⟨i,hi⟩ := (epw_root (by omega : 1 < p.1)).2.1
  rw [hp''] at hi
  have hi' : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,pow_zero] at hi
    omega
  have hb : b ∣ p.1 := by rw [← hi]; exact dvd_pow_self b hi'.ne'
  apply dvd_trans _ (Nat.pow_dvd_pow p.1 hj')
  rw [pow_succ',hj]
  exact mul_dvd_mul_right hb _

lemma epb_class_union {E F : Finset epLabel} (h : Disjoint E F) (b : ℕ) :
    epwClass (E ∪ F) b = epwClass E b + epwClass F b := by
  unfold epwClass
  rw [filter_union]
  exact epb_weight_union (h.mono (filter_subset _ _) (filter_subset _ _))

def epbApart (D : Finset ℕ) (k v : ℕ) (E F : Finset epLabel) :=
  ∃ b ∈ D.image epwRoot, ∀ A ⊆ epCoins D k v, ∀ B ⊆ epCoins D k v,
    epwClass (E ∪ A) b ≠ epwClass (F ∪ B) b

lemma epb_disj {α : Type} [DecidableEq α] {F E A B : Finset α} (ha : A ⊆ F \ E) (hb : B ⊆ E) :
    Disjoint A B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ha h)).2 (hb h')

lemma epb_apart {D : Finset ℕ} {k v b y : ℕ} {E F : Finset epLabel}
    (hd : ∀ e ∈ D, 3 ≤ e) (hv : 1 < v) (hc : epbSync D k v b) (hb : b ∈ D.image epwRoot)
    (he : E ⊆ epCoins D k y \ epCoins D k v) (hf : F ⊆ epCoins D k y \ epCoins D k v)
    (hne : epwClass E b ≠ epwClass F b) : epbApart D k v E F := by
  have hlt : ∀ A ⊆ epCoins D k v, epwClass A b < v := by
    intro A hA
    exact (ep_weight_mono (filter_subset_filter _ hA)).trans_lt (epb_sync_low hd hv hc)
  refine ⟨b,hb,?_⟩
  intro A hA B hB h
  rw [epb_class_union (epb_disj he hA), epb_class_union (epb_disj hf hB)] at h
  have hm := congrArg (· % v) h
  simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd (epb_sync_dvd hd hc he),
    Nat.mod_eq_zero_of_dvd (epb_sync_dvd hd hc hf), Nat.mod_eq_of_lt (hlt A hA),
    Nat.mod_eq_of_lt (hlt B hB),zero_add] at hm
  exact hne (by omega)

end EPBCompat
