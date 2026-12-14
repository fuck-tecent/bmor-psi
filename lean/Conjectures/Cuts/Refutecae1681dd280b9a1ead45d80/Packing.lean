import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
An invariant for small sets of unused nodes gives a disjoint assignment of resource blocks.
-/

section

open Finset

namespace E611

variable {H d h k : ℕ} {p : Fin d → Equiv.Perm (Bits H)}

-- All volumes are counted in leaves. At level h we only test unions of level h nodes.
private def Whole (h : ℕ) (R : Finset (Bits H)) : Prop :=
  ∀ ⦃x y : Bits H⦄, x ∈ R → Agree h x y → y ∈ R

private def WholeRows (h : ℕ) (S : Finset (Row H)) : Prop :=
  ∀ ⦃t : Sheet⦄ ⦃x y : Bits H⦄, (t, x) ∈ S → Agree h x y → (t, y) ∈ S

private def reach (p : Fin d → Equiv.Perm (Bits H)) (S : Finset (Row H)) : Finset (Bits H) :=
  univ.biUnion fun i => (S.image Prod.snd).image (p i)

private def free (p : Fin d → Equiv.Perm (Bits H)) (R : Finset (Bits H))
    (S : Finset (Row H)) : Finset (Bits H) := reach p S \ R

private def Enough (p : Fin d → Equiv.Perm (Bits H)) (h : ℕ)
    (A : Finset (Row H)) (R : Finset (Bits H)) : Prop :=
  ∀ S : Finset (Row H), S ⊆ A → WholeRows h S → 4 * S.card ≤ 2 ^ H →
    S.card ≤ (free p R S).card

variable {A S T : Finset (Row H)} {R Y : Finset (Bits H)}

private lemma inReach {b : Bits H} :
    b ∈ reach p S ↔ ∃ (i : Fin d) (t : Sheet) (a : Bits H), (t, a) ∈ S ∧ p i a = b := by
  constructor
  · intro hb
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨⟨t, x⟩, hx, rfl⟩ := mem_image.mp ha
    exact ⟨i, t, x, hx, rfl⟩
  · rintro ⟨i, t, a, ha, rfl⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr
      ⟨a, mem_image.mpr ⟨(t, a), ha, rfl⟩, rfl⟩⟩

private lemma free_mono (p : Fin d → Equiv.Perm (Bits H)) (R : Finset (Bits H))
    (hST : S ⊆ T) : free p R S ⊆ free p R T := by
  intro b hb
  obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
  obtain ⟨i, t, a, ha, rfl⟩ := inReach.mp hb
  exact mem_sdiff.mpr ⟨inReach.mpr ⟨i, t, a, hST ha, rfl⟩, hn⟩

private lemma free_union (p : Fin d → Equiv.Perm (Bits H)) (R : Finset (Bits H))
    (S T : Finset (Row H)) : free p R (S ∪ T) ⊆ free p R S ∪ free p R T := by
  intro b hb
  obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
  obtain ⟨i, t, a, ha, rfl⟩ := inReach.mp hb
  rcases mem_union.mp ha with hs | ht
  · exact mem_union_left _ (mem_sdiff.mpr ⟨inReach.mpr ⟨i, t, a, hs, rfl⟩, hn⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨inReach.mpr ⟨i, t, a, ht, rfl⟩, hn⟩)

private lemma free_inter (p : Fin d → Equiv.Perm (Bits H)) (R : Finset (Bits H))
    (S T : Finset (Row H)) : free p R (S ∩ T) ⊆ free p R S ∩ free p R T :=
  subset_inter (free_mono p R inter_subset_left) (free_mono p R inter_subset_right)

private lemma free_submod (p : Fin d → Equiv.Perm (Bits H)) (R : Finset (Bits H))
    (S T : Finset (Row H)) :
    (free p R (S ∪ T)).card + (free p R (S ∩ T)).card ≤
      (free p R S).card + (free p R T).card := by
  exact (Nat.add_le_add (card_le_card (free_union p R S T))
    (card_le_card (free_inter p R S T))).trans_eq (card_union_add_card_inter _ _)

private lemma grow (he : Expands p) (hs : 4 * S.card ≤ 2 ^ H) :
    2 * S.card ≤ (reach p S).card := by
  have hsub : S ⊆ (univ : Finset Sheet) ×ˢ S.image Prod.snd := by
    intro x hx
    exact mem_product.mpr ⟨mem_univ _, mem_image_of_mem Prod.snd hx⟩
  have hc := card_le_card hsub
  rw [card_product, card_univ, show Fintype.card Sheet = 32 by simp [Sheet]] at hc
  have h0 : min (2 ^ H) (128 * (S.image Prod.snd).card) ≤ 2 * (reach p S).card :=
    he (S.image Prod.snd)
  omega

private lemma wholeRows_union (hs : WholeRows h S) (ht : WholeRows h T) :
    WholeRows h (S ∪ T) := by
  intro t x y hx hxy
  exact mem_union.mpr ((mem_union.mp hx).imp (fun a => hs a hxy) (fun b => ht b hxy))

private lemma wholeRows_inter (hs : WholeRows h S) (ht : WholeRows h T) :
    WholeRows h (S ∩ T) := by
  intro t x y hx hxy
  exact mem_inter.mpr ⟨hs (mem_inter.mp hx).1 hxy, ht (mem_inter.mp hx).2 hxy⟩

private lemma whole_union (hs : Whole h R) (ht : Whole h Y) :
    Whole h (R ∪ Y) := by
  intro x y hx hxy
  exact mem_union.mpr ((mem_union.mp hx).imp (fun a => hs a hxy) (fun b => ht b hxy))

private lemma wholeRows_diff (hs : WholeRows h S) (ht : WholeRows h T) :
    WholeRows h (S \ T) := by
  intro t x y hx hxy
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hs hx hxy, fun hy => hn (ht hy hxy.symm)⟩

private lemma whole_free (hp : ∀ i, Preserves (p i)) (hr : Whole h R)
    (hs : WholeRows h S) : Whole h (free p R S) := by
  intro x y hx hxy
  obtain ⟨hb, hn⟩ := mem_sdiff.mp hx
  obtain ⟨i, t, a, ha, rfl⟩ := inReach.mp hb
  have he : Agree h a ((p i).symm y) :=
    (hp i h a _).mpr (by simpa only [Equiv.apply_symm_apply] using hxy)
  exact mem_sdiff.mpr ⟨inReach.mpr
    ⟨i, t, _, hs ha he, (p i).apply_symm_apply y⟩, fun hy => hn (hr hy hxy.symm)⟩

private lemma whole_cyl (h : ℕ) (a : Bits H) : Whole h (cyl h a) :=
  fun _ _ hx hxy => mem_cyl.mpr ((mem_cyl.mp hx).trans hxy)

private lemma whole_node {x : Node H} {a : Bits H} (hx : x.2 = cyl h a) :
    WholeRows h (rows x) := by
  intro t b c hb hbc
  rw [mem_rows, hx] at hb ⊢
  exact ⟨hb.1, whole_cyl h a hb.2 hbc⟩

private lemma card_blocks {α : Type} [DecidableEq α] (B : α → Finset α)
    (m : ℕ) (hb : ∀ x, x ∈ B x) (he : ∀ x y, y ∈ B x → B x = B y)
    (hc : ∀ x, (B x).card = m) (F : Finset α) (hf : ∀ x ∈ F, B x ⊆ F) :
    m ∣ F.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [card_empty, dvd_zero]
    have hs := hf x hx
    have hn : F \ B x ⊂ F :=
      ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub hx)).2 (hb x)⟩
    have hd : m ∣ (F \ B x).card := by
      apply ih _ hn
      intro y hy z hz
      obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hf y hy hz, fun hzx => hny ?_⟩
      rw [he x z hzx, ← he y z hz]
      exact hb y
    rw [card_sdiff_of_subset hs] at hd
    have ht : (B x).card ≤ F.card := card_le_card hs
    rw [hc] at ht hd
    exact (Nat.sub_add_cancel ht) ▸ (dvd_add hd (dvd_refl m))

private lemma whole_dvd (hh : h ≤ H) (hr : Whole h R) : 2 ^ (H-h) ∣ R.card := by
  apply card_blocks (cyl h) _ (mem_cyl_self h) (fun _ _ => cyl_eq) (cyl_card hh)
  exact fun _ hx _ hy => hr hx (mem_cyl.mp hy)

private lemma wholeRows_dvd (hh : h ≤ H) (hs : WholeRows h S) : 2 ^ (H-h) ∣ S.card := by
  let B : Row H → Finset (Row H) := fun a => rows (a.1, cyl h a.2)
  have hb (a : Row H) : a ∈ B a := mem_rows.mpr ⟨rfl, mem_cyl_self _ _⟩
  have he (a b : Row H) (hba : b ∈ B a) : B a = B b := by
    have h1 : b.1 = a.1 ∧ b.2 ∈ cyl h a.2 := mem_rows.mp hba
    dsimp [B]
    rw [h1.1, cyl_eq h1.2]
  have hc (a : Row H) : (B a).card = 2 ^ (H-h) := by
    rw [show B a = rows (a.1, cyl h a.2) from rfl, rows_card]
    exact cyl_card hh _
  apply card_blocks B _ hb he hc
  rintro ⟨t, a⟩ ha ⟨u, b⟩ hb'
  have hm : u = t ∧ b ∈ cyl h a := mem_rows.mp hb'
  rw [hm.1]
  exact hs ha (mem_cyl.mp hm.2)

-- When a new node is assigned, the only obstructions are sets attaining equality.
private structure Tight (p : Fin d → Equiv.Perm (Bits H)) (h : ℕ)
    (A : Finset (Row H)) (R : Finset (Bits H)) (S : Finset (Row H)) : Prop where
  sub : S ⊆ A
  whole : WholeRows h S
  small : 4 * S.card ≤ 2 ^ H
  eqn : (free p R S).card = S.card

private lemma tight_bound (he : Expands p) (ht : Tight p h A R S) : S.card ≤ R.card := by
  have h1 := grow he ht.small
  have h2 := le_card_sdiff R (reach p S)
  have h3 := ht.eqn
  unfold free at h3
  omega

private lemma tight_union (he : Expands p) (hv : 16 * R.card ≤ 2 ^ H)
    (hi : Enough p h A R) (hs : Tight p h A R S) (ht : Tight p h A R T) :
    Tight p h A R (S ∪ T) := by
  have h1 := tight_bound he hs
  have h2 := tight_bound he ht
  have hc := card_union_add_card_inter S T
  have h3 : 4 * (S ∪ T).card ≤ 2 ^ H := by omega
  have h4 := union_subset hs.sub ht.sub
  have h5 := wholeRows_union hs.whole ht.whole
  refine ⟨h4, h5, h3, ?_⟩
  have h6 := hi _ h4 h5 h3
  have h7 := hi (S ∩ T) (inter_subset_left.trans hs.sub)
    (wholeRows_inter hs.whole ht.whole) (by omega)
  have h8 := free_submod p R S T
  rw [hs.eqn, ht.eqn] at h8
  omega

private lemma largest_tight (he : Expands p) (hv : 16 * R.card ≤ 2 ^ H)
    (hi : Enough p h A R) :
    ∃ U, Tight p h A R U ∧ ∀ S, Tight p h A R S → S ⊆ U := by
  classical
  let F := A.powerset.filter (Tight p h A R)
  have hF (S : Finset (Row H)) : S ∈ F ↔ Tight p h A R S := by
    rw [show F = A.powerset.filter (Tight p h A R) from rfl, mem_filter, mem_powerset]
    exact ⟨And.right, fun hs => ⟨hs.sub, hs⟩⟩
  have h0 : F.Nonempty := by
    refine ⟨∅, (hF _).mpr ⟨empty_subset _, ?_, by simp, ?_⟩⟩
    · intro t x y hx
      exact (notMem_empty _ hx).elim
    · simp [free, reach]
  obtain ⟨U, hu, hmax⟩ := F.exists_max_image Finset.card h0
  have hU := (hF _).mp hu
  refine ⟨U, hU, fun S hs => ?_⟩
  have hb := hmax _ ((hF _).mpr (tight_union he hv hi hU hs))
  have heu : U = U ∪ S := eq_of_subset_of_card_le subset_union_left hb
  exact subset_union_right.trans heu.symm.subset

private lemma apart {a b : Bits H} (hx : Y = cyl h a)
    (hb : b ∈ Y) (hr : Whole h R) (hn : b ∉ R) : Disjoint Y R := by
  rw [hx] at hb ⊢
  apply disjoint_left.mpr
  intro c hc hc'
  exact hn (hr hc' ((mem_cyl.mp hc).symm.trans (mem_cyl.mp hb)))

private lemma one_more {x : Node H} {a : Bits H}
    (hp : ∀ i, Preserves (p i)) (he : Expands p)
    (hh : h ≤ H) (hr : Whole h R) (hi : Enough p h A R)
    (hx : x.2 = cyl h a) (ha : rows x ⊆ A)
    (hv : 16 * (R.card + (rows x).card) ≤ 2 ^ H) :
    ∃ i : Fin d, Disjoint (proj p i x) R ∧
      Enough p h (A \ rows x) (R ∪ proj p i x) := by
  have hi' : Enough p h (A \ rows x) R :=
    fun S hs => hi S (hs.trans sdiff_subset)
  obtain ⟨U, hu, hmax⟩ := largest_tight he (by omega) hi'
  have hu1 := tight_bound he hu
  have hxpos : 0 < (rows x).card := by
    rw [rows_card, hx]
    exact card_pos.mpr ⟨a, mem_cyl_self _ _⟩
  have hdis : Disjoint U (rows x) :=
    disjoint_left.mpr fun _ hf => (mem_sdiff.mp (hu.sub hf)).2
  have hc := card_union_of_disjoint hdis
  have hw := hi (U ∪ rows x) (union_subset (hu.sub.trans sdiff_subset) ha)
    (wholeRows_union hu.whole (whole_node hx)) (by omega)
  have hnot : ¬ free p R (U ∪ rows x) ⊆ free p R U := by
    intro hsub
    have hle := card_le_card hsub
    rw [hu.eqn] at hle
    omega
  obtain ⟨b, hb, hn⟩ := not_subset.mp hnot
  have hbx := (mem_union.mp (free_union p R U (rows x) hb)).resolve_left hn
  obtain ⟨hbr, hnr⟩ := mem_sdiff.mp hbx
  obtain ⟨i, t, z, hz, hzb⟩ := inReach.mp hbr
  have hy : proj p i x = cyl h (p i a) := by
    unfold proj
    rw [hx, (hp i).image_cyl]
  have hby : b ∈ proj p i x := mem_image.mpr ⟨z, (mem_rows.mp hz).2, hzb⟩
  have hyu := apart hy hby (whole_free hp hr hu.whole) hn
  refine ⟨i, apart hy hby hr hnr, ?_⟩
  intro S hs hs' hsize
  have hless := hi' S hs hs' hsize
  have hyS : free p R S \ proj p i x = free p (R ∪ proj p i x) S := by
    ext b'
    simp only [free, mem_sdiff, mem_union, not_or, and_assoc]
  rw [← hyS]
  rcases hless.eq_or_lt with heq | hlt
  · have hsub := hmax S ⟨hs, hs', hsize, heq.symm⟩
    apply le_trans hless
    apply card_le_card
    intro z' hm
    exact mem_sdiff.mpr ⟨hm, fun hz' =>
      disjoint_left.mp hyu hz' (free_mono p R hsub hm)⟩
  · have hd := Nat.dvd_sub (whole_dvd hh (whole_free hp hr hs')) (wholeRows_dvd hh hs')
    have hstep := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    have hrem := le_card_sdiff (proj p i x) (free p R S)
    have hcount : (proj p i x).card = 2 ^ (H-h) := by rw [hy, cyl_card hh]
    omega

-- Exchange the two children at coordinate h on the leaves of each tree.
private def twin (h : ℕ) (a : Bits H) : Bits H :=
  fun i => if i.val = h then !(a i) else a i

private def twinRow (h : ℕ) (r : Row H) : Row H := (r.1, twin h r.2)

private lemma twin_twice (h : ℕ) (a : Bits H) : twin h (twin h a) = a := by
  funext i
  by_cases hi : i.val = h <;> simp [twin, hi]

private lemma twinRow_twice (h : ℕ) (r : Row H) : twinRow h (twinRow h r) = r := by
  simp [twinRow, twin_twice]

private lemma twin_agree (h : ℕ) (a : Bits H) : Agree h a (twin h a) := by
  intro i hi
  simp [twin, ne_of_lt hi]

private lemma twin_distinct (hh : h < H) (a : Bits H) : ¬ Agree (h+1) a (twin h a) := by
  intro ha
  have hc := ha ⟨h, hh⟩ (Nat.lt_succ_self h)
  simp [twin] at hc

private lemma other_child {a b : Bits H} (hab : Agree h a b)
    (hn : ¬ Agree (h+1) a b) : Agree (h+1) (twin h a) b := by
  intro i hi
  by_cases he : i.val = h
  · have hne : a i ≠ b i := by
      intro hi'
      apply hn
      intro j hj
      by_cases hj' : j.val = h
      · rw [show j = i from Fin.ext (hj'.trans he.symm)]
        exact hi'
      · exact hab j (by omega)
    simp only [twin, ite_eq_left he]
    cases h1 : a i <;> cases h2 : b i <;> simp_all only [ne_eq, not_true_eq_false,
      Bool.not_false, Bool.not_true]
  · simp only [twin, ite_eq_right he]
    exact hab i (by omega)

private lemma twin_mem {t : Sheet} {a : Bits H} :
    (t, a) ∈ S.image (twinRow h) ↔ (t, twin h a) ∈ S := by
  constructor
  · intro ha
    have hf : twinRow h (t, a) ∈ S := by
      obtain ⟨r, hr, he⟩ := mem_image.mp ha
      rw [← he, twinRow_twice]
      exact hr
    exact hf
  · intro ha
    exact mem_image.mpr ⟨twinRow h (t, a), ha, twinRow_twice h _⟩

private lemma parent_union (hs : WholeRows (h+1) S) :
    WholeRows h (S ∪ S.image (twinRow h)) := by
  have aux {t : Sheet} {a b : Bits H} (ha : (t, a) ∈ S) (hab : Agree h a b) :
      (t, b) ∈ S ∪ S.image (twinRow h) := by
    by_cases he : Agree (h+1) b a
    · exact mem_union_left _ (hs ha he.symm)
    · exact mem_union_right _ (twin_mem.mpr (hs ha (other_child hab.symm he).symm))
  intro t a b ha hab
  rcases mem_union.mp ha with ha' | ha'
  · exact aux ha' hab
  · exact aux (twin_mem.mp ha') ((twin_agree h a).symm.trans hab)

private lemma parent_inter (hs : WholeRows (h+1) S) :
    WholeRows h (S ∩ S.image (twinRow h)) := by
  intro t a b ha hab
  obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
  have aux {c : Bits H} (hac : Agree h a c) : (t, c) ∈ S := by
    by_cases he : Agree (h+1) a c
    · exact hs ha1 he
    · exact hs (twin_mem.mp ha2) (other_child hac he)
  exact mem_inter.mpr ⟨aux hab, twin_mem.mpr (aux (hab.trans (twin_agree h b)))⟩

private lemma twin_free (hp : ∀ i, Preserves (p i)) (hh : h < H)
    (hr : Whole h R) (hs : WholeRows (h+1) S) :
    (free p R (S.image (twinRow h))).card ≤ (free p R S).card := by
  have hinj : Function.Injective (twin (H := H) h) :=
    Function.Involutive.injective (twin_twice h)
  rw [← card_image_of_injective _ hinj]
  apply card_le_card
  intro b hb
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
  obtain ⟨hreach, hn⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨?_, fun hm => hn (hr hm (twin_agree h z).symm)⟩
  obtain ⟨i, t, a, ha, rfl⟩ := inReach.mp hreach
  let c := (p i).symm (twin h (p i a))
  have hc : p i c = twin h (p i a) := (p i).apply_symm_apply _
  have hac : Agree h a c := (hp i h a c).mpr (hc.symm ▸ twin_agree h (p i a))
  have hnc : ¬ Agree (h+1) a c := by
    intro hc'
    have hd := (hp i _ a c).mp hc'
    rw [hc] at hd
    exact twin_distinct hh _ hd
  exact inReach.mpr ⟨i, t, c, hs (twin_mem.mp ha) (other_child hac hnc), hc⟩

private lemma descend (hp : ∀ i, Preserves (p i)) (he : Expands p) (hh : h < H)
    (ha : WholeRows h A) (hr : Whole h R) (hv : 16 * R.card ≤ 2 ^ H)
    (hi : Enough p h A R) : Enough p (h+1) A R := by
  intro S hs hs' hsize
  by_cases hb : 8 * S.card ≤ 2 ^ H
  · have hinj : Function.Injective (twinRow (H := H) h) :=
      Function.Involutive.injective (twinRow_twice h)
    have hcard := card_union_add_card_inter S (S.image (twinRow h))
    rw [card_image_of_injective S hinj] at hcard
    have hs2 : S.image (twinRow h) ⊆ A := by
      rintro ⟨t, a⟩ hm
      exact ha (hs (twin_mem.mp hm)) (twin_agree h a).symm
    have hu := hi _ (union_subset hs hs2) (parent_union hs') (by omega)
    have ht := hi _ (inter_subset_left.trans hs) (parent_inter hs') (by omega)
    have hc := free_submod p R S (S.image (twinRow h))
    have hd := twin_free hp hh hr hs'
    omega
  · have hbig := grow he hsize
    have hrem := le_card_sdiff R (reach p S)
    unfold free
    omega

private lemma advance (hp : ∀ i, Preserves (p i)) (he : Expands p)
    (ha : WholeRows h A) (hr : Whole h R) (hv : 16 * R.card ≤ 2 ^ H)
    (hi : Enough p h A R) (hk : h ≤ k) (hkH : k ≤ H) : Enough p k A R := by
  induction k, hk using Nat.le_induction with
  | base => exact hi
  | succ k hk ih =>
    exact descend hp he hkH (fun _ _ _ hx hxy => ha hx (hxy.mono hk))
      (fun _ _ hx hxy => hr hx (hxy.mono hk)) hv (ih (by omega))

-- Assign a node of smallest depth, then recurse on the other requests.
private lemma packRest (hp : ∀ i, Preserves (p i)) (he : Expands p) (i₀ : Fin d)
    (C : Finset (Node H)) (ha : WholeRows h A) (hr : Whole h R) (hi : Enough p h A R)
    (hd : ∀ x ∈ C, ∃ k, h ≤ k ∧ k ≤ H ∧ ∃ a, x.2 = cyl k a)
    (hf : ∀ x ∈ C, rows x ⊆ A)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (rows x) (rows y))
    (hv : 16 * (R.card + (C.biUnion rows).card) ≤ 2 ^ H) :
    ∃ f : Node H → Fin d, (∀ x ∈ C, Disjoint (proj p (f x) x) R) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (proj p (f x) x) (proj p (f y) y) := by
  classical
  induction C using Finset.strongInductionOn generalizing h A R with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => i₀, by simp, by simp⟩
    choose! level hlevel using hd
    obtain ⟨x, hx, hmin⟩ := C.exists_min_image level hne
    obtain ⟨hk, hkH, a, hxa⟩ := hlevel x hx
    let D := C.erase x
    have hD : D ⊂ C := erase_ssubset hx
    have hdx {y : Node H} (hy : y ∈ D) : Disjoint (rows y) (rows x) :=
      hsep y (hD.1 hy) x hx (mem_erase.mp hy).1
    have hcy : Disjoint (rows x) (D.biUnion rows) := by
      apply disjoint_left.mpr
      intro b hb hb'
      obtain ⟨y, hy, hby⟩ := mem_biUnion.mp hb'
      exact disjoint_left.mp (hdx hy) hby hb
    have hvol : (C.biUnion rows).card = (rows x).card + (D.biUnion rows).card := by
      rw [← card_union_of_disjoint hcy, ← biUnion_insert]
      unfold D
      rw [insert_erase hx]
    have hkA : WholeRows (level x) A :=
      fun _ _ _ hb hbc => ha hb (hbc.mono hk)
    have hkR : Whole (level x) R :=
      fun _ _ hb hbc => hr hb (hbc.mono hk)
    have hkI := advance hp he ha hr (by omega) hi hk hkH
    obtain ⟨i, hdis, hi'⟩ := one_more hp he hkH hkR hkI hxa (hf x hx) (by omega)
    have hproj : proj p i x = cyl (level x) (p i a) := by
      unfold proj
      rw [hxa, (hp i).image_cyl]
    have hwhole : Whole (level x) (proj p i x) := by
      rw [hproj]
      exact whole_cyl _ _
    have heq : (proj p i x).card = (rows x).card := by
      rw [rows_card, proj, card_image_of_injective _ (p i).injective]
    have hv' : 16 * ((R ∪ proj p i x).card + (D.biUnion rows).card) ≤ 2 ^ H := by
      rw [card_union_of_disjoint hdis.symm, heq]
      omega
    have hd' : ∀ y ∈ D, ∃ k, level x ≤ k ∧ k ≤ H ∧ ∃ a, y.2 = cyl k a :=
      fun y hy => ⟨level y, hmin y (hD.1 hy), (hlevel y (hD.1 hy)).2⟩
    have hf' : ∀ y ∈ D, rows y ⊆ A \ rows x := by
      intro y hy b hb
      exact mem_sdiff.mpr ⟨hf y (hD.1 hy) hb, disjoint_left.mp (hdx hy) hb⟩
    obtain ⟨g, hg, hg'⟩ := ih D hD (wholeRows_diff hkA (whole_node hxa))
      (whole_union hkR hwhole) hi' hd' hf'
      (fun y hy z hz => hsep y (hD.1 hy) z (hD.1 hz)) hv'
    refine ⟨Function.update g x i, ?_, ?_⟩
    · intro y hy
      by_cases hyx : y = x
      · subst y
        rw [Function.update_self]
        exact hdis
      · rw [Function.update_of_ne hyx]
        exact Disjoint.mono_right subset_union_left (hg y (mem_erase.mpr ⟨hyx, hy⟩))
    · intro y hy z hz hyz
      by_cases hyx : y = x
      · subst y
        rw [Function.update_self, Function.update_of_ne hyz.symm]
        exact (Disjoint.mono_right subset_union_right
          (hg z (mem_erase.mpr ⟨hyz.symm, hz⟩))).symm
      rw [Function.update_of_ne hyx]
      have hyD : y ∈ D := mem_erase.mpr ⟨hyx, hy⟩
      by_cases hzx : z = x
      · subst z
        rw [Function.update_self]
        exact Disjoint.mono_right subset_union_right (hg y hyD)
      · rw [Function.update_of_ne hzx]
        exact hg' y hyD z (mem_erase.mpr ⟨hzx, hz⟩) hyz

theorem hasPacking : HasPacking := by
  intro H d p hp he C hc hs hv
  have hi : Enough p 0 univ ∅ := by
    intro S _ _ hm
    rw [free, sdiff_empty]
    have hg := grow he hm
    omega
  let B : Finset (Bits H) := {fun _ => false}
  have hpos : 0 < (univ.biUnion fun i => B.image (p i)).card := by
    have hb := he B
    have hcard : B.card = 1 := card_singleton _
    have hpow : 0 < 2 ^ H := by positivity
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hpos
  obtain ⟨i, _, _⟩ := mem_biUnion.mp hb
  have hd : ∀ x ∈ C, ∃ k, 0 ≤ k ∧ k ≤ H ∧ ∃ a, x.2 = cyl k a := by
    intro x hx
    obtain ⟨k, hk, a, hxa⟩ := hc x hx
    exact ⟨k, Nat.zero_le k, hk, a, hxa⟩
  obtain ⟨f, _, hf⟩ := packRest hp he i C (fun _ _ _ _ _ => mem_univ _)
    (fun _ _ hx => (notMem_empty _ hx).elim) hi hd (fun _ _ => subset_univ _)
    hs (by simpa only [card_empty, zero_add] using hv)
  exact ⟨f, hf⟩

end E611

end

section

open Finset

namespace E611.Promotion

variable {H A : ℕ} {W U Y : Finset (Row H)} {x y : Node H}

/- Each selected node pays for its own rows. Disjoint nodes can use
   disjoint portions of each of the three sets. -/

def Allowed (A : ℕ) (W U Y : Finset (Row H)) (x : Node H) : Prop :=
  Valid x ∧ (Mid A x ∨ Tip x) ∧
    (rows x).card ≤ (rows x ∩ W).card + 2 * (rows x ∩ U).card + 2^A * (rows x ∩ Y).card

theorem node_eq (hx : Valid x) (h : rows x ⊆ rows y)
    (hc : (rows y).card ≤ (rows x).card) : x = y := by
  have hm (p : Bits H) (hp : p ∈ x.2) : x.1 = y.1 ∧ p ∈ y.2 := by
    exact mem_rows.mp (h (mem_rows.mpr ⟨rfl, hp⟩ : (x.1,p) ∈ rows x))
  obtain ⟨p,hp⟩ := hx.nonempty
  rw [rows_card, rows_card] at hc
  exact Prod.ext (hm p hp).1 (eq_of_subset_of_card_le (fun q hq => (hm q hq).2) hc)

theorem laminar (hx : Valid x) (hy : Valid y) (h : ¬ Disjoint (rows x) (rows y)) :
    rows x ⊆ rows y ∨ rows y ⊆ rows x := by
  obtain ⟨r, hr, hr'⟩ := not_disjoint_iff.mp h
  obtain ⟨h₁,h₂⟩ := mem_rows.mp hr
  obtain ⟨h₃,h₄⟩ := mem_rows.mp hr'
  have he := h₁.symm.trans h₃
  obtain ⟨a, _, u, hu⟩ := hx
  obtain ⟨b, _, v, hv⟩ := hy
  have hi : ¬ Disjoint (cyl a u) (cyl b v) := by
    rw [← hu, ← hv]
    exact not_disjoint_iff.mpr ⟨r.2, h₂, h₄⟩
  rcases le_total a b with hab | hba
  · right
    have hsub := cyl_laminar hab hi
    rw [← hu, ← hv] at hsub
    intro p hp
    exact mem_rows.mpr ⟨(mem_rows.mp hp).1.trans he.symm, hsub (mem_rows.mp hp).2⟩
  · left
    have hsub := cyl_laminar hba (fun h' => hi h'.symm)
    rw [← hu, ← hv] at hsub
    intro p hp
    exact mem_rows.mpr ⟨(mem_rows.mp hp).1.trans he, hsub (mem_rows.mp hp).2⟩

theorem choose_nodes (A : ℕ) (W U Y : Finset (Row H)) :
    ∃ S : Finset (Node H),
      (∀ x ∈ S, Allowed A W U Y x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (rows x) (rows y)) ∧
      (∀ x, Allowed A W U Y x → rows x ⊆ S.biUnion rows) ∧
      ∀ x ∈ S, ∀ y, Allowed A W U Y y → rows x ⊆ rows y →
        (rows y).card ≤ (rows x).card := by
  classical
  let T := univ.filter (Allowed A W U Y)
  let S := T.filter fun x => ∀ y, Allowed A W U Y y → rows x ⊆ rows y →
    (rows y).card ≤ (rows x).card
  have ok (x) (hx : x ∈ S) : Allowed A W U Y x :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have mx (x) (hx : x ∈ S) (y) (hy : Allowed A W U Y y) (h : rows x ⊆ rows y) :
      (rows y).card ≤ (rows x).card :=
    (mem_filter.mp hx).2 y hy h
  refine ⟨S, ok, ?_, ?_, mx⟩
  · intro x hx y hy hne
    by_contra h
    rcases laminar (ok x hx).1 (ok y hy).1 h with hsub | hsub
    · exact hne (node_eq (ok x hx).1 hsub (mx x hx y (ok y hy) hsub))
    · exact hne.symm (node_eq (ok y hy).1 hsub (mx y hy x (ok x hx) hsub))
  · intro x hx
    let Z := T.filter fun y => rows x ⊆ rows y
    have hz : Z.Nonempty :=
      ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, Subset.rfl⟩⟩
    obtain ⟨y, hy, hymax⟩ := Z.exists_max_image (fun z => (rows z).card) hz
    obtain ⟨hyt, hxy⟩ := mem_filter.mp hy
    have hys : y ∈ S := by
      refine mem_filter.mpr ⟨hyt, ?_⟩
      intro z hz' hyz
      exact hymax z (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hz'⟩, hxy.trans hyz⟩)
    intro r hr
    exact mem_biUnion.mpr ⟨y, hys, hxy hr⟩

theorem sum_parts {S : Finset (Node H)}
    (hd : Set.PairwiseDisjoint (↑S : Set (Node H)) rows) (T : Finset (Row H)) :
    ∑ x ∈ S, (rows x ∩ T).card ≤ T.card := by
  have hi : Set.PairwiseDisjoint (↑S : Set (Node H)) (fun x => rows x ∩ T) := by
    intro x hx y hy hne
    exact (hd hx hy hne).mono inter_subset_left inter_subset_left
  rw [← card_biUnion hi]
  exact card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_right))

theorem volume {S : Finset (Node H)} (h : ∀ x ∈ S, Allowed A W U Y x)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (rows x) (rows y)) :
    (S.biUnion rows).card ≤ W.card + 2 * U.card + 2^A * Y.card := by
  have hd' : Set.PairwiseDisjoint (↑S : Set (Node H)) rows :=
    fun _ hx _ hy hne => hd _ hx _ hy hne
  rw [card_biUnion hd']
  have hsum := sum_le_sum (s := S) (fun x hx => (h x hx).2.2)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  exact hsum.trans (Nat.add_le_add
    (Nat.add_le_add (sum_parts hd' W) (Nat.mul_le_mul_left _ (sum_parts hd' U)))
    (Nat.mul_le_mul_left _ (sum_parts hd' Y)))

end E611.Promotion

end

section

open Finset

namespace E611
namespace Promotion

variable {H A : ℕ} {W U Y : Finset (Row H)} {x : Node H}

noncomputable def block (h : ℕ) (r : Row H) : Node H :=
  (r.1, cyl h r.2)

theorem block_mem (h : ℕ) (r : Row H) : r ∈ rows (block h r) :=
  mem_rows.mpr ⟨rfl, mem_cyl_self _ _⟩

theorem block_card {h : ℕ} (hh : h ≤ H) (r : Row H) :
    (rows (block h r)).card = 2^(H-h) := by
  rw [rows_card]
  exact cyl_card hh _

theorem mid_block {h : ℕ} (ha : A ≤ h) (hb : h + A ≤ H) (r : Row H) :
    Valid (block h r) ∧ Mid A (block h r) :=
  ⟨⟨h, by omega, r.2, rfl⟩, ⟨h, ha, hb, r.2, rfl⟩⟩

theorem request (A : ℕ) (U Y : Finset (Row H)) {r : Row H} (hr : r ∈ W) :
    Allowed A W U Y (block H r) := by
  have htip : Tip (block H r) := by
    refine ⟨r.2, ?_⟩
    change cyl H r.2 = {r.2}
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_cyl_self _ _))
    rw [cyl_card le_rfl, Nat.sub_self, pow_zero, card_singleton]
  refine ⟨⟨H, le_rfl, r.2, rfl⟩, Or.inr htip, ?_⟩
  have hpos : 0 < (rows (block H r) ∩ W).card :=
    card_pos.mpr ⟨r, mem_inter.mpr ⟨block_mem _ _, hr⟩⟩
  rw [block_card le_rfl, Nat.sub_self, pow_zero]
  omega

/- The size hypothesis rules out depth A. Moving up one step then
   doubles the size, which the rows of the original node in U can cover. -/
theorem parent (W Y : Finset (Row H)) (hu : U.card < 2^(H-A)) (hm : Mid A x)
    (hx : rows x ⊆ U) :
    ∃ z, Allowed A W U Y z ∧ rows x ⊆ rows z ∧ (rows x).card < (rows z).card := by
  obtain ⟨h, ha, hb, p, hp⟩ := hm
  have hc : (rows x).card = 2^(H-h) := by
    rw [rows_card, hp, cyl_card (show h ≤ H by omega)]
  have hlt : A < h := by
    apply lt_of_le_of_ne ha
    intro he
    rw [he, ← hc] at hu
    exact (not_lt_of_ge (card_le_card hx)) hu
  let z := block (h-1) (x.1,p)
  have hsub : rows x ⊆ rows z := by
    intro r hr
    obtain ⟨he, hr'⟩ := mem_rows.mp hr
    rw [hp] at hr'
    exact mem_rows.mpr
      ⟨he, cyl_sub (show h-1 ≤ h by omega) (mem_cyl_self (h-1) p) hr'⟩
  have hcard : (rows z).card = 2 * (rows x).card := by
    unfold z
    rw [block_card (show h-1 ≤ H by omega), hc,
      show H-(h-1) = H-h+1 by omega, pow_succ, mul_comm]
  have hpos : 0 < (rows x).card := by rw [hc]; positivity
  obtain ⟨hv, hm'⟩ := mid_block (show A ≤ h-1 by omega)
    (show h-1 + A ≤ H by omega) (x.1,p)
  refine ⟨z, ⟨hv, Or.inl hm', ?_⟩, hsub, by omega⟩
  have hcost := card_le_card (subset_inter hsub hx)
  omega

/- A row in Y pays for its whole block at depth H-A. -/
theorem extend_tip (A : ℕ) (W U : Finset (Row H)) (ha : 0 < A) (hb : 2*A ≤ H)
    (ht : Tip x) (hi : ¬ Disjoint (rows x) Y) :
    ∃ z, Allowed A W U Y z ∧ rows x ⊆ rows z ∧ (rows x).card < (rows z).card := by
  obtain ⟨r, hr, hy⟩ := not_disjoint_iff.mp hi
  have hc : (rows x).card = 1 := by
    obtain ⟨p,hp⟩ := ht
    rw [rows_card, hp, card_singleton]
  have he : rows x = {r} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hr)
    rw [hc, card_singleton]
  let z := block (H-A) r
  have hcard : (rows z).card = 2^A := by
    unfold z
    rw [block_card (Nat.sub_le H A), show H-(H-A) = A by omega]
  have hrz : r ∈ rows z := block_mem _ _
  obtain ⟨hv, hm⟩ := mid_block (show A ≤ H-A by omega)
    (show H-A + A ≤ H by omega) r
  refine ⟨z, ⟨hv, Or.inl hm, ?_⟩, ?_, ?_⟩
  · have hy' : 1 ≤ (rows z ∩ Y).card :=
      card_pos.mpr ⟨r, mem_inter.mpr ⟨hrz, hy⟩⟩
    have hy'' := Nat.mul_le_mul_left (2^A) hy'
    rw [mul_one] at hy''
    exact hcard.le.trans (hy''.trans (Nat.le_add_left _ _))
  · rw [he]
    exact singleton_subset_iff.mpr hrz
  · rw [hc, hcard]
    exact lt_of_lt_of_le (show 1 < (2:ℕ)^1 by norm_num)
      (Nat.pow_le_pow_right (by decide) ha)

end Promotion

open Promotion

theorem hasPromotion : HasPromotion := by
  intro H A ha hb W U Y hu
  obtain ⟨S, ok, hd, cover, mx⟩ := choose_nodes A W U Y
  refine ⟨S, fun x hx => ⟨(ok x hx).1, (ok x hx).2.1⟩, hd, ?_,
    volume ok hd, ?_, ?_⟩
  · intro r hr
    exact cover _ (request A U Y hr) (block_mem H r)
  · intro x hx y hm hy hsub
    obtain ⟨z, hz, hyz, hlt⟩ := parent W Y hu hm hy
    exact (not_lt_of_ge (mx x hx z hz (hsub.trans hyz)))
      (lt_of_le_of_lt (card_le_card hsub) hlt)
  · intro x hx ht
    by_contra hi
    obtain ⟨z, hz, hsub, hlt⟩ := extend_tip A W U ha hb ht hi
    exact (not_lt_of_ge (mx x hx z hz hsub)) hlt

end E611

end

section

open Finset

namespace E611
open Promotion

theorem hasExtra : HasExtra := by
  intro H A ha hb W U Y hu
  obtain ⟨S, ok, hd, cover, mx⟩ := choose_nodes A W U Y
  refine ⟨S, fun x hx => ⟨(ok x hx).1, (ok x hx).2.1⟩, hd, ?_,
    volume ok hd, ?_, ?_, ?_⟩
  · intro r hr
    exact cover _ (request A U Y hr) (block_mem H r)
  · intro x hx y hm hy hsub
    obtain ⟨z, hz, hyz, hlt⟩ := parent W Y hu hm hy
    exact (not_lt_of_ge (mx x hx z hz (hsub.trans hyz)))
      (lt_of_le_of_lt (card_le_card hsub) hlt)
  · intro x hx ht
    by_contra hi
    obtain ⟨z, hz, hsub, hlt⟩ := extend_tip A W U ha hb ht hi
    exact (not_lt_of_ge (mx x hx z hz hsub)) hlt
  · intro x hx y hm hy hsub
    refine mx x hx y ⟨?_, Or.inl hm, ?_⟩ hsub
    · obtain ⟨h, _, hb', u, he⟩ := hm
      exact ⟨h, by omega, u, he⟩
    · rw [inter_eq_left.mpr hy]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end E611

end
