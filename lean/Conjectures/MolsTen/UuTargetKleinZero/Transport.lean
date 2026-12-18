import Conjectures.MolsTen.UuTargetKleinZero.Model
import Conjectures.MolsTen.UuTargetKleinFour.Transport
import Conjectures.MolsTen.UuTargetKleinZero.Table

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero
open KTen

namespace Transport0

abbrev Move := Fin 8
def invD : Move → Move := ![0,3,2,1,4,7,6,5]
def turn (b : Move) : Place → Place :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![4, 0, 10, 8, 5, 1, 11, 9, 6, 2, 7, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2, 11, 10, 9, 8],
    ![1, 5, 9, 11, 0, 4, 8, 10, 3, 7, 2, 6],
    ![0, 1, 3, 2, 4, 5, 7, 6, 10, 11, 8, 9],
    ![4, 0, 8, 10, 5, 1, 9, 11, 7, 3, 6, 2],
    ![5, 4, 6, 7, 1, 0, 2, 3, 9, 8, 11, 10],
    ![1, 5, 11, 9, 0, 4, 10, 8, 2, 6, 3, 7]] b
def perm (b : Move) : Equiv.Perm Ax :=
  if Table.swapAt b.val then Equiv.swap (1 : Ax) 2 else Equiv.refl Ax

structure Change0 where
  b : Move
  rev : Bool
  σ : Ax → Equiv.Perm Un

def Change0.π (T : Change0) := perm T.b

variable (T : Change0)

theorem turn_back : ∀ (b : Move) (p : Place), turn (invD b) (turn b p) = p := by decide
theorem turn_forth : ∀ (b : Move) (p : Place), turn b (turn (invD b) p) = p := by decide
theorem turn_inj (b : Move) : Function.Injective (turn b) :=
  (show Function.LeftInverse (turn (invD b)) (turn b) from turn_back b).injective

set_option maxHeartbeats 8000000 in
theorem turn_sep : ∀ (b : Move) (p q : Place),
    row (turn b p) ≠ row (turn b q) → column (turn b p) ≠ column (turn b q) →
    row p ≠ row q ∧ column p ≠ column q := by decide +kernel

def shiftTop (b : Move) (h : Mark) : Mark := h + Fin.ofNat 4 b.val
def shiftMid (b : Move) (h : Mark) : Mark :=
  shiftTop b h + if b.val < 4 then 0 else 2
def shiftDir (r : Bool) (a : Ax) (d : Fin 2) : Fin 2 :=
  if a = 0 ∧ r then d + 1 else d
def shiftColor (b : Move) (r : Bool) (a : Ax) (s : Mark) : Mark :=
  if a = 0 then
    if s.val < 2 then (if b.val % 2 = 0 then s else ![1,0,2,3] s)
    else if r then ![0,1,3,2] s else s
  else s - Fin.ofNat 4 b.val

theorem shiftDir_idem : ∀ r a d, shiftDir r a (shiftDir r a d) = d := by decide
theorem shiftTop_inj (b : Move) : Function.Injective (shiftTop b) :=
  (show Function.LeftInverse (shiftTop (invD b)) (shiftTop b) from by revert b; decide).injective
theorem shiftMid_inj (b : Move) : Function.Injective (shiftMid b) :=
  (show Function.LeftInverse (shiftMid (invD b)) (shiftMid b) from by revert b; decide).injective
theorem shiftDir_inj (r : Bool) (a : Ax) : Function.Injective (shiftDir r a) :=
  (show Function.LeftInverse (shiftDir r a) (shiftDir r a) from shiftDir_idem r a).injective
theorem color_inj (b : Move) (r : Bool) (a : Ax) : Function.Injective (shiftColor b r a) :=
  (show Function.LeftInverse (shiftColor (invD b) r a) (shiftColor b r a)
    from by revert b r a; decide +kernel).injective
theorem color_forth : ∀ b r a s, shiftColor b r a (shiftColor (invD b) r a s) = s := by decide +kernel

theorem turn_line_top : ∀ (b : Move) (h : Mark) (p : Place),
    onLine h false p → onLine (shiftTop b h) false (turn b p) := by
  unfold onLine
  decide +kernel

theorem turn_line_mid : ∀ (b : Move) (h : Mark) (p : Place),
    onLine h true p → onLine (shiftMid b h) true (turn b p) := by
  unfold onLine
  decide +kernel

theorem cap_shift : ∀ b r a h,
    shiftColor b r a (cap (perm b a) (shiftTop b h)) = cap a h := by decide +kernel
theorem shade_shift : ∀ b r a h d,
    shiftColor b r a (shade0 (perm b a) (shiftMid b h) (shiftDir r a d)) =
      shade0 a h d := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem pin_shift : ∀ b r old, ∃ new : Bool, ∀ h z, ∃ z', ∀ a,
    shiftColor b r a (pin old (shiftTop b h) z' (perm b a)) = pin new h z a := by decide +kernel

theorem swap_two3 : ∀ (b : Move) (h : Mark),
    shiftTop b h + 2 = shiftTop b (h + 2) := by decide

theorem partner_shift : ∀ (b : Move) (h : Mark),
    (partner (shiftTop b h) = shiftMid b (partner h) ∧
     partner (shiftTop b h) + 2 = shiftMid b (partner h + 2)) ∨
    (partner (shiftTop b h) = shiftMid b (partner h + 2) ∧
     partner (shiftTop b h) + 2 = shiftMid b (partner h)) := by decide

def toChange : KTen.Transport.Change := ⟨0, T.π, T.σ⟩

def far (f : FMap) : FMap := fun a p => T.σ a (f (T.π a) (turn T.b p))

theorem legal {f : FMap} (hf : Legal f) : Legal (far T f) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a u
    rw [← hf.1 (T.π a) ((T.σ a).symm u)]
    apply Finset.card_bij (fun p _ => turn T.b p)
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (T.σ a).injective
        (h.trans ((T.σ a).apply_symm_apply u).symm)⟩
    · intro p _ q _ hpq
      exact turn_inj T.b hpq
    · intro p hp
      refine ⟨turn (invD T.b) p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, turn_forth T.b p⟩
      unfold far
      rw [turn_forth, (Finset.mem_filter.mp hp).2, Equiv.apply_symm_apply]
  · intro a p q hpq h
    have sep := hf.2.1 (T.π a) _ _ (fun he => hpq (turn_inj T.b he)) ((T.σ a).injective h)
    exact turn_sep T.b p q sep.1 sep.2
  · intro a b hab p q he
    have he₁ := (T.σ a).injective (congrArg Prod.fst he)
    have he₂ := (T.σ b).injective (congrArg Prod.snd he)
    apply turn_inj T.b
    apply hf.2.2 (T.π a) (T.π b) (fun h => hab (T.π.injective h))
    exact Prod.ext he₁ he₂

noncomputable def edge (a : Ax) : Equiv.Perm Edge :=
  KTen.Transport.edge (toChange T) a

theorem view_edge (a i : Ax) (hi : i ≠ a) (e : Edge) :
    KTen.Transport.view a (edge T a e) i = T.σ i (KTen.Transport.view (T.π a) e (T.π i)) :=
  KTen.Transport.view_edge (toChange T) a i hi e

theorem edge_far (f : FMap) (a : Ax) (p : Place) :
    edge T a (f (T.π a+1) (turn T.b p), f (T.π a+2) (turn T.b p)) =
    (far T f (a+1) p, far T f (a+2) p) := by
  apply KTen.Transport.view_ext (a := a)
  intro i hi
  rw [view_edge T a i hi,
    KTen.Transport.view_pair (fun b => f b (turn T.b p)) (T.π a) (T.π i) (T.π.injective.ne hi),
    KTen.Transport.view_pair (fun b => far T f b p) a i hi]
  rfl

theorem shared (a : Ax) (e g : Edge)
    (h : (edge T a e).1 = (edge T a g).1 ∨ (edge T a e).2 = (edge T a g).2) :
    e.1 = g.1 ∨ e.2 = g.2 :=
  KTen.Transport.shared (toChange T) a e g h

theorem edge_apart {δ : Type} (x : Ax → δ → Edge)
    (h : ∀ a d j, (x a d).2 ≠ (x (a+1) j).1) (a : Ax) (d j : δ) :
    (edge T a (x (T.π a) d)).2 ≠ (edge T (a+1) (x (T.π (a+1)) j)).1 :=
  KTen.Transport.edge_apart (toChange T) x h a d j

theorem fresh_top {f : FMap} {a : Ax} {h : Mark} {e : Edge}
    (hl : Fresh f (T.π a+1) (shiftTop T.b h) false e.1)
    (hr : Fresh f (T.π a+2) (shiftTop T.b h) false e.2) :
    Fresh (far T f) (a+1) h false (edge T a e).1 ∧
    Fresh (far T f) (a+2) h false (edge T a e).2 := by
  have all : ∀ i, i ≠ a → Fresh (far T f) i h false (KTen.Transport.view a (edge T a e) i) := by
    intro i hi p hp
    rw [view_edge T a i hi]
    apply (T.σ i).injective.ne
    have hh := turn_line_top T.b h p hp
    rcases KTen.Transport.others _ _ (T.π.injective.ne hi) with h1 | h2
    · rw [h1, KTen.Transport.view_one]; exact hl _ hh
    · rw [h2, KTen.Transport.view_two]; exact hr _ hh
  exact ⟨by simpa only [KTen.Transport.view_one] using all _ (KTen.Transport.n1 a),
         by simpa only [KTen.Transport.view_two] using all _ (KTen.Transport.n2 a)⟩

theorem fresh_mid {f : FMap} {a : Ax} {h : Mark} {e : Edge}
    (hl : Fresh f (T.π a+1) (shiftMid T.b h) true e.1)
    (hr : Fresh f (T.π a+2) (shiftMid T.b h) true e.2) :
    Fresh (far T f) (a+1) h true (edge T a e).1 ∧
    Fresh (far T f) (a+2) h true (edge T a e).2 := by
  have all : ∀ i, i ≠ a → Fresh (far T f) i h true (KTen.Transport.view a (edge T a e) i) := by
    intro i hi p hp
    rw [view_edge T a i hi]
    apply (T.σ i).injective.ne
    have hh := turn_line_mid T.b h p hp
    rcases KTen.Transport.others _ _ (T.π.injective.ne hi) with h1 | h2
    · rw [h1, KTen.Transport.view_one]; exact hl _ hh
    · rw [h2, KTen.Transport.view_two]; exact hr _ hh
  exact ⟨by simpa only [KTen.Transport.view_one] using all _ (KTen.Transport.n1 a),
         by simpa only [KTen.Transport.view_two] using all _ (KTen.Transport.n2 a)⟩

def dye (b : Move) (r : Bool) (a : Ax) (x : Nat) : Nat :=
  if hx : x < 4 then (shiftColor b r a ⟨x, hx⟩).val else 4

theorem dye_small (b : Move) (r : Bool) (a : Ax) (s : Mark) : dye b r a s.val = (shiftColor b r a s).val := by
  rw [dye, dite_eq_left s.isLt]

theorem dye_lt (b : Move) (r : Bool) (a : Ax) (x : Nat) (h : dye b r a x < 4) : x < 4 := by
  by_cases hx : x < 4
  · exact hx
  · rw [dye, dite_eq_right hx] at h; omega

theorem dye_bound (b : Move) (r : Bool) (a : Ax) (x : Nat) : dye b r a x ≤ 4 := by
  unfold dye; split
  · exact Nat.le_of_lt (Fin.isLt _)
  · exact Nat.le_refl _

theorem dye_last (b : Move) (r : Bool) (a : Ax) (x : Nat) (hx : x ≤ 4) : dye b r a x = 4 ↔ x = 4 := by
  constructor
  · by_cases h : x < 4
    · intro h'
      rw [dye, dite_eq_left h] at h'
      have hlt := (shiftColor b r a ⟨x, h⟩).isLt
      omega
    · omega
  · intro h; subst x; rw [dye, dite_eq_right (by decide : ¬ 4 < 4)]

theorem dye_eq (b : Move) (r : Bool) (a : Ax) (x y : Nat) (h : dye b r a x < 4) (he : dye b r a x = dye b r a y) :
    x = y := by
  have hx := dye_lt b r a x h
  have hy := dye_lt b r a y (he ▸ h)
  rw [dye, dite_eq_left hx, dye, dite_eq_left hy] at he
  exact congrArg Fin.val (color_inj b r a (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Fin.ext he))

noncomputable def top (t : TMap) : TMap :=
  fun a h => edge T a (t (T.π a) (shiftTop T.b h))

noncomputable def mid (m : MMap) : MMap :=
  fun a h d => edge T a (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a d))

noncomputable def color (c : ColMap) : ColMap :=
  fun a e => dye T.b T.rev a (c (T.π a) ((edge T a).symm e))

theorem color_edge (c : ColMap) (a : Ax) (e : Edge) :
    color T c a (edge T a e) = dye T.b T.rev a (c (T.π a) e) := by
  rw [color, Equiv.symm_apply_apply]

theorem paint {f : FMap} {t : TMap} {c : ColMap} (H : Paint0 f t c) :
    Paint0 (far T f) (top T t) (color T c) := by
  constructor
  · intro a e; exact dye_bound _ _ _ _
  · intro a e
    obtain ⟨e, rfl⟩ := (edge T a).surjective e
    rw [color_edge, dye_last _ _ _ _ (H.bound _ _), H.missing]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨turn (invD T.b) p, ?_⟩
      rw [← edge_far, turn_forth]
    · rintro ⟨p, hp⟩
      rw [← edge_far] at hp
      exact ⟨turn T.b p, (edge T a).injective hp⟩
  · intro a e g he hg hp
    obtain ⟨e, rfl⟩ := (edge T a).surjective e
    obtain ⟨g, rfl⟩ := (edge T a).surjective g
    rw [color_edge] at he
    rw [color_edge, color_edge] at hg
    exact congrArg (edge T a) (H.proper _ _ _ (dye_lt _ _ _ _ he)
      (dye_eq _ _ _ _ _ he hg) (shared T a e g hp))
  · intro a h
    rw [top, color_edge, H.tint, dye_small, Change0.π, cap_shift]
  · intro a h
    exact (fresh_top T (a := a) (h := h) (e := t (T.π a) (shiftTop T.b h))
      (H.left _ _) (H.right _ _)).1
  · intro a h
    exact (fresh_top T (a := a) (h := h) (e := t (T.π a) (shiftTop T.b h))
      (H.left _ _) (H.right _ _)).2
  · intro a h
    exact edge_apart T (fun b (_ : Unit) => t b (shiftTop T.b h)) (fun b _ _ => H.apart b _) a () ()

  · intro a h k he
    exact shiftTop_inj T.b (H.inject (T.π a) ((edge T a).injective he))

theorem middle {f : FMap} {t : TMap} {c : ColMap} {m : MMap} (H : Middle0 f t c m) :
    Middle0 (far T f) (top T t) (color T c) (mid T m) := by
  constructor
  · intro a h d
    rw [mid, color_edge, H.tint, dye_small, Change0.π, shade_shift]
  · intro a h d
    exact (fresh_mid T (a := a) (h := h) (e := m (T.π a) (shiftMid T.b h) (shiftDir T.rev a d))
      (H.left _ _ _) (H.right _ _ _)).1
  · intro a h d
    exact (fresh_mid T (a := a) (h := h) (e := m (T.π a) (shiftMid T.b h) (shiftDir T.rev a d))
      (H.left _ _ _) (H.right _ _ _)).2
  · intro a h he
    have hne_l : (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 0)).1 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 1)).1 := by
      unfold shiftDir; split
      · exact (H.leftNe _ _).symm
      · exact H.leftNe _ _
    have hne_r : (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 0)).2 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 1)).2 := by
      unfold shiftDir; split
      · exact (H.rightNe _ _).symm
      · exact H.rightNe _ _
    rcases shared T a _ _ (Or.inl he) with he' | he'
    · exact hne_l he'
    · exact hne_r he'
  · intro a h he
    have hne_l : (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 0)).1 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 1)).1 := by
      unfold shiftDir; split
      · exact (H.leftNe _ _).symm
      · exact H.leftNe _ _
    have hne_r : (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 0)).2 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.rev a 1)).2 := by
      unfold shiftDir; split
      · exact (H.rightNe _ _).symm
      · exact H.rightNe _ _
    rcases shared T a _ _ (Or.inr he) with he' | he'
    · exact hne_l he'
    · exact hne_r he'
  · intro a h d j
    exact edge_apart T (fun b x => m b (shiftMid T.b h) x)
      (fun b x y => H.apart b _ _ _) a (shiftDir T.rev a d) (shiftDir T.rev (a+1) j)
  · intro a hd ke he
    have hh : (shiftMid T.b hd.1, shiftDir T.rev a hd.2) = (shiftMid T.b ke.1, shiftDir T.rev a ke.2) :=
      H.inject (T.π a) ((edge T a).injective he)
    exact Prod.ext (shiftMid_inj T.b (Prod.mk.inj hh).1) (shiftDir_inj T.rev a (Prod.mk.inj hh).2)
  · intro a h d k he
    exact H.disj (T.π a) (shiftMid T.b h) (shiftDir T.rev a d) (shiftTop T.b k) ((edge T a).injective he)

def name (a : Ax) (l : Lab) : Lab :=
  if h : l.val < 4 then small (shiftColor T.b T.rev a ⟨l.val, h⟩)
  else big (T.σ a ⟨l.val - 4, by omega⟩)

theorem name_small (a : Ax) (s : Mark) :
    name T a (small s) = small (shiftColor T.b T.rev a s) := by
  rw [name, dite_eq_left (show (small s).val < 4 from s.isLt)]
  rfl

theorem name_big (a : Ax) (u : Un) :
    name T a (big u) = big (T.σ a u) := by
  have h : ¬ (big u).val < 4 := by unfold big; dsimp; omega
  rw [name, dite_eq_right h]
  have hu : (⟨(big u).val - 4, by unfold big; dsimp; omega⟩ : Un) = u := by
    apply Fin.ext; unfold big; dsimp; omega
  rw [hu]

theorem name_onto (a : Ax) : Function.Surjective (name T a) := by
  intro l
  by_cases hl : l.val < 4
  · let s : Mark := ⟨l.val, hl⟩
    refine ⟨small (shiftColor (invD T.b) T.rev a s), ?_⟩
    rw [name_small, color_forth]; rfl
  · let u : Un := ⟨l.val - 4, by omega⟩
    refine ⟨big ((T.σ a).symm u), ?_⟩
    rw [name_big, Equiv.apply_symm_apply]
    apply Fin.ext; change 4 + (l.val - 4) = l.val; omega

def move (v : Triple) : Triple := fun i => name T i (v (T.π i))

theorem move_arm (a : Ax) (s : Mark) (e : Edge) :
    move T (arm (T.π a) s e) = arm a (shiftColor T.b T.rev a s) (edge T a e) := by
  funext i
  by_cases hi : i = a
  · subst i; simp [move, arm, name_small]
  · rw [move, KTen.Transport.arm_view _ _ (T.π.injective.ne hi), name_big,
      KTen.Transport.arm_view _ _ hi, view_edge T a i hi]

theorem move_used {t : TMap} {m : MMap} {a : Ax} {e : Edge}
    (H : Used (top T t) (mid T m) a (edge T a e)) : Used t m (T.π a) e := by
  rcases H with ⟨h, hh⟩ | ⟨h, d, hh⟩
  · exact Or.inl ⟨shiftTop T.b h, (edge T a).injective hh⟩
  · exact Or.inr ⟨shiftMid T.b h, shiftDir T.rev a d, (edge T a).injective hh⟩

theorem move_core {t : TMap} {c : ColMap} {m : MMap} {v : Triple}
    (H : Core t c m v) : Core (top T t) (color T c) (mid T m) (move T v) := by
  obtain ⟨a, s, e, hc, hu, rfl⟩ := H
  obtain ⟨a, rfl⟩ := T.π.surjective a
  refine ⟨a, shiftColor T.b T.rev a s, edge T a e, ?_, fun h => hu (move_used T h), move_arm T a s e⟩
  rw [color_edge, hc, dye_small]

theorem move_top (t : TMap) (h : Mark) (u : Ax) :
    move T (topArm0 t (shiftTop T.b h) u) = topArm0 (top T t) h (T.π.symm u) := by
  obtain ⟨u, rfl⟩ := T.π.surjective u
  rw [Equiv.symm_apply_apply, topArm0, move_arm T u, Change0.π, cap_shift]
  rfl

def move_slot (p : Ax × Fin 2) : Ax × Fin 2 := (T.π.symm p.1, shiftDir T.rev (T.π.symm p.1) p.2)

theorem move_mid (m : MMap) (h : Mark) (p : Ax × Fin 2) :
    move T (midArm0 m (shiftMid T.b h) p) = midArm0 (mid T m) h (move_slot T p) := by
  obtain ⟨a, d⟩ := p
  obtain ⟨a, rfl⟩ := T.π.surjective a
  dsimp only [midArm0, move_slot]
  rw [Equiv.symm_apply_apply, move_arm T a]
  unfold mid
  have hs := shade_shift T.b T.rev a h (shiftDir T.rev a d)
  rw [shiftDir_idem] at hs
  rw [shiftDir_idem, Change0.π, hs]

theorem move_pair (m : MMap) (h : Mark) (p q : Ax × Fin 2) :
    ∃ p' q' : Ax × Fin 2, ∀ (a : Ax) (l : Lab),
      (l = midArm0 m (partner (shiftTop T.b h)) p (T.π a) ∨
       l = midArm0 m (partner (shiftTop T.b h) + 2) q (T.π a)) →
      name T a l = midArm0 (mid T m) (partner h) p' a ∨
      name T a l = midArm0 (mid T m) (partner h + 2) q' a := by
  rcases partner_shift T.b h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨move_slot T p, move_slot T q, ?_⟩
    intro a l hl
    rw [hq, hp] at hl
    have e1 := congrFun (move_mid T m (partner h) p) a
    have e2 := congrFun (move_mid T m (partner h + 2) q) a
    rw [← e1, ← e2]
    exact hl.imp (congrArg (name T a)) (congrArg (name T a))
  · refine ⟨move_slot T q, move_slot T p, ?_⟩
    intro a l hl
    rw [hq, hp] at hl
    have e1 := congrFun (move_mid T m (partner h + 2) p) a
    have e2 := congrFun (move_mid T m (partner h) q) a
    rw [← e2, ← e1]
    exact hl.symm.imp (congrArg (name T a)) (congrArg (name T a))

theorem low {t : TMap} {c : ColMap} {m : MMap} (H : Low0 t c m) :
    Low0 (top T t) (color T c) (mid T m) := by
  obtain ⟨old,H⟩ := H
  obtain ⟨new,Hn⟩ := pin_shift T.b T.rev old
  refine ⟨new, ?_⟩
  intro h z
  obtain ⟨z',hz⟩ := Hn h z
  obtain ⟨u,p,q,r,hc,hl⟩ := H (shiftTop T.b h) z'
  obtain ⟨p', q', hpq⟩ := move_pair T m h p q
  refine ⟨T.π.symm u, p', q', fun z => move T (r z), fun z => move_core T (hc z), ?_⟩
  · intro a l
    obtain ⟨l₀, rfl⟩ := name_onto T a l
    rcases hl (T.π a) l₀ with h0 | h1 | h2 | h3 | ⟨z, hz⟩
    · left; rw [h0, name_small, Change0.π, hz]
    · right; left
      rw [h1, swap_two3]
      exact congrFun (move_top T t (h + 2) u) a
    · right; right
      rcases hpq a l₀ (Or.inl h2) with hm | hm
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
    · right; right
      rcases hpq a l₀ (Or.inr h3) with hm | hm
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
    · right; right; right; right
      exact ⟨z, congrArg (name T a) hz⟩

theorem transport {f : FMap} (hf : Legal f) (hw : Works0 f) :
    Legal (far T f) ∧ Works0 (far T f) := by
  obtain ⟨t,c,m,hp,hm,hl⟩ := hw
  exact ⟨legal T hf, top T t, color T c, mid T m, paint T hp, middle T hm, low T hl⟩

def flipChange : Change0 := ⟨0, true, fun _ => Equiv.refl _⟩

theorem flip_edge (a : Ax) (e : Edge) : edge flipChange a e = e := by
  apply KTen.Transport.view_ext (a := a)
  intro i hi
  rw [view_edge _ _ _ hi]
  rfl

theorem flip_far (f : FMap) : far flipChange f = f := by
  have aux : ∀ p, turn 0 p = p := by decide
  funext a p
  change f a (turn 0 p) = _
  rw [aux]

theorem flip_top (t : TMap) : top flipChange t = t := by
  have aux : ∀ h, shiftTop 0 h = h := by decide
  funext a h
  rw [top, flip_edge]
  change t a (shiftTop 0 h) = _
  rw [aux]

theorem reflip {f : FMap} {t : TMap} {c : ColMap} {m : MMap}
    (hp : Paint0 f t c) (hm : Middle0 f t c m) (hl : Low0 t c m) :
    ∃ c' m', Paint0 f t c' ∧ Middle0 f t c' m' ∧ Low0 t c' m' ∧
      (∀ e, c 0 e = 2 → c' 0 e = 3) ∧ (∀ e, c 0 e = 3 → c' 0 e = 2) := by
  refine ⟨color flipChange c, mid flipChange m, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [flip_top, flip_far] using paint flipChange hp
  · simpa only [flip_top, flip_far] using middle flipChange hm
  · simpa only [flip_top] using low flipChange hl
  · intro e he
    have h := color_edge flipChange c 0 e
    rw [flip_edge] at h
    rw [h, show flipChange.π 0 = 0 from rfl, he]
    rfl
  · intro e he
    have h := color_edge flipChange c 0 e
    rw [flip_edge] at h
    rw [h, show flipChange.π 0 = 0 from rfl, he]
    rfl

end Transport0
end KZero
