import Conjectures.MolsTen.UuTargetKleinThree.Model
import Conjectures.MolsTen.UuTargetKleinFour.Transport

namespace KThree
open KTen

namespace Transport3

structure Change3 where
  b : Bool
  π : Equiv.Perm Ax
  σ : Ax → Equiv.Perm Un

variable (T : Change3)

theorem turn3_idem : ∀ (b : Bool) (p : Place), turn3 b (turn3 b p) = p := by decide

theorem turn3_inj (b : Bool) : Function.Injective (turn3 b) := by
  intro p q h
  exact (turn3_idem b p).symm.trans ((congrArg (turn3 b) h).trans (turn3_idem b q))

set_option maxHeartbeats 1200000 in
theorem turn3_sep : ∀ (b : Bool) (p q : Place),
    row (turn3 b p) ≠ row (turn3 b q) → column (turn3 b p) ≠ column (turn3 b q) →
    row p ≠ row q ∧ column p ≠ column q := by decide

def shiftTop (b : Bool) (h : Mark) : Mark := if b then h + 2 else h
def shiftMid (b : Bool) (h : Mark) : Mark :=
  if b then (if h.val % 2 = 0 then h + 2 else h) else h
def shiftDir (b : Bool) (d : Fin 2) : Fin 2 := if b then d + 1 else d

theorem shiftTop_idem : ∀ (b : Bool) (h : Mark), shiftTop b (shiftTop b h) = h := by decide
theorem shiftMid_idem : ∀ (b : Bool) (h : Mark), shiftMid b (shiftMid b h) = h := by decide
theorem shiftDir_idem : ∀ (b : Bool) (d : Fin 2), shiftDir b (shiftDir b d) = d := by decide

theorem shiftTop_inj (b : Bool) : Function.Injective (shiftTop b) := by
  intro x y h
  exact (shiftTop_idem b x).symm.trans ((congrArg (shiftTop b) h).trans (shiftTop_idem b y))

theorem shiftMid_inj (b : Bool) : Function.Injective (shiftMid b) := by
  intro x y h
  exact (shiftMid_idem b x).symm.trans ((congrArg (shiftMid b) h).trans (shiftMid_idem b y))

theorem shiftDir_inj (b : Bool) : Function.Injective (shiftDir b) := by
  intro x y h
  exact (shiftDir_idem b x).symm.trans ((congrArg (shiftDir b) h).trans (shiftDir_idem b y))

theorem turn3_line_top : ∀ (b : Bool) (h : Mark) (p : Place),
    onLine h false p → onLine (shiftTop b h) false (turn3 b p) := by
  unfold onLine
  decide

theorem turn3_line_mid : ∀ (b : Bool) (h : Mark) (p : Place),
    onLine h true p → onLine (shiftMid b h) true (turn3 b p) := by
  unfold onLine
  decide

theorem shade3_shift : ∀ (b : Bool) (h : Mark) (d : Fin 2),
    shiftTop b (shade3 (shiftMid b h) (shiftDir b d)) = shade3 h d := by decide

theorem swap_two3 : ∀ (b : Bool) (h : Mark),
    shiftTop b h + 2 = shiftTop b (h + 2) := by decide

theorem partner_shift : ∀ (b : Bool) (h : Mark),
    (partner (shiftTop b h) = shiftMid b (partner h) ∧
     partner (shiftTop b h) + 2 = shiftMid b (partner h + 2)) ∨
    (partner (shiftTop b h) = shiftMid b (partner h + 2) ∧
     partner (shiftTop b h) + 2 = shiftMid b (partner h)) := by decide

def toChange : KTen.Transport.Change := ⟨0, T.π, T.σ⟩

def far (f : FMap) : FMap := fun a p => T.σ a (f (T.π a) (turn3 T.b p))

theorem legal {f : FMap} (hf : Legal f) : Legal (far T f) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a u
    rw [← hf.1 (T.π a) ((T.σ a).symm u)]
    apply Finset.card_bij (fun p _ => turn3 T.b p)
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (T.σ a).injective
        (h.trans ((T.σ a).apply_symm_apply u).symm)⟩
    · intro p _ q _ hpq
      exact turn3_inj T.b hpq
    · intro p hp
      refine ⟨turn3 T.b p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, turn3_idem T.b p⟩
      unfold far
      rw [turn3_idem, (Finset.mem_filter.mp hp).2, Equiv.apply_symm_apply]
  · intro a p q hpq h
    have sep := hf.2.1 (T.π a) _ _ (fun he => hpq (turn3_inj T.b he)) ((T.σ a).injective h)
    exact turn3_sep T.b p q sep.1 sep.2
  · intro a b hab p q he
    have he₁ := (T.σ a).injective (congrArg Prod.fst he)
    have he₂ := (T.σ b).injective (congrArg Prod.snd he)
    apply turn3_inj T.b
    apply hf.2.2 (T.π a) (T.π b) (fun h => hab (T.π.injective h))
    exact Prod.ext he₁ he₂

noncomputable def edge (a : Ax) : Equiv.Perm Edge :=
  KTen.Transport.edge (toChange T) a

theorem view_edge (a i : Ax) (hi : i ≠ a) (e : Edge) :
    KTen.Transport.view a (edge T a e) i = T.σ i (KTen.Transport.view (T.π a) e (T.π i)) :=
  KTen.Transport.view_edge (toChange T) a i hi e

theorem edge_far (f : FMap) (a : Ax) (p : Place) :
    edge T a (f (T.π a+1) (turn3 T.b p), f (T.π a+2) (turn3 T.b p)) =
    (far T f (a+1) p, far T f (a+2) p) := by
  apply KTen.Transport.view_ext (a := a)
  intro i hi
  rw [view_edge T a i hi,
    KTen.Transport.view_pair (fun b => f b (turn3 T.b p)) (T.π a) (T.π i) (T.π.injective.ne hi),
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
    have hh := turn3_line_top T.b h p hp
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
    have hh := turn3_line_mid T.b h p hp
    rcases KTen.Transport.others _ _ (T.π.injective.ne hi) with h1 | h2
    · rw [h1, KTen.Transport.view_one]; exact hl _ hh
    · rw [h2, KTen.Transport.view_two]; exact hr _ hh
  exact ⟨by simpa only [KTen.Transport.view_one] using all _ (KTen.Transport.n1 a),
         by simpa only [KTen.Transport.view_two] using all _ (KTen.Transport.n2 a)⟩

def dye3 (b : Bool) (x : Nat) : Nat :=
  if hx : x < 4 then (shiftTop b ⟨x, hx⟩).val else 4

theorem dye3_small (b : Bool) (s : Mark) : dye3 b s.val = (shiftTop b s).val := by
  rw [dye3, dite_eq_left s.isLt]

theorem dye3_lt (b : Bool) (x : Nat) (h : dye3 b x < 4) : x < 4 := by
  by_cases hx : x < 4
  · exact hx
  · rw [dye3, dite_eq_right hx] at h; omega

theorem dye3_bound (b : Bool) (x : Nat) : dye3 b x ≤ 4 := by
  unfold dye3; split
  · exact Nat.le_of_lt (Fin.isLt _)
  · exact Nat.le_refl _

theorem dye3_last (b : Bool) (x : Nat) (hx : x ≤ 4) : dye3 b x = 4 ↔ x = 4 := by
  constructor
  · by_cases h : x < 4
    · intro h'
      rw [dye3, dite_eq_left h] at h'
      have hlt := (shiftTop b ⟨x, h⟩).isLt
      omega
    · omega
  · intro h; subst x; rw [dye3, dite_eq_right (by decide : ¬ 4 < 4)]

theorem dye3_eq (b : Bool) (x y : Nat) (h : dye3 b x < 4) (he : dye3 b x = dye3 b y) :
    x = y := by
  have hx := dye3_lt b x h
  have hy := dye3_lt b y (he ▸ h)
  rw [dye3, dite_eq_left hx, dye3, dite_eq_left hy] at he
  exact congrArg Fin.val (shiftTop_inj b (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Fin.ext he))

noncomputable def top (t : TMap) : TMap :=
  fun a h => edge T a (t (T.π a) (shiftTop T.b h))

noncomputable def mid (m : MMap) : MMap :=
  fun a h d => edge T a (m (T.π a) (shiftMid T.b h) (shiftDir T.b d))

noncomputable def color (c : ColMap) : ColMap :=
  fun a e => dye3 T.b (c (T.π a) ((edge T a).symm e))

theorem color_edge (c : ColMap) (a : Ax) (e : Edge) :
    color T c a (edge T a e) = dye3 T.b (c (T.π a) e) := by
  rw [color, Equiv.symm_apply_apply]

theorem paint {f : FMap} {t : TMap} {c : ColMap} (H : Paint f t c) :
    Paint (far T f) (top T t) (color T c) := by
  constructor
  · intro a e; exact dye3_bound _ _
  · intro a e
    obtain ⟨e, rfl⟩ := (edge T a).surjective e
    rw [color_edge, dye3_last _ _ (H.bound _ _), H.missing]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨turn3 T.b p, ?_⟩
      rw [← edge_far, turn3_idem]
    · rintro ⟨p, hp⟩
      rw [← edge_far] at hp
      exact ⟨turn3 T.b p, (edge T a).injective hp⟩
  · intro a e g he hg hp
    obtain ⟨e, rfl⟩ := (edge T a).surjective e
    obtain ⟨g, rfl⟩ := (edge T a).surjective g
    rw [color_edge] at he
    rw [color_edge, color_edge] at hg
    exact congrArg (edge T a) (H.proper _ _ _ (dye3_lt _ _ he)
      (dye3_eq _ _ _ he hg) (shared T a e g hp))
  · intro a h
    rw [top, color_edge, H.tint, dye3_small, shiftTop_idem]
  · intro a h
    exact (fresh_top T (a := a) (h := h) (e := t (T.π a) (shiftTop T.b h))
      (H.left _ _) (H.right _ _)).1
  · intro a h
    exact (fresh_top T (a := a) (h := h) (e := t (T.π a) (shiftTop T.b h))
      (H.left _ _) (H.right _ _)).2
  · intro a h
    exact edge_apart T (fun b (_ : Unit) => t b (shiftTop T.b h)) (fun b _ _ => H.apart b _) a () ()

theorem middle {f : FMap} {t : TMap} {c : ColMap} {m : MMap} (H : Middle3 f t c m) :
    Middle3 (far T f) (top T t) (color T c) (mid T m) := by
  constructor
  · intro a h d
    rw [mid, color_edge, H.tint, dye3_small, shade3_shift]
  · intro a h d
    exact (fresh_mid T (a := a) (h := h) (e := m (T.π a) (shiftMid T.b h) (shiftDir T.b d))
      (H.left _ _ _) (H.right _ _ _)).1
  · intro a h d
    exact (fresh_mid T (a := a) (h := h) (e := m (T.π a) (shiftMid T.b h) (shiftDir T.b d))
      (H.left _ _ _) (H.right _ _ _)).2
  · intro a h he
    have hne : shiftDir T.b 0 ≠ shiftDir T.b 1 := (shiftDir_inj T.b).ne (by decide)
    have hne_l : (m (T.π a) (shiftMid T.b h) (shiftDir T.b 0)).1 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.b 1)).1 := by
      cases T.b <;> simp only [shiftDir]
      · exact H.leftNe _ _
      · exact (H.leftNe _ _).symm
    have hne_r : (m (T.π a) (shiftMid T.b h) (shiftDir T.b 0)).2 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.b 1)).2 := by
      cases T.b <;> simp only [shiftDir]
      · exact H.rightNe _ _
      · exact (H.rightNe _ _).symm
    rcases shared T a _ _ (Or.inl he) with he' | he'
    · exact hne_l he'
    · exact hne_r he'
  · intro a h he
    have hne_l : (m (T.π a) (shiftMid T.b h) (shiftDir T.b 0)).1 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.b 1)).1 := by
      cases T.b <;> simp only [shiftDir]
      · exact H.leftNe _ _
      · exact (H.leftNe _ _).symm
    have hne_r : (m (T.π a) (shiftMid T.b h) (shiftDir T.b 0)).2 ≠
        (m (T.π a) (shiftMid T.b h) (shiftDir T.b 1)).2 := by
      cases T.b <;> simp only [shiftDir]
      · exact H.rightNe _ _
      · exact (H.rightNe _ _).symm
    rcases shared T a _ _ (Or.inr he) with he' | he'
    · exact hne_l he'
    · exact hne_r he'
  · intro a h d j
    exact edge_apart T (fun b x => m b (shiftMid T.b h) (shiftDir T.b x))
      (fun b x y => H.apart b _ _ _) a d j
  · intro a hd ke he
    have hh : (shiftMid T.b hd.1, shiftDir T.b hd.2) = (shiftMid T.b ke.1, shiftDir T.b ke.2) :=
      H.inject (T.π a) ((edge T a).injective he)
    exact Prod.ext (shiftMid_inj T.b (Prod.mk.inj hh).1) (shiftDir_inj T.b (Prod.mk.inj hh).2)
  · intro a h d k he
    exact H.disj (T.π a) (shiftMid T.b h) (shiftDir T.b d) (shiftTop T.b k) ((edge T a).injective he)

def name (a : Ax) (l : Lab) : Lab :=
  if h : l.val < 4 then small (shiftTop T.b ⟨l.val, h⟩)
  else big (T.σ a ⟨l.val - 4, by omega⟩)

theorem name_small (a : Ax) (s : Mark) :
    name T a (small s) = small (shiftTop T.b s) := by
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
    refine ⟨small (shiftTop T.b s), ?_⟩
    rw [name_small, shiftTop_idem]; rfl
  · let u : Un := ⟨l.val - 4, by omega⟩
    refine ⟨big ((T.σ a).symm u), ?_⟩
    rw [name_big, Equiv.apply_symm_apply]
    apply Fin.ext; change 4 + (l.val - 4) = l.val; omega

def move (v : Triple) : Triple := fun i => name T i (v (T.π i))

theorem move_arm (a : Ax) (s : Mark) (e : Edge) :
    move T (arm (T.π a) s e) = arm a (shiftTop T.b s) (edge T a e) := by
  funext i
  by_cases hi : i = a
  · subst i; simp [move, arm, name_small]
  · rw [move, KTen.Transport.arm_view _ _ (T.π.injective.ne hi), name_big,
      KTen.Transport.arm_view _ _ hi, view_edge T a i hi]

theorem move_used {t : TMap} {m : MMap} {a : Ax} {e : Edge}
    (H : Used (top T t) (mid T m) a (edge T a e)) : Used t m (T.π a) e := by
  rcases H with ⟨h, hh⟩ | ⟨h, d, hh⟩
  · exact Or.inl ⟨shiftTop T.b h, (edge T a).injective hh⟩
  · exact Or.inr ⟨shiftMid T.b h, shiftDir T.b d, (edge T a).injective hh⟩

theorem move_core {t : TMap} {c : ColMap} {m : MMap} {v : Triple}
    (H : Core t c m v) : Core (top T t) (color T c) (mid T m) (move T v) := by
  obtain ⟨a, s, e, hc, hu, rfl⟩ := H
  obtain ⟨a, rfl⟩ := T.π.surjective a
  refine ⟨a, shiftTop T.b s, edge T a e, ?_, fun h => hu (move_used T h), move_arm T a s e⟩
  rw [color_edge, hc, dye3_small]

theorem move_top (t : TMap) (h : Mark) (u : Ax) :
    move T (topArm t (shiftTop T.b h) u) = topArm (top T t) h (T.π.symm u) := by
  obtain ⟨u, rfl⟩ := T.π.surjective u
  rw [Equiv.symm_apply_apply, topArm, move_arm T u, shiftTop_idem]
  rfl

def move_slot (p : Ax × Fin 2) : Ax × Fin 2 := (T.π.symm p.1, shiftDir T.b p.2)

theorem move_mid (m : MMap) (h : Mark) (p : Ax × Fin 2) :
    move T (midArm3 m (shiftMid T.b h) p) = midArm3 (mid T m) h (move_slot T p) := by
  obtain ⟨a, d⟩ := p
  obtain ⟨a, rfl⟩ := T.π.surjective a
  dsimp only [midArm3, move_slot]
  rw [Equiv.symm_apply_apply, move_arm T a]
  unfold mid
  have hs := shade3_shift T.b h (shiftDir T.b d)
  rw [shiftDir_idem] at hs
  rw [shiftDir_idem, hs]

theorem move_pair (m : MMap) (h : Mark) (p q : Ax × Fin 2) :
    ∃ p' q' : Ax × Fin 2, ∀ (a : Ax) (l : Lab),
      (l = midArm3 m (partner (shiftTop T.b h)) p (T.π a) ∨
       l = midArm3 m (partner (shiftTop T.b h) + 2) q (T.π a)) →
      name T a l = midArm3 (mid T m) (partner h) p' a ∨
      name T a l = midArm3 (mid T m) (partner h + 2) q' a := by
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

theorem low {t : TMap} {c : ColMap} {m : MMap} (H : StrongLow3 t c m) :
    Low3 (top T t) (color T c) (mid T m) := by
  intro h s hne
  obtain ⟨v, u, p, q, r, hs, hv, ha, hc, hl⟩ :=
    H (shiftTop T.b h) (shiftTop T.b s) (T.π 0) ((shiftTop_inj T.b).ne hne)
  obtain ⟨p', q', hpq⟩ := move_pair T m h p q
  refine ⟨fun a => shiftTop T.b (v (T.π a)), T.π.symm u, p', q', fun z => move T (r z),
    ?_, ?_, ?_, fun z => move_core T (hc z), ?_⟩
  · dsimp only; rw [hs, shiftTop_idem]
  · exact (shiftTop_inj T.b).comp (hv.comp T.π.injective)
  · intro a he
    exact ha (T.π a) ((shiftTop_inj T.b) (he.trans (shiftTop_idem T.b h).symm))
  · intro a l
    obtain ⟨l₀, rfl⟩ := name_onto T a l
    rcases hl (T.π a) l₀ with h0 | h1 | h2 | h3 | ⟨z, hz⟩
    · left; rw [h0, name_small]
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

end Transport3

theorem transport3 (f g : FMap) :
    Legal f → Equivalent3 f g → Strong3 f → Legal g ∧ Works3 g := by
  rintro hf ⟨b, π, σ, hfg⟩ ⟨t, c, m, hp, hm, hl⟩
  let T : Transport3.Change3 := ⟨b, π, σ⟩
  have heq : g = Transport3.far T f := funext fun a => funext fun p => hfg a p
  rw [heq]
  exact ⟨Transport3.legal T hf, Transport3.top T t, Transport3.color T c, Transport3.mid T m,
    Transport3.paint T hp, Transport3.middle T hm, Transport3.low T hl⟩

end KThree
