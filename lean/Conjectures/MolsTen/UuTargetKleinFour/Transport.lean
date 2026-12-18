import Conjectures.MolsTen.UuTargetKleinFour.Strong

namespace KTen.Transport

structure Change where
  j : Mark
  π : Equiv.Perm Ax
  σ : Ax → Equiv.Perm Un

variable (T : Change)

def turn (j : Mark) (p : Place) : Place := Nat.repeat spin j.val p

theorem turn_back : ∀ j : Mark, ∀ p : Place, turn (0-j) (turn j p) = p := by decide
theorem turn_forth : ∀ j : Mark, ∀ p : Place, turn j (turn (0-j) p) = p := by decide

theorem turn_inj (j : Mark) : Function.Injective (turn j) := by
  intro p q h
  exact (turn_back j p).symm.trans ((congrArg (turn (0-j)) h).trans (turn_back j q))

set_option maxHeartbeats 1200000 in
theorem turn_sep : ∀ (j : Mark) (p q : Place),
    row (turn j p) ≠ row (turn j q) → column (turn j p) ≠ column (turn j q) →
    row p ≠ row q ∧ column p ≠ column q := by decide

set_option maxHeartbeats 1200000 in
theorem turn_line : ∀ (j h : Mark) (b : Bool) (p : Place),
    onLine h b p → onLine (h+j) b (turn j p) := by
  unfold onLine
  decide

def far (f : FMap) : FMap := fun a p => T.σ a (f (T.π a) (turn T.j p))

theorem legal {f : FMap} (hf : Legal f) : Legal (far T f) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a u
    rw [← hf.1 (T.π a) ((T.σ a).symm u)]
    apply Finset.card_bij (fun p _ => turn T.j p)
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (T.σ a).injective
        (h.trans ((T.σ a).apply_symm_apply u).symm)⟩
    · intro p _ q _ hpq
      exact turn_inj T.j hpq
    · intro p hp
      refine ⟨turn (0-T.j) p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, turn_forth T.j p⟩
      unfold far
      rw [turn_forth, (Finset.mem_filter.mp hp).2, Equiv.apply_symm_apply]
  · intro a p q hpq h
    have sep := hf.2.1 (T.π a) _ _ (fun he => hpq (turn_inj T.j he)) ((T.σ a).injective h)
    exact turn_sep T.j p q sep.1 sep.2
  · intro a b hab p q he
    have he₁ := (T.σ a).injective (congrArg Prod.fst he)
    have he₂ := (T.σ b).injective (congrArg Prod.snd he)
    apply turn_inj T.j
    apply hf.2.2 (T.π a) (T.π b) (fun h => hab (T.π.injective h))
    exact Prod.ext he₁ he₂

theorem add_sub : ∀ j k : Mark, j+k-k=j := by decide
theorem sub_add : ∀ j k : Mark, j-k+k=j := by decide
theorem swap_two : ∀ j h : Mark, h+j+2 = h+2+j := by decide
theorem shade_add : ∀ (j h : Mark) (d : Fin 2), shade (h+j) d = shade h d + j := by decide

theorem partner_pair : ∀ (j h : Mark),
    (partner h+j = partner (h+j) ∧ partner h+2+j = partner (h+j)+2) ∨
    (partner h+j = partner (h+j)+2 ∧ partner h+2+j = partner (h+j)) := by decide

theorem add_inj (j : Mark) : Function.Injective (fun h : Mark => h+j) := by
  intro a b h
  exact (add_sub a j).symm.trans ((congrArg (fun x : Mark => x-j) h).trans (add_sub b j))

theorem sub_inj (j : Mark) : Function.Injective (fun h : Mark => h-j) := by
  intro a b h
  exact (sub_add a j).symm.trans ((congrArg (fun x : Mark => x+j) h).trans (sub_add b j))

theorem n1 : ∀ a : Ax, a+1 ≠ a := by decide
theorem n2 : ∀ a : Ax, a+2 ≠ a := by decide
theorem n21 : ∀ a : Ax, a+2 ≠ a+1 := by decide
theorem twice : ∀ a : Ax, a+1+1 = a+2 := by decide
theorem others : ∀ a b : Ax, b ≠ a → b = a+1 ∨ b = a+2 := by decide
theorem orders : ∀ a b i : Ax, a ≠ b → i ≠ a → i ≠ b →
    (b = a+1 ∧ i = a+2) ∨ (a = b+1 ∧ i = b+2) := by decide

def view (a : Ax) (e : Edge) (i : Ax) : Un := if i = a+1 then e.1 else e.2
theorem view_one (a : Ax) (e : Edge) : view a e (a+1) = e.1 := ite_eq_left rfl
theorem view_two (a : Ax) (e : Edge) : view a e (a+2) = e.2 := ite_eq_right (n21 a)

def push (a : Ax) (e : Edge) : Edge :=
  (T.σ (a+1) (view (T.π a) e (T.π (a+1))), T.σ (a+2) (view (T.π a) e (T.π (a+2))))

theorem view_push (a i : Ax) (hi : i ≠ a) (e : Edge) :
    view a (push T a e) i = T.σ i (view (T.π a) e (T.π i)) := by
  rcases others a i hi with rfl | rfl
  · rw [view_one]; rfl
  · rw [view_two]; rfl

theorem view_ext {a : Ax} {e g : Edge}
    (h : ∀ i, i ≠ a → view a e i = view a g i) : e = g := by
  apply Prod.ext
  · simpa only [view_one] using h (a+1) (n1 a)
  · simpa only [view_two] using h (a+2) (n2 a)

theorem push_inj (a : Ax) : Function.Injective (push T a) := by
  intro e g h
  apply view_ext (a := T.π a)
  intro i hi
  obtain ⟨k, rfl⟩ := T.π.surjective i
  have hk : k ≠ a := fun he => hi (congrArg T.π he)
  apply (T.σ k).injective
  rw [← view_push T a k hk, ← view_push T a k hk, h]


noncomputable def edge (a : Ax) : Equiv.Perm Edge :=
  Equiv.ofBijective (push T a) ⟨push_inj T a, Finite.surjective_of_injective (push_inj T a)⟩

theorem view_edge (a i : Ax) (hi : i ≠ a) (e : Edge) :
    view a (edge T a e) i = T.σ i (view (T.π a) e (T.π i)) :=
  view_push T a i hi e

theorem view_pair (x : Ax → Un) (a i : Ax) (hi : i ≠ a) :
    view a (x (a+1),x (a+2)) i = x i := by
  rcases others a i hi with rfl | rfl
  · exact view_one _ _
  · exact view_two _ _

theorem edge_far (f : FMap) (a : Ax) (p : Place) :
    edge T a (f (T.π a+1) (turn T.j p), f (T.π a+2) (turn T.j p)) =
    (far T f (a+1) p, far T f (a+2) p) := by
  apply view_ext (a := a)
  intro i hi
  rw [view_edge T a i hi,
    view_pair (fun b => f b (turn T.j p)) (T.π a) (T.π i) (T.π.injective.ne hi),
    view_pair (fun b => far T f b p) a i hi]
  rfl

theorem shared (a : Ax) (e g : Edge)
    (h : (edge T a e).1 = (edge T a g).1 ∨ (edge T a e).2 = (edge T a g).2) :
    e.1 = g.1 ∨ e.2 = g.2 := by
  have h' : ∃ i, i ≠ a ∧ view a (edge T a e) i = view a (edge T a g) i := by
    rcases h with h | h
    · exact ⟨a+1,n1 a, by rw [view_one,view_one,h]⟩
    · exact ⟨a+2,n2 a, by rw [view_two,view_two,h]⟩
  obtain ⟨i,hi,he⟩ := h'
  rw [view_edge T a i hi,view_edge T a i hi] at he
  have hv := (T.σ i).injective he
  rcases others _ _ (T.π.injective.ne hi) with h1 | h2
  · left; simpa only [h1,view_one] using hv
  · right; simpa only [h2,view_two] using hv

theorem sep_view {δ : Type} {x : Ax → δ → Edge}
    (h : ∀ a d j, (x a d).2 ≠ (x (a+1) j).1)
    (a b i : Ax) (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b) (d j : δ) :
    view a (x a d) i ≠ view b (x b j) i := by
  rcases orders a b i hab hia hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [view_two, ← twice a, view_one]
    exact h a d j
  · rw [view_two, ← twice b, view_one]
    exact Ne.symm (h b j d)

theorem edge_apart {δ : Type} (x : Ax → δ → Edge)
    (h : ∀ a d j, (x a d).2 ≠ (x (a+1) j).1) (a : Ax) (d j : δ) :
    (edge T a (x (T.π a) d)).2 ≠ (edge T (a+1) (x (T.π (a+1)) j)).1 := by
  rw [← view_two a, ← view_one (a+1), twice,
    view_edge T a _ (n2 a), view_edge T (a+1) _ (n21 a)]
  apply (T.σ (a+2)).injective.ne
  exact sep_view h _ _ _ (T.π.injective.ne (n1 a).symm)
    (T.π.injective.ne (n2 a)) (T.π.injective.ne (n21 a)) d j

theorem fresh_both {f : FMap} {a : Ax} {h : Mark} {b : Bool} {e : Edge}
    (hl : Fresh f (T.π a+1) (h+T.j) b e.1)
    (hr : Fresh f (T.π a+2) (h+T.j) b e.2) :
    Fresh (far T f) (a+1) h b (edge T a e).1 ∧
    Fresh (far T f) (a+2) h b (edge T a e).2 := by
  have all : ∀ i, i ≠ a → Fresh (far T f) i h b (view a (edge T a e) i) := by
    intro i hi p hp
    rw [view_edge T a i hi]
    apply (T.σ i).injective.ne
    have hh := turn_line T.j h b p hp
    rcases others _ _ (T.π.injective.ne hi) with h1 | h2
    · rw [h1,view_one]; exact hl _ hh
    · rw [h2,view_two]; exact hr _ hh
  exact ⟨by simpa only [view_one] using all _ (n1 a), by simpa only [view_two] using all _ (n2 a)⟩


def dye (j : Mark) (x : Nat) : Nat :=
  if hx : x < 4 then ((⟨x,hx⟩ : Mark) - j).val else 4

theorem dye_small (j s : Mark) : dye j s.val = (s-j).val := by
  rw [dye,dite_eq_left s.isLt]

theorem dye_lt (j : Mark) (x : Nat) (h : dye j x < 4) : x < 4 := by
  by_cases hx : x < 4
  · exact hx
  · rw [dye,dite_eq_right hx] at h
    omega

theorem dye_bound (j : Mark) (x : Nat) : dye j x ≤ 4 := by
  unfold dye
  split
  · exact Nat.le_of_lt (Fin.isLt _)
  · exact Nat.le_refl _

theorem dye_last (j : Mark) (x : Nat) (hx : x ≤ 4) : dye j x = 4 ↔ x = 4 := by
  constructor
  · by_cases h : x < 4
    · intro h'
      rw [dye,dite_eq_left h] at h'
      have hlt := ((⟨x,h⟩ : Mark) - j).isLt
      omega
    · omega
  · intro h
    subst x
    rw [dye,dite_eq_right (by decide : ¬ 4 < 4)]

theorem dye_eq (j : Mark) (x y : Nat) (h : dye j x < 4) (he : dye j x = dye j y) :
    x = y := by
  have hx := dye_lt j x h
  have hy := dye_lt j y (he ▸ h)
  rw [dye,dite_eq_left hx,dye,dite_eq_left hy] at he
  exact congrArg Fin.val (sub_inj j (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (Fin.ext he))

noncomputable def top (t : TMap) : TMap :=
  fun a h => edge T a (t (T.π a) (h+T.j))

noncomputable def mid (m : MMap) : MMap :=
  fun a h d => edge T a (m (T.π a) (h+T.j) d)

noncomputable def color (c : ColMap) : ColMap :=
  fun a e => dye T.j (c (T.π a) ((edge T a).symm e))

theorem color_edge (c : ColMap) (a : Ax) (e : Edge) :
    color T c a (edge T a e) = dye T.j (c (T.π a) e) := by
  rw [color,Equiv.symm_apply_apply]

theorem paint {f : FMap} {t : TMap} {c : ColMap} (H : Paint f t c) :
    Paint (far T f) (top T t) (color T c) := by
  constructor
  · intro a e
    exact dye_bound _ _
  · intro a e
    obtain ⟨e,rfl⟩ := (edge T a).surjective e
    rw [color_edge,dye_last _ _ (H.bound _ _),H.missing]
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨turn (0-T.j) p, ?_⟩
      rw [← edge_far,turn_forth]
    · rintro ⟨p,hp⟩
      rw [← edge_far] at hp
      exact ⟨turn T.j p,(edge T a).injective hp⟩
  · intro a e g he hg hp
    obtain ⟨e,rfl⟩ := (edge T a).surjective e
    obtain ⟨g,rfl⟩ := (edge T a).surjective g
    rw [color_edge] at he
    rw [color_edge,color_edge] at hg
    exact congrArg (edge T a) (H.proper _ _ _ (dye_lt _ _ he)
      (dye_eq _ _ _ he hg) (shared T a e g hp))
  · intro a h
    rw [top,color_edge,H.tint,dye_small,add_sub]
  · intro a h
    exact (fresh_both T (a := a) (h := h) (e := t (T.π a) (h+T.j))
      (H.left _ _) (H.right _ _)).1
  · intro a h
    exact (fresh_both T (a := a) (h := h) (e := t (T.π a) (h+T.j))
      (H.left _ _) (H.right _ _)).2
  · intro a h
    exact edge_apart T (fun b (_ : Unit) => t b (h+T.j)) (fun b _ _ => H.apart b _) a () ()


theorem middle {f : FMap} {t : TMap} {c : ColMap} {m : MMap} (H : Middle f t c m) :
    Middle (far T f) (top T t) (color T c) (mid T m) := by
  constructor
  · intro a h d
    rw [mid,color_edge,H.tint,shade_add,dye_small,add_sub]
  · intro a h d
    exact (fresh_both T (a := a) (h := h) (e := m (T.π a) (h+T.j) d)
      (H.left _ _ _) (H.right _ _ _)).1
  · intro a h d
    exact (fresh_both T (a := a) (h := h) (e := m (T.π a) (h+T.j) d)
      (H.left _ _ _) (H.right _ _ _)).2
  · intro a h he
    rcases shared T a (m (T.π a) (h+T.j) 0) (m (T.π a) (h+T.j) 1) (Or.inl he) with he | he
    · exact H.leftNe _ _ he
    · exact H.rightNe _ _ he
  · intro a h he
    rcases shared T a (m (T.π a) (h+T.j) 0) (m (T.π a) (h+T.j) 1) (Or.inr he) with he | he
    · exact H.leftNe _ _ he
    · exact H.rightNe _ _ he
  · intro a h d j
    exact edge_apart T (fun b => m b (h+T.j)) (fun b => H.apart b _) a d j
  · intro a hd ke he
    have hh : (hd.1+T.j, hd.2) = (ke.1+T.j,ke.2) :=
      H.inject (T.π a) ((edge T a).injective he)
    exact Prod.ext (add_inj T.j (Prod.mk.inj hh).1) (Prod.mk.inj hh).2
  · intro a h d k he
    exact H.disj (T.π a) (h+T.j) d (k+T.j) ((edge T a).injective he)


def name (a : Ax) (l : Lab) : Lab :=
  if h : l.val < 4 then small ((⟨l.val,h⟩ : Mark) - T.j)
  else big (T.σ a (⟨l.val-4, by omega⟩ : Un))

theorem name_small (a : Ax) (s : Mark) :
    name T a (small s) = small (s-T.j) := by
  rw [name,dite_eq_left (show (small s).val < 4 from s.isLt)]
  rfl

theorem name_big (a : Ax) (u : Un) :
    name T a (big u) = big (T.σ a u) := by
  have h : ¬ (big u).val < 4 := by unfold big; dsimp; omega
  rw [name,dite_eq_right h]
  have hu : (⟨(big u).val - 4, by unfold big; dsimp; omega⟩ : Un) = u := by
    apply Fin.ext
    unfold big
    dsimp
    omega
  rw [hu]

theorem name_onto (a : Ax) : Function.Surjective (name T a) := by
  intro l
  by_cases hl : l.val < 4
  · let s : Mark := ⟨l.val,hl⟩
    refine ⟨small (s+T.j), ?_⟩
    rw [name_small,add_sub]
    rfl
  · let u : Un := ⟨l.val-4, by omega⟩
    refine ⟨big ((T.σ a).symm u), ?_⟩
    rw [name_big,Equiv.apply_symm_apply]
    apply Fin.ext
    change 4+(l.val-4)=l.val
    omega

def move (v : Triple) : Triple := fun i => name T i (v (T.π i))

theorem arm_view (a i : Ax) (hi : i ≠ a) (s : Mark) (e : Edge) :
    arm a s e i = big (view a e i) := by
  unfold arm view
  rw [ite_eq_right hi]
  split <;> rfl

theorem move_arm (a : Ax) (s : Mark) (e : Edge) :
    move T (arm (T.π a) s e) = arm a (s-T.j) (edge T a e) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [move,arm,name_small]
  · rw [move,arm_view _ _ (T.π.injective.ne hi),name_big,
      arm_view _ _ hi,view_edge T a i hi]

theorem move_used {t : TMap} {m : MMap} {a : Ax} {e : Edge}
    (H : Used (top T t) (mid T m) a (edge T a e)) : Used t m (T.π a) e := by
  rcases H with ⟨h,hh⟩ | ⟨h,d,hh⟩
  · exact Or.inl ⟨h+T.j, (edge T a).injective hh⟩
  · exact Or.inr ⟨h+T.j,d, (edge T a).injective hh⟩

theorem move_core {t : TMap} {c : ColMap} {m : MMap} {v : Triple}
    (H : Core t c m v) : Core (top T t) (color T c) (mid T m) (move T v) := by
  obtain ⟨a,s,e,hc,hu,rfl⟩ := H
  obtain ⟨a,rfl⟩ := T.π.surjective a
  refine ⟨a, s-T.j, edge T a e, ?_, fun h => hu (move_used T h), move_arm T a s e⟩
  rw [color_edge,hc,dye_small]

theorem move_top (t : TMap) (h : Mark) (u : Ax) :
    move T (topArm t (h+T.j) u) = topArm (top T t) h (T.π.symm u) := by
  obtain ⟨u,rfl⟩ := T.π.surjective u
  rw [Equiv.symm_apply_apply,topArm,move_arm T u,add_sub]
  rfl

def move_slot (p : Ax × Fin 2) := (T.π.symm p.1,p.2)

theorem move_mid (m : MMap) (h : Mark) (p : Ax × Fin 2) :
    move T (midArm m (h+T.j) p) = midArm (mid T m) h (move_slot T p) := by
  obtain ⟨a,d⟩ := p
  obtain ⟨a,rfl⟩ := T.π.surjective a
  dsimp only [midArm,move_slot]
  rw [Equiv.symm_apply_apply,move_arm T a,shade_add,add_sub]
  rfl


theorem move_pair (m : MMap) (h : Mark) (p q : Ax × Fin 2) :
    ∃ p' q' : Ax × Fin 2, ∀ (a : Ax) (l : Lab),
      (l = midArm m (partner (h+T.j)) p (T.π a) ∨
       l = midArm m (partner (h+T.j)+2) q (T.π a)) →
      name T a l = midArm (mid T m) (partner h) p' a ∨
      name T a l = midArm (mid T m) (partner h+2) q' a := by
  rcases partner_pair T.j h with ⟨hp,hq⟩ | ⟨hq,hp⟩
  · refine ⟨move_slot T p,move_slot T q,?_⟩
    intro a l hl
    rw [← move_mid,← move_mid,hp,hq]
    exact hl.imp (congrArg (name T a)) (congrArg (name T a))
  · refine ⟨move_slot T q,move_slot T p,?_⟩
    intro a l hl
    rw [← move_mid,← move_mid,hp,hq]
    exact hl.symm.imp (congrArg (name T a)) (congrArg (name T a))

theorem low {t : TMap} {c : ColMap} {m : MMap} (H : StrongLow t c m) :
    Low (top T t) (color T c) (mid T m) := by
  intro h s hne
  obtain ⟨v,u,p,q,r,hs,hv,ha,hc,hl⟩ :=
    H (h+T.j) (s+T.j) (T.π 0) ((add_inj T.j).ne hne)
  obtain ⟨p',q',hpq⟩ := move_pair T m h p q
  refine ⟨fun a => v (T.π a)-T.j,T.π.symm u,p',q',fun z => move T (r z),
    ?_, ?_, ?_, fun z => move_core T (hc z), ?_⟩
  · change v (T.π 0) - T.j = s
    rw [hs,add_sub]
  · intro a b he
    exact T.π.injective (hv (sub_inj T.j he))
  · intro a he
    apply ha (T.π a)
    rw [← he,sub_add]
  · intro a l
    obtain ⟨x,rfl⟩ := name_onto T a l
    rcases hl (T.π a) x with h₁ | h₂ | h₃ | h₄ | ⟨z,h₅⟩
    · left
      rw [h₁,name_small]
    · right; left
      rw [← move_top,← swap_two]
      exact congrArg (name T a) h₂
    · right; right
      exact (hpq a x (Or.inl h₃)).imp id Or.inl
    · right; right
      exact (hpq a x (Or.inr h₄)).imp id Or.inl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z,congrArg (name T a) h₅⟩)))

end KTen.Transport

namespace KTen

theorem transport (f g : FMap) (hf : Legal f) (he : Equivalent f g) (h : Strong f) :
    Legal g ∧ Works g := by
  obtain ⟨j,π,σ,hg⟩ := he
  let T : Transport.Change := ⟨j,π,σ⟩
  have hg' : g = Transport.far T f := funext fun a => funext (hg a)
  rw [hg']
  obtain ⟨t,c,m,hp,hm,hl⟩ := h
  exact ⟨Transport.legal T hf, Transport.top T t, Transport.color T c, Transport.mid T m,
    Transport.paint T hp, Transport.middle T hm, Transport.low T hl⟩

end KTen

