import Mathlib

private inductive Q where
  | x | m | y | z
open Q

private def edge (p : Prop) (a b : Q) :=
  (p ∧ ((a = x ∧ b = x) ∨ (a = y ∧ b = m) ∨ (a = m ∧ b = z))) ∨
  (¬p ∧ ((a ≠ m ∧ b = m) ∨ (a = m ∧ b ≠ m)))

private def walk (f : ℕ → Prop) : ℕ → ℕ → Q → Q → Prop
  | _, 0, a, b => a = b
  | k, n+1, a, b => ∃ c, edge (f k) a c ∧ walk f (k+1) n c b

private theorem splitW (f : ℕ → Prop) (k m n : ℕ) (a b : Q) :
    walk f k (m+n) a b ↔ ∃ c, walk f k m a c ∧ walk f (k+m) n c b := by
  induction m generalizing k a with
  | zero => simp [walk]
  | succ m ih =>
    rw [Nat.succ_add, show k + m.succ = k+1+m by omega]
    simp only [walk]
    simp only [ih]
    aesop

private theorem sameW {f g : ℕ → Prop} {k l n : ℕ} {a b : Q}
    (h : ∀ t < n, f (k+t) ↔ g (l+t)) (p : walk f k n a b) : walk g l n a b := by
  induction n generalizing k l a with
  | zero => exact p
  | succ n ih =>
    rw [walk] at p ⊢
    obtain ⟨c,u,v⟩ := p
    refine ⟨c, ?_, ih (fun t ht => ?_) v⟩
    · exact (propext (show f k ↔ g l from h 0 (by omega))) ▸ u
    · simpa only [Nat.add_assoc, Nat.add_comm 1 t] using h (t+1) (by omega)

private def board (d : ℕ) (A : Finset ℕ) (k : ℕ) := k % d ∈ A

private def good (d : ℕ) (A : Finset ℕ) := ∃ a, walk (board d A) 0 d a a

private theorem rotateW {d k : ℕ} {A : Finset ℕ} (hk : k < d) :
    good d A ↔ ∃ a, walk (board d A) k d a a := by
  have per (a b : Q) : walk (board d A) d k a b ↔ walk (board d A) 0 k a b := by
    constructor <;> apply sameW <;> intro t ht <;> simp [board, Nat.add_mod_left]
  have u := splitW (board d A) 0 k (d-k)
  have v := splitW (board d A) k (d-k) k
  simp only [Nat.zero_add, Nat.add_sub_of_le hk.le, Nat.sub_add_cancel hk.le, per] at u v
  unfold good
  simp only [u, v]
  exact ⟨fun ⟨a,b,p,q⟩ => ⟨b,a,q,p⟩, fun ⟨a,b,p,q⟩ => ⟨b,a,q,p⟩⟩

private theorem emptyEven {f : ℕ → Prop} {k n : ℕ} {a b : Q}
    (p : walk f k n a b) (h : ∀ t < n, ¬ f (k+t)) (he : n % 2 = 0) :
    a = m ↔ b = m := by
  suffices aux : ∀ l i u, walk f i (2*l) u b → (∀ t < 2*l, ¬ f (i+t)) →
      (u = m ↔ b = m) by
    rw [show n = 2*(n/2) by omega] at p h
    exact aux _ _ _ p h
  intro l
  induction l with
  | zero => simp [walk]
  | succ l ih =>
    intro i u w e
    rw [Nat.mul_succ, walk] at w
    obtain ⟨v,r,w⟩ := w
    rw [walk] at w
    obtain ⟨q,s,w⟩ := w
    have g := ih _ _ w (by intro t ht; rw [show i+1+1+t = i+(2+t) by omega]; exact e _ (by omega))
    have e0 : ¬ f i := e 0 (by omega)
    have e1 := e 1 (by omega)
    unfold edge at r s
    grind

private theorem fullW {f : ℕ → Prop} {k n : ℕ}
    (h : ∀ t < n, f (k+t)) : walk f k n x x := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [walk]
    refine ⟨x, Or.inl ⟨h 0 (by omega), Or.inl ⟨rfl,rfl⟩⟩, ih ?_⟩
    intro t ht
    rw [Nat.add_assoc]
    exact h _ (by omega)

private theorem triple {f g : ℕ → Prop} {k : ℕ} {a b : Q}
    (p : walk f k 3 a b) (mid : f (k+1)) (gm : ¬g (k+1))
    (h : (f k ∧ ¬f (k+2) ∧ ¬g k ∧ g (k+2)) ∨
         (¬f k ∧ f (k+2) ∧ g k ∧ ¬g (k+2))) :
    walk g k 3 a b ∧ ¬ (b = m ↔ a = m) := by
  simp only [walk, Nat.add_assoc, Nat.reduceAdd] at p ⊢
  obtain ⟨u,r,v,s,w,t,rfl⟩ := p
  unfold edge at r s t ⊢
  rcases h with h|h
  · have aux : a ≠ m ∧ w = m := by grind
    refine ⟨⟨m, ?_, y, ?_, w, ?_, rfl⟩, ?_⟩ <;> grind
  · have aux : w ≠ m ∧ a = m := by grind
    refine ⟨⟨z, ?_, m, ?_, w, ?_, rfl⟩, ?_⟩ <;> grind

private theorem advance {d k : ℕ} {f g : ℕ → Prop} (hd : 9 ≤ d) (odd : Odd d)
    (mid : f (k+1)) (gm : ¬g (k+1))
    (h : (f k ∧ ¬f (k+2) ∧ ¬g k ∧ g (k+2)) ∨
         (¬f k ∧ f (k+2) ∧ g k ∧ ¬g (k+2)))
    (tail : ∀ t < d-3, f (k+3+t) ↔ g (k+3+t))
    (start : (∀ t < d-3, f (k+3+t)) ∨ ∃ a, walk f k d a a) :
    (∃ a, walk g k d a a) ∧ ∃ t < d-3, g (k+3+t) := by
  have sp (u : ℕ → Prop) (a : Q) : walk u k d a a ↔
      ∃ b, walk u k 3 a b ∧ walk u (k+3) (d-3) b a := by
    simpa only [Nat.add_sub_of_le (show 3 ≤ d by omega)] using splitW u k 3 (d-3) a a
  rcases start with full | ⟨a,p⟩
  · have e : ∀ t < d-3, g (k+3+t) := fun t ht => (tail t ht).mp (full t ht)
    refine ⟨⟨x, (sp g x).mpr ⟨x, ?_, fullW e⟩⟩, 0, by omega, e 0 (by omega)⟩
    simp only [walk, Nat.add_assoc, Nat.reduceAdd]
    unfold edge
    rcases h with h|h
    · refine ⟨m, ?_, x, ?_, x, ?_, rfl⟩ <;> grind
    · refine ⟨x, ?_, m, ?_, x, ?_, rfl⟩ <;> grind
  · obtain ⟨b,r,s⟩ := (sp f a).mp p
    obtain ⟨v,w⟩ := triple r mid gm h
    have q := sameW tail s
    refine ⟨⟨a, (sp g a).mpr ⟨b,v,q⟩⟩, ?_⟩
    by_contra! no
    obtain ⟨l,hl⟩ := odd
    exact w (emptyEven q no (by omega))

private theorem move {d i j z hole : ℕ} {A : Finset ℕ}
    (hd : 9 ≤ d) (odd : Odd d) (hi : i < d) (hz : z < d)
    (dir : (j = (i+1) % d ∧ z = (i+2) % d) ∨
           (j = (z+1) % d ∧ i = (z+2) % d))
    (ai : i ∈ A) (aj : j ∈ A) (az : z ∉ A)
    (start : A = (Finset.range d).erase hole ∨ good d A) :
    let B := insert z ((A.erase i).erase j)
    good d B ∧ ∀ a : ℕ, B ≠ {a} := by
  intro B
  obtain ⟨k,hk,hj,ends⟩ : ∃ k < d, j = (k+1) % d ∧
      ((i = k % d ∧ z = (k+2) % d) ∨ (z = k % d ∧ i = (k+2) % d)) := by
    rcases dir with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨i,hi,u,Or.inl ⟨(Nat.mod_eq_of_lt hi).symm,v⟩⟩
    · exact ⟨z,hz,u,Or.inr ⟨(Nat.mod_eq_of_lt hz).symm,v⟩⟩
  have out (t : ℕ) (ht : t < d-3) :
      (k+3+t) % d ≠ i ∧ (k+3+t) % d ≠ j ∧ (k+3+t) % d ≠ z := by
    have aux (u : ℕ) (hu : u < 3) : (k+3+t) % d ≠ (k+u) % d := by
      rw [Nat.add_assoc]
      intro eq
      have e : (3+t) % d = u % d := Nat.ModEq.add_left_cancel' k eq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega
    have a : (k+3+t) % d ≠ k % d := aux 0 (by omega)
    have b := aux 1 (by omega)
    have c := aux 2 (by omega)
    grind
  have tail : ∀ t < d-3, board d A (k+3+t) ↔ board d B (k+3+t) := by
    intro t ht
    obtain ⟨a,b,c⟩ := out t ht
    simp [board,B,a,b,c]
  have init : (∀ t < d-3, board d A (k+3+t)) ∨ ∃ a, walk (board d A) k d a a := by
    rcases start with rfl|p
    · left
      intro t ht
      have eq : z = hole := by
        by_contra ne
        exact az (Finset.mem_erase.mpr ⟨ne,Finset.mem_range.mpr hz⟩)
      rw [← eq]
      exact Finset.mem_erase.mpr ⟨(out t ht).2.2,Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    · exact Or.inr ((rotateW hk).mp p)
  have mj : board d A (k+1) := by unfold board; rwa [← hj]
  have mb : ¬ board d B (k+1) := by
    unfold board B
    rw [← hj]
    simp [show j ≠ z by grind]
  have p := advance hd odd mj mb (by
    simp only [board,B,Finset.mem_insert,Finset.mem_erase]
    grind) tail init
  obtain ⟨t,ht,h⟩ := p.2
  refine ⟨(rotateW hk).mpr p.1, ?_⟩
  intro a e
  have zz : z ∈ B := Finset.mem_insert_self _ _
  unfold board at h
  rw [e, Finset.mem_singleton] at h zz
  exact (out t ht).2.2 (h.trans zz.symm)


theorem Conjectures.Goldbach.Gs03OddSingleVacancy : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      9 ≤ d → Odd d → ∀ i ∈ I, F (I.erase i) = ∅) := by

  classical
  intro d _ I J F hd odd hole hh
  have back (a : ℕ) (ha : a < d) : ((a + (d-1)) % d + 1) % d = a := by
    rw [Nat.mod_add_mod, show a + (d-1) + 1 = a + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have inv (B : Finset ℕ) (path : Relation.ReflTransGen J (I.erase hole) B) :
      (B = I.erase hole ∨ good d B) ∧ ∀ a : ℕ, B ≠ {a} := by
    induction path with
    | refl =>
      refine ⟨Or.inl rfl, ?_⟩
      intro a e
      have h := Finset.card_erase_add_one hh
      rw [e, Finset.card_singleton] at h
      simp only [I,Finset.card_range] at h
      omega
    | @tail A B _ step ih =>
      obtain ⟨i,hi,s,hs,ai,aj,az,rfl⟩ := step
      have il := Finset.mem_range.mp hi
      have p := move hd odd il (Nat.mod_lt _ (by omega)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl|rfl
        · left
          exact ⟨rfl, by rw [Nat.mod_add_mod, Nat.add_assoc]⟩
        · right
          have e := back ((i+(d-1)) % d) (Nat.mod_lt _ (by omega))
          refine ⟨e.symm, ?_⟩
          rw [show (2 : ℕ) = 1+1 by rfl, ← Nat.add_assoc, ← Nat.mod_add_mod _ d 1, e, back i il])
        ai aj az ih.1
      exact ⟨Or.inr p.1,p.2⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact (inv _ (Finset.mem_filter.mp ha).2).2 a rfl
