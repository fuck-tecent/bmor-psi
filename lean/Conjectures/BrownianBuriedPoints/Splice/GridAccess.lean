import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Complex.Basic

namespace Conjectures.BrownianBuriedPoints.GridAccess

open Set Topology

/-! ### Part 1: Mod-2 1-chains and ray-crossing parity on `ℤ × ℤ` -/

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_cancel_mid (a b c : ZMod 2) : (a + b) + (b + c) = a + c := by
  calc (a + b) + (b + c) = a + (b + b) + c := by ring
    _ = a + c := by rw [zmod2_add_self, add_zero]

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc a = a + (a + b) := by rw [h, add_zero]
    _ = (a + a) + b := by ring
    _ = b := by rw [zmod2_add_self, zero_add]

def bdry (h v : ℤ × ℤ → ZMod 2) (p : ℤ × ℤ) : ZMod 2 :=
  h p + h (p.1 - 1, p.2) + v p + v (p.1, p.2 - 1)

def parity (v : ℤ × ℤ → ZMod 2) (B : ℤ) (c : ℤ × ℤ) : ZMod 2 :=
  ∑ k ∈ Finset.Ioc c.1 B, v (k, c.2)

lemma bdry_add (h₁ v₁ h₂ v₂ : ℤ × ℤ → ZMod 2) (p : ℤ × ℤ) :
    bdry (h₁ + h₂) (v₁ + v₂) p = bdry h₁ v₁ p + bdry h₂ v₂ p := by
  simp only [bdry, Pi.add_apply]
  ring

lemma parity_add (v₁ v₂ : ℤ × ℤ → ZMod 2) (B : ℤ) (c : ℤ × ℤ) :
    parity (v₁ + v₂) B c = parity v₁ B c + parity v₂ B c := by
  simp only [parity, Pi.add_apply, Finset.sum_add_distrib]

lemma parity_step_right (v : ℤ × ℤ → ZMod 2) (B : ℤ) (c : ℤ × ℤ)
    (hsupp : ∀ k : ℤ, B < k → v (k, c.2) = 0) :
    parity v B c + parity v B (c.1 + 1, c.2) = v (c.1 + 1, c.2) := by
  unfold parity
  by_cases hlt : c.1 < B
  · have hins : Finset.Ioc c.1 B = insert (c.1 + 1) (Finset.Ioc (c.1 + 1) B) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : c.1 + 1 ∉ Finset.Ioc (c.1 + 1) B := by simp
    rw [hins, Finset.sum_insert hnotmem, add_assoc, zmod2_add_self, add_zero]
  · have h1 : Finset.Ioc c.1 B = ∅ := Finset.Ioc_eq_empty (by omega)
    have h2 : Finset.Ioc (c.1 + 1) B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [h1, h2, Finset.sum_empty, add_zero, hsupp (c.1 + 1) (by omega)]

lemma sum_Ioc_telescope_zmod2 (g : ℤ → ZMod 2) (a B : ℤ) (hab : a ≤ B) :
    ∑ k ∈ Finset.Ioc a B, (g k + g (k - 1)) = g B + g a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hB : B = a + n := by omega
  subst hB
  clear hab hn
  induction n with
  | zero =>
    simp [zmod2_add_self]
  | succ n ih =>
    have hins : Finset.Ioc a (a + ↑(n + 1)) = insert (a + ↑(n + 1)) (Finset.Ioc a (a + ↑n)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnotmem : a + ↑(n + 1) ∉ Finset.Ioc a (a + ↑n) := by
      simp only [Finset.mem_Ioc, Nat.cast_add, Nat.cast_one]; omega
    rw [hins, Finset.sum_insert hnotmem, ih]
    have hsub : a + ↑(n + 1) - 1 = a + ↑n := by push_cast; ring
    rw [hsub]
    exact zmod2_cancel_mid _ _ _

lemma parity_step_up (h v : ℤ × ℤ → ZMod 2) (B : ℤ) (c : ℤ × ℤ)
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k : ℤ, B ≤ k → h (k, c.2 + 1) = 0) :
    parity v B c + parity v B (c.1, c.2 + 1) = h (c.1, c.2 + 1) := by
  by_cases hle : c.1 ≤ B
  · have hsum0 : ∑ k ∈ Finset.Ioc c.1 B, bdry h v (k, c.2 + 1) = 0 :=
      Finset.sum_eq_zero fun k _ => hbd (k, c.2 + 1)
    have hsplit : ∑ k ∈ Finset.Ioc c.1 B, bdry h v (k, c.2 + 1) =
        (∑ k ∈ Finset.Ioc c.1 B, (h (k, c.2 + 1) + h (k - 1, c.2 + 1))) +
          parity v B (c.1, c.2 + 1) + parity v B c := by
      simp only [bdry, parity, add_sub_cancel_right]
      simp only [Finset.sum_add_distrib]
    rw [hsplit, sum_Ioc_telescope_zmod2 (fun k => h (k, c.2 + 1)) c.1 B hle,
      hsuppH B le_rfl, zero_add] at hsum0
    have hsum1 : (parity v B c + parity v B (c.1, c.2 + 1)) + h (c.1, c.2 + 1) = 0 := by
      calc (parity v B c + parity v B (c.1, c.2 + 1)) + h (c.1, c.2 + 1)
          = h (c.1, c.2 + 1) + parity v B (c.1, c.2 + 1) + parity v B c := by ring
        _ = 0 := hsum0
    exact zmod2_eq_of_add_eq_zero hsum1
  · unfold parity
    have h1 : Finset.Ioc c.1 B = ∅ := Finset.Ioc_eq_empty (by omega)
    simp only [h1, Finset.sum_empty, add_zero]
    exact (hsuppH c.1 (by omega)).symm

/-! ### Part 2: Grid walks, loop erasure, and square perimeter -/

def GridAdj (p q : ℤ × ℤ) : Prop :=
  q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)

def stepH (p q e : ℤ × ℤ) : ZMod 2 :=
  if (q = (p.1 + 1, p.2) ∧ e = p) ∨ (q = (p.1 - 1, p.2) ∧ e = q) then 1 else 0

def stepV (p q e : ℤ × ℤ) : ZMod 2 :=
  if (q = (p.1, p.2 + 1) ∧ e = p) ∨ (q = (p.1, p.2 - 1) ∧ e = q) then 1 else 0

lemma bdry_single_H (e x : ℤ × ℤ) :
    bdry (fun z => if z = e then 1 else 0) 0 x =
      (if x = e then 1 else 0) + (if x = (e.1 + 1, e.2) then 1 else 0) := by
  simp only [bdry, Pi.zero_apply, add_zero]
  have hiff : (x.1 - 1, x.2) = e ↔ x = (e.1 + 1, e.2) := by
    rcases x with ⟨xx, xy⟩; rcases e with ⟨ex, ey⟩
    simp only [Prod.mk.injEq]; omega
  simp [hiff]

lemma bdry_single_V (e x : ℤ × ℤ) :
    bdry 0 (fun z => if z = e then 1 else 0) x =
      (if x = e then 1 else 0) + (if x = (e.1, e.2 + 1) then 1 else 0) := by
  simp only [bdry, Pi.zero_apply, add_zero, zero_add]
  have hiff : (x.1, x.2 - 1) = e ↔ x = (e.1, e.2 + 1) := by
    rcases x with ⟨xx, xy⟩; rcases e with ⟨ex, ey⟩
    simp only [Prod.mk.injEq]; omega
  simp [hiff]

lemma stepH_right (p : ℤ × ℤ) : stepH p (p.1 + 1, p.2) = fun z => if z = p then 1 else 0 := by
  ext z; unfold stepH; simp only [Prod.mk.injEq]
  have hn : ¬(p.1 + 1 = p.1 - 1) := by omega
  simp [hn]

lemma stepV_right (p : ℤ × ℤ) : stepV p (p.1 + 1, p.2) = 0 := by
  ext z; unfold stepV; simp only [Prod.mk.injEq, Pi.zero_apply]
  have hn : ¬(p.1 + 1 = p.1) := by omega
  simp [hn]

lemma stepH_left (p : ℤ × ℤ) :
    stepH p (p.1 - 1, p.2) = fun z => if z = (p.1 - 1, p.2) then 1 else 0 := by
  ext z; unfold stepH; simp only [Prod.mk.injEq]
  have hn : ¬(p.1 - 1 = p.1 + 1) := by omega
  simp [hn]

lemma stepV_left (p : ℤ × ℤ) : stepV p (p.1 - 1, p.2) = 0 := by
  ext z; unfold stepV; simp only [Prod.mk.injEq, Pi.zero_apply]
  have hn : ¬(p.1 - 1 = p.1) := by omega
  simp [hn]

lemma stepH_up (p : ℤ × ℤ) : stepH p (p.1, p.2 + 1) = 0 := by
  ext z; unfold stepH; simp only [Prod.mk.injEq, Pi.zero_apply]
  have hn : ¬(p.2 + 1 = p.2) := by omega
  simp [hn]

lemma stepV_up (p : ℤ × ℤ) : stepV p (p.1, p.2 + 1) = fun z => if z = p then 1 else 0 := by
  ext z; unfold stepV; simp only [Prod.mk.injEq]
  have hn : ¬(p.2 + 1 = p.2 - 1) := by omega
  simp [hn]

lemma stepH_down (p : ℤ × ℤ) : stepH p (p.1, p.2 - 1) = 0 := by
  ext z; unfold stepH; simp only [Prod.mk.injEq, Pi.zero_apply]
  have hn : ¬(p.2 - 1 = p.2) := by omega
  simp [hn]

lemma stepV_down (p : ℤ × ℤ) :
    stepV p (p.1, p.2 - 1) = fun z => if z = (p.1, p.2 - 1) then 1 else 0 := by
  ext z; unfold stepV; simp only [Prod.mk.injEq]
  have hn : ¬(p.2 - 1 = p.2 + 1) := by omega
  simp [hn]

lemma bdry_step {p q : ℤ × ℤ} (hadj : GridAdj p q) (x : ℤ × ℤ) :
    bdry (stepH p q) (stepV p q) x = (if x = p then 1 else 0) + (if x = q then 1 else 0) := by
  rcases hadj with rfl | rfl | rfl | rfl
  · rw [stepH_right, stepV_right, bdry_single_H]
  · rw [stepH_left, stepV_left, bdry_single_H, add_comm]
    have h1 : ((p.1 - 1, p.2).1 + 1, (p.1 - 1, p.2).2) = p := by ext <;> simp
    rw [h1]
  · rw [stepH_up, stepV_up, bdry_single_V]
  · rw [stepH_down, stepV_down, bdry_single_V, add_comm]
    have h1 : ((p.1, p.2 - 1).1, (p.1, p.2 - 1).2 + 1) = p := by ext <;> simp
    rw [h1]

def IsGridWalk : List (ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => GridAdj a b ∧ IsGridWalk (b :: rest)

def walkH : List (ℤ × ℤ) → ℤ × ℤ → ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: rest => stepH a b + walkH (b :: rest)

def walkV : List (ℤ × ℤ) → ℤ × ℤ → ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: rest => stepV a b + walkV (b :: rest)

lemma bdry_walk : ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []) (_ : IsGridWalk P) (x : ℤ × ℤ),
    bdry (walkH P) (walkV P) x =
      (if x = P.head hP then 1 else 0) + (if x = P.getLast hP then 1 else 0)
  | [], hP, _, _ => absurd rfl hP
  | [a], _, _, x => by
    simp only [bdry, walkH, walkV, Pi.zero_apply, add_zero, List.head_cons, List.getLast_singleton]
    exact (zmod2_add_self _).symm
  | a :: b :: rest, _, ⟨hadj, hrest⟩, x => by
    simp only [walkH, walkV, bdry_add, bdry_step hadj,
      bdry_walk (b :: rest) (List.cons_ne_nil _ _) hrest x, List.head_cons,
      List.getLast_cons (List.cons_ne_nil b rest)]
    exact zmod2_cancel_mid _ _ _

lemma walkH_ne_zero_mem : ∀ {P : List (ℤ × ℤ)} {e : ℤ × ℤ},
    walkH P e ≠ 0 → e ∈ P ∧ (e.1 + 1, e.2) ∈ P
  | [], _, h => by simp [walkH] at h
  | [_], _, h => by simp [walkH] at h
  | a :: b :: rest, e, h => by
    simp only [walkH, Pi.add_apply] at h
    by_cases hs : stepH a b e = 0
    · rw [hs, zero_add] at h
      rcases walkH_ne_zero_mem h with ⟨h1, h2⟩
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
    · unfold stepH at hs
      split_ifs at hs with hc
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have : (a.1 - 1 + 1, a.2) = a := by ext <;> simp
          rw [this]; exact List.mem_cons_self
      · exact absurd rfl hs

lemma walkV_ne_zero_mem : ∀ {P : List (ℤ × ℤ)} {e : ℤ × ℤ},
    walkV P e ≠ 0 → e ∈ P ∧ (e.1, e.2 + 1) ∈ P
  | [], _, h => by simp [walkV] at h
  | [_], _, h => by simp [walkV] at h
  | a :: b :: rest, e, h => by
    simp only [walkV, Pi.add_apply] at h
    by_cases hs : stepV a b e = 0
    · rw [hs, zero_add] at h
      rcases walkV_ne_zero_mem h with ⟨h1, h2⟩
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
    · unfold stepV at hs
      split_ifs at hs with hc
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have : (a.1, a.2 - 1 + 1) = a := by ext <;> simp
          rw [this]; exact List.mem_cons_self
      · exact absurd rfl hs

lemma exists_simple_subwalk {P : List (ℤ × ℤ)} (hP : P ≠ []) (hw : IsGridWalk P) :
    ∃ Q : List (ℤ × ℤ), ∃ hQ : Q ≠ [],
      Q.Nodup ∧ IsGridWalk Q ∧ Q.head hQ = P.head hP ∧ Q.getLast hQ = P.getLast hP ∧
      (∀ x ∈ Q, x ∈ P) ∧
      (∀ e, walkH Q e ≠ 0 → ∃ a b, (a, b) ∈ List.zip P P.tail ∧ stepH a b e = 1) ∧
      (∀ e, walkV Q e ≠ 0 → ∃ a b, (a, b) ∈ List.zip P P.tail ∧ stepV a b e = 1) := by
  induction hn : P.length using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    cases P with
    | nil => exact absurd rfl hP
    | cons a rest =>
      by_cases hmem : a ∈ rest
      · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
        have hlen : (a :: l₂).length < n := by
          rw [← hn, hsplit]; simp only [List.length_cons, List.length_append]; omega
        have hw_sub : IsGridWalk (a :: l₂) := by
          have hw_app : ∀ (u v : List (ℤ × ℤ)), IsGridWalk (u ++ v) → IsGridWalk v := by
            intro u
            induction u with
            | nil => intro v hv; exact hv
            | cons x xs ihu =>
              intro v hv
              cases xs with
              | nil =>
                cases v with
                | nil => trivial
                | cons y ys => exact hv.2
              | cons y ys => exact ihu v hv.2
          have : a :: rest = (a :: l₁) ++ (a :: l₂) := by simp [hsplit]
          rw [this] at hw
          exact hw_app (a :: l₁) (a :: l₂) hw
        obtain ⟨Q, hQ, hnodup, hQw, hhead, hlast, hsub, hH, hV⟩ :=
          ih (a :: l₂).length hlen (List.cons_ne_nil _ _) hw_sub rfl
        have hzip_sub : ∀ p ∈ List.zip (a :: l₂) (a :: l₂).tail,
            p ∈ List.zip (a :: rest) (a :: rest).tail := by
          intro p hp
          have hsub_zip : ∀ (u v : List (ℤ × ℤ)),
              ∀ q ∈ List.zip v v.tail, q ∈ List.zip (u ++ v) (u ++ v).tail := by
            intro u
            induction u with
            | nil => intro v q hq; exact hq
            | cons x xs ihu =>
              intro v q hq
              cases xs with
              | nil =>
                cases v with
                | nil => simp at hq
                | cons y ys => exact List.mem_cons_of_mem (x, y) hq
              | cons y ys => exact List.mem_cons_of_mem (x, y) (ihu v q hq)
          have heq : a :: rest = (a :: l₁) ++ (a :: l₂) := by simp [hsplit]
          rw [heq]
          exact hsub_zip (a :: l₁) (a :: l₂) p hp
        refine ⟨Q, hQ, hnodup, hQw, by simpa using hhead, ?_, ?_, ?_, ?_⟩
        · rw [hlast]
          have hrest_ne : rest ≠ [] := by rw [hsplit]; simp
          rw [List.getLast_cons hrest_ne]
          simp [hsplit]
        · intro x hx
          have hx' := hsub x hx
          have : a :: rest = (a :: l₁) ++ (a :: l₂) := by simp [hsplit]
          rw [this]; exact List.mem_append_right _ hx'
        · intro e he
          obtain ⟨u, v, huv, hst⟩ := hH e he
          exact ⟨u, v, hzip_sub (u, v) huv, hst⟩
        · intro e he
          obtain ⟨u, v, huv, hst⟩ := hV e he
          exact ⟨u, v, hzip_sub (u, v) huv, hst⟩
      · cases rest with
        | nil =>
          refine ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a, trivial, rfl, rfl,
            fun _ hx => hx, fun e he => by simp [walkH] at he, fun e he => by simp [walkV] at he⟩
        | cons b rest' =>
          have hlen : (b :: rest').length < n := by rw [← hn]; simp
          obtain ⟨Q, hQ, hnodup, hQw, hhead, hlast, hsub, hH, hV⟩ :=
            ih (b :: rest').length hlen (List.cons_ne_nil _ _) hw.2 rfl
          have ha_not : a ∉ Q := fun haQ => hmem (hsub a haQ)
          cases Q with
          | nil => exact absurd rfl hQ
          | cons c cs =>
            simp only [List.head_cons] at hhead
            subst hhead
            have hQw' : IsGridWalk (a :: c :: cs) := ⟨hw.1, hQw⟩
            refine ⟨a :: c :: cs, List.cons_ne_nil _ _,
              List.nodup_cons.mpr ⟨ha_not, hnodup⟩, hQw', rfl, ?_, ?_, ?_, ?_⟩
            · rw [List.getLast_cons (List.cons_ne_nil _ _), hlast,
                List.getLast_cons (List.cons_ne_nil _ _)]
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxQ
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a (hsub x hxQ)
            · intro e he
              simp only [walkH, Pi.add_apply] at he
              by_cases hs : stepH a c e = 0
              · rw [hs, zero_add] at he
                obtain ⟨u, v, huv, hst⟩ := hH e he
                exact ⟨u, v, List.mem_cons_of_mem (a, c) huv, hst⟩
              · refine ⟨a, c, List.mem_cons_self, ?_⟩
                exact (zmod2_eq_zero_or_one _).resolve_left hs
            · intro e he
              simp only [walkV, Pi.add_apply] at he
              by_cases hs : stepV a c e = 0
              · rw [hs, zero_add] at he
                obtain ⟨u, v, huv, hst⟩ := hV e he
                exact ⟨u, v, List.mem_cons_of_mem (a, c) huv, hst⟩
              · refine ⟨a, c, List.mem_cons_self, ?_⟩
                exact (zmod2_eq_zero_or_one _).resolve_left hs

/-! ### Square perimeter on `∂([-R, R]²)` -/

def sqVert (R : ℕ) (k : ℕ) : ℤ × ℤ :=
  if k < 2 * R then (-(R : ℤ) + (k : ℤ), -(R : ℤ))
  else if k < 4 * R then ((R : ℤ), -(R : ℤ) + ((k : ℤ) - 2 * (R : ℤ)))
  else if k < 6 * R then ((R : ℤ) - ((k : ℤ) - 4 * (R : ℤ)), (R : ℤ))
  else (-(R : ℤ), (R : ℤ) - ((k : ℤ) - 6 * (R : ℤ)))

lemma sqVert_max (R : ℕ) (hR : 1 ≤ R) (k : ℕ) (hk : k < 8 * R) :
    max |(sqVert R k).1| |(sqVert R k).2| = (R : ℤ) := by
  unfold sqVert
  split_ifs <;> dsimp <;> rw [abs_eq_max_neg, abs_eq_max_neg] <;> omega

lemma sqVert_inj (R : ℕ) (hR : 1 ≤ R) {k₁ k₂ : ℕ} (h1 : k₁ < 8 * R) (h2 : k₂ < 8 * R)
    (heq : sqVert R k₁ = sqVert R k₂) : k₁ = k₂ := by
  unfold sqVert at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega

lemma sqVert_surj (R : ℕ) (hR : 1 ≤ R) (p : ℤ × ℤ) (hp : max |p.1| |p.2| = (R : ℤ)) :
    ∃ k : ℕ, k < 8 * R ∧ sqVert R k = p := by
  rcases p with ⟨x, y⟩
  dsimp at hp
  rw [abs_eq_max_neg, abs_eq_max_neg] at hp
  by_cases hy1 : y = -(R : ℤ) ∧ x < (R : ℤ)
  · refine ⟨(x + R).toNat, by omega, ?_⟩
    unfold sqVert; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · by_cases hx1 : x = (R : ℤ) ∧ y < (R : ℤ)
    · refine ⟨2 * R + (y + R).toNat, by omega, ?_⟩
      unfold sqVert; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · by_cases hy2 : y = (R : ℤ) ∧ -(R : ℤ) < x
      · refine ⟨4 * R + (R - x).toNat, by omega, ?_⟩
        unfold sqVert; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
      · refine ⟨6 * R + (R - y).toNat, by omega, ?_⟩
        unfold sqVert; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

lemma sqVert_adj (R : ℕ) (hR : 1 ≤ R) (k : ℕ) (hk : k < 8 * R) :
    GridAdj (sqVert R k) (sqVert R ((k + 1) % (8 * R))) := by
  unfold GridAdj
  by_cases h1 : k < 2 * R
  · left
    rw [Nat.mod_eq_of_lt (by omega : k + 1 < 8 * R)]
    unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
  · by_cases h2 : k < 4 * R
    · right; right; left
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < 8 * R)]
      unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
    · by_cases h3 : k < 6 * R
      · right; left
        rw [Nat.mod_eq_of_lt (by omega : k + 1 < 8 * R)]
        unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
      · right; right; right
        by_cases hlast : k + 1 = 8 * R
        · rw [hlast, Nat.mod_self]
          unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_zero] <;> omega
        · rw [Nat.mod_eq_of_lt (by omega : k + 1 < 8 * R)]
          unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega

def sqArcH (R : ℕ) (a len : ℕ) (e : ℤ × ℤ) : ZMod 2 :=
  ∑ t ∈ Finset.range len, stepH (sqVert R ((a + t) % (8 * R))) (sqVert R ((a + t + 1) % (8 * R))) e

def sqArcV (R : ℕ) (a len : ℕ) (e : ℤ × ℤ) : ZMod 2 :=
  ∑ t ∈ Finset.range len, stepV (sqVert R ((a + t) % (8 * R))) (sqVert R ((a + t + 1) % (8 * R))) e

lemma bdry_sqArc (R : ℕ) (hR : 1 ≤ R) (a len : ℕ) (x : ℤ × ℤ) :
    bdry (sqArcH R a len) (sqArcV R a len) x =
      (if x = sqVert R (a % (8 * R)) then 1 else 0) +
        (if x = sqVert R ((a + len) % (8 * R)) then 1 else 0) := by
  induction len with
  | zero =>
    simp only [bdry, sqArcH, sqArcV, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (zmod2_add_self _).symm
  | succ len ih =>
    have h1 : sqArcH R a (len + 1) = sqArcH R a len +
        stepH (sqVert R ((a + len) % (8 * R))) (sqVert R ((a + len + 1) % (8 * R))) := by
      ext e; simp [sqArcH, Finset.sum_range_succ]
    have h2 : sqArcV R a (len + 1) = sqArcV R a len +
        stepV (sqVert R ((a + len) % (8 * R))) (sqVert R ((a + len + 1) % (8 * R))) := by
      ext e; simp [sqArcV, Finset.sum_range_succ]
    have hadj : GridAdj (sqVert R ((a + len) % (8 * R))) (sqVert R ((a + len + 1) % (8 * R))) := by
      have hmod : ((a + len) % (8 * R) + 1) % (8 * R) = (a + len + 1) % (8 * R) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← hmod]
      exact sqVert_adj R hR _ (Nat.mod_lt _ (by omega))
    rw [h1, h2, bdry_add, ih, bdry_step hadj]
    have ha : a + (len + 1) = a + len + 1 := by omega
    rw [ha]
    exact zmod2_cancel_mid _ _ _

lemma bdry_sqPerim (R : ℕ) (hR : 1 ≤ R) (x : ℤ × ℤ) :
    bdry (sqArcH R 0 (8 * R)) (sqArcV R 0 (8 * R)) x = 0 := by
  rw [bdry_sqArc R hR 0 (8 * R) x]
  simp only [Nat.zero_mod, zero_add, Nat.mod_self]
  exact zmod2_add_self _

lemma sqArcH_ne_zero_mem (R : ℕ) {a len : ℕ} {e : ℤ × ℤ}
    (h : sqArcH R a len e ≠ 0) :
    ∃ t < len, (e = sqVert R ((a + t) % (8 * R)) ∧ (e.1 + 1, e.2) = sqVert R ((a + t + 1) % (8 * R))) ∨
      ((e.1 + 1, e.2) = sqVert R ((a + t) % (8 * R)) ∧ e = sqVert R ((a + t + 1) % (8 * R))) := by
  unfold sqArcH at h
  have ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_range] at ht
  refine ⟨t, ht, ?_⟩
  unfold stepH at hne
  split_ifs at hne with hc
  · rcases hc with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, h1.symm⟩
    · refine Or.inr ⟨?_, h2⟩
      rw [h2, h1]; ext <;> simp
  · exact absurd rfl hne

lemma sqArcV_ne_zero_mem (R : ℕ) {a len : ℕ} {e : ℤ × ℤ}
    (h : sqArcV R a len e ≠ 0) :
    ∃ t < len, (e = sqVert R ((a + t) % (8 * R)) ∧ (e.1, e.2 + 1) = sqVert R ((a + t + 1) % (8 * R))) ∨
      ((e.1, e.2 + 1) = sqVert R ((a + t) % (8 * R)) ∧ e = sqVert R ((a + t + 1) % (8 * R))) := by
  unfold sqArcV at h
  have ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_range] at ht
  refine ⟨t, ht, ?_⟩
  unfold stepV at hne
  split_ifs at hne with hc
  · rcases hc with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, h1.symm⟩
    · refine Or.inr ⟨?_, h2⟩
      rw [h2, h1]; ext <;> simp
  · exact absurd rfl hne

lemma parity_sqPerim_origin (R : ℕ) (hR : 1 ≤ R) (B : ℤ) (hRB : (R : ℤ) ≤ B) :
    parity (sqArcV R 0 (8 * R)) B (0, 0) = 1 := by
  have hval : ∀ k : ℤ, 0 < k →
      sqArcV R 0 (8 * R) (k, 0) = if k = (R : ℤ) then 1 else 0 := by
    intro k hk
    unfold sqArcV
    have hterm : ∀ t ∈ Finset.range (8 * R),
        stepV (sqVert R ((0 + t) % (8 * R))) (sqVert R ((0 + t + 1) % (8 * R))) (k, 0) =
          if t = 3 * R ∧ k = (R : ℤ) then 1 else 0 := by
      intro t ht
      rw [Finset.mem_range] at ht
      rw [zero_add, Nat.mod_eq_of_lt ht]
      by_cases h1 : t < 2 * R
      · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 8 * R)]
        have heq : sqVert R (t + 1) = ((sqVert R t).1 + 1, (sqVert R t).2) := by
          unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
        rw [heq, stepV_right, Pi.zero_apply]
        have hn : ¬(t = 3 * R ∧ k = (R : ℤ)) := by omega
        simp [hn]
      · by_cases h2 : t < 4 * R
        · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 8 * R)]
          have heq : sqVert R (t + 1) = ((sqVert R t).1, (sqVert R t).2 + 1) := by
            unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
          rw [heq, stepV_up]
          have hv : sqVert R t = ((R : ℤ), -(R : ℤ) + ((t : ℤ) - 2 * (R : ℤ))) := by
            unfold sqVert; rw [ite_eq_right h1, ite_eq_left h2]
          rw [hv]
          have hiff : ((k, (0 : ℤ)) = ((R : ℤ), -(R : ℤ) + ((t : ℤ) - 2 * (R : ℤ)))) ↔
              (t = 3 * R ∧ k = (R : ℤ)) := by
            simp only [Prod.mk.injEq]; omega
          simp [hiff]
        · by_cases h3 : t < 6 * R
          · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 8 * R)]
            have heq : sqVert R (t + 1) = ((sqVert R t).1 - 1, (sqVert R t).2) := by
              unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
            rw [heq, stepV_left, Pi.zero_apply]
            have hn : ¬(t = 3 * R ∧ k = (R : ℤ)) := by omega
            simp [hn]
          · have heq : sqVert R ((t + 1) % (8 * R)) = ((sqVert R t).1, (sqVert R t).2 - 1) := by
              by_cases hlast : t + 1 = 8 * R
              · rw [hlast, Nat.mod_self]
                unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_zero] <;> omega
              · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 8 * R)]
                unfold sqVert; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
            rw [heq, stepV_down]
            have hv : (sqVert R t).1 = -(R : ℤ) := by
              unfold sqVert; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            have hn1 : ¬((k, (0 : ℤ)) = ((sqVert R t).1, (sqVert R t).2 - 1)) := by
              rw [hv]; simp only [Prod.mk.injEq]; omega
            have hn2 : ¬(t = 3 * R ∧ k = (R : ℤ)) := by omega
            simp [hn1, hn2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hkR : k = (R : ℤ)
    · subst hkR
      simp only [and_true, Finset.sum_ite_eq', Finset.mem_range]
      have : 3 * R < 8 * R := by omega
      simp [this]
    · simp [hkR]
  unfold parity
  have hcongr : ∀ k ∈ Finset.Ioc (0 : ℤ) B,
      sqArcV R 0 (8 * R) (k, 0) = if k = (R : ℤ) then 1 else 0 := fun k hk =>
    hval k (Finset.mem_Ioc.mp hk).1
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  have hmem : (R : ℤ) ∈ Finset.Ioc (0 : ℤ) B := Finset.mem_Ioc.mpr ⟨by omega, hRB⟩
  simp [hmem]

/-! ### Part 3: Dual ring around `[-3L, 3L]²` and cyclic arc parity lemma -/

def dualCell (L : ℕ) (t : ℕ) : ℤ × ℤ :=
  if t < 6 * L + 1 then (-(3 * (L : ℤ)) - 1 + (t : ℤ), -(3 * (L : ℤ)) - 1)
  else if t < 2 * (6 * L + 1) then ((3 * (L : ℤ)), -(3 * (L : ℤ)) - 1 + ((t : ℤ) - (6 * (L : ℤ) + 1)))
  else if t < 3 * (6 * L + 1) then ((3 * (L : ℤ)) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), (3 * (L : ℤ)))
  else (-(3 * (L : ℤ)) - 1, (3 * (L : ℤ)) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)))

def dualEdgeVal (h v : ℤ × ℤ → ZMod 2) (L : ℕ) (t : ℕ) : ZMod 2 :=
  if t < 6 * L + 1 then v (-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1)
  else if t < 2 * (6 * L + 1) then h ((3 * (L : ℤ)), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1)))
  else if t < 3 * (6 * L + 1) then v ((3 * (L : ℤ)) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), (3 * (L : ℤ)))
  else h (-(3 * (L : ℤ)) - 1, (3 * (L : ℤ)) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)))

lemma dualEdgeVal_add (h₁ v₁ h₂ v₂ : ℤ × ℤ → ZMod 2) (L t : ℕ) :
    dualEdgeVal (h₁ + h₂) (v₁ + v₂) L t = dualEdgeVal h₁ v₁ L t + dualEdgeVal h₂ v₂ L t := by
  unfold dualEdgeVal
  split_ifs <;> simp

lemma parity_dualCell_step (h v : ℤ × ℤ → ZMod 2) (L : ℕ) (hL : 1 ≤ L) (B : ℤ)
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    (t : ℕ) (ht : t < 4 * (6 * L + 1)) :
    parity v B (dualCell L ((t + 1) % (4 * (6 * L + 1)))) + parity v B (dualCell L t) =
      dualEdgeVal h v L t := by
  set S := 6 * L + 1
  by_cases h1 : t < S
  · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 4 * S)]
    have hc1 : dualCell L t = (-(3 * (L : ℤ)) - 1 + (t : ℤ), -(3 * (L : ℤ)) - 1) := by
      unfold dualCell; rw [ite_eq_left h1]
    have hc2 : dualCell L (t + 1) = (-(3 * (L : ℤ)) - 1 + (t : ℤ) + 1, -(3 * (L : ℤ)) - 1) := by
      unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
    have he : dualEdgeVal h v L t = v (-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1) := by
      unfold dualEdgeVal; rw [ite_eq_left h1]
    rw [hc1, hc2, he, add_comm]
    have hstep := parity_step_right v B (-(3 * (L : ℤ)) - 1 + (t : ℤ), -(3 * (L : ℤ)) - 1)
      (fun k hk => hsuppV k _ hk)
    have hpt : (-(3 * (L : ℤ)) - 1 + (t : ℤ) + 1, -(3 * (L : ℤ)) - 1) =
        (-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1) := by ext; (dsimp; ring); rfl
    simpa [hpt] using hstep
  · by_cases h2 : t < 2 * S
    · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 4 * S)]
      have hc1 : dualCell L t = (3 * (L : ℤ), -(3 * (L : ℤ)) - 1 + ((t : ℤ) - (6 * (L : ℤ) + 1))) := by
        unfold dualCell; rw [ite_eq_right h1, ite_eq_left h2]
      have hc2 : dualCell L (t + 1) =
          (3 * (L : ℤ), -(3 * (L : ℤ)) - 1 + ((t : ℤ) - (6 * (L : ℤ) + 1)) + 1) := by
        unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
      have he : dualEdgeVal h v L t =
          h (3 * (L : ℤ), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1))) := by
        unfold dualEdgeVal; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hc1, hc2, he, add_comm]
      have hstep := parity_step_up h v B
        (3 * (L : ℤ), -(3 * (L : ℤ)) - 1 + ((t : ℤ) - (6 * (L : ℤ) + 1)))
        hbd (fun k hk => hsuppH k _ hk)
      have hpt : (3 * (L : ℤ), -(3 * (L : ℤ)) - 1 + ((t : ℤ) - (6 * (L : ℤ) + 1)) + 1) =
          (3 * (L : ℤ), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1))) := by ext; rfl; (dsimp; ring)
      simpa [hpt] using hstep
    · by_cases h3 : t < 3 * S
      · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 4 * S)]
        have hc1 : dualCell L t =
            (3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), 3 * (L : ℤ)) := by
          unfold dualCell; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        have hc2 : dualCell L (t + 1) =
            (3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)) - 1, 3 * (L : ℤ)) := by
          unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
        have he : dualEdgeVal h v L t =
            v (3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), 3 * (L : ℤ)) := by
          unfold dualEdgeVal; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hc1, hc2, he]
        have hstep := parity_step_right v B
          (3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)) - 1, 3 * (L : ℤ))
          (fun k hk => hsuppV k _ hk)
        have hpt : 3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)) - 1 + 1 =
            3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)) := by ring
        simpa [hpt] using hstep
      · have hc1 : dualCell L t =
            (-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1))) := by
          unfold dualCell; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        have hc2 : dualCell L ((t + 1) % (4 * S)) =
            (-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)) - 1) := by
          by_cases hlast : t + 1 = 4 * S
          · rw [hlast, Nat.mod_self]
            unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_zero] <;> omega
          · rw [Nat.mod_eq_of_lt (by omega : t + 1 < 4 * S)]
            unfold dualCell; split_ifs <;> ext <;> simp only [Nat.cast_add, Nat.cast_one] <;> omega
        have he : dualEdgeVal h v L t =
            h (-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1))) := by
          unfold dualEdgeVal; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        rw [hc1, hc2, he]
        have hstep := parity_step_up h v B
          (-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)) - 1)
          hbd (fun k hk => hsuppH k _ hk)
        have hpt : 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)) - 1 + 1 =
            3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1)) := by ring
        simpa [hpt] using hstep

def inBox3 (L : ℕ) (w : ℤ × ℤ) : ZMod 2 :=
  if -(3 * (L : ℤ)) ≤ w.1 ∧ w.1 ≤ 3 * (L : ℤ) ∧ -(3 * (L : ℤ)) ≤ w.2 ∧ w.2 ≤ 3 * (L : ℤ)
  then 1 else 0

lemma sum_dualEdgeVal_step (L : ℕ) (hL : 1 ≤ L) {p q : ℤ × ℤ} (hadj : GridAdj p q) :
    ∑ t ∈ Finset.range (4 * (6 * L + 1)), dualEdgeVal (stepH p q) (stepV p q) L t =
      inBox3 L p + inBox3 L q := by
  set S := 6 * L + 1
  have hsingle : ∀ (e : ℤ × ℤ),
      (∑ t ∈ Finset.range (4 * S), dualEdgeVal (fun x => if x = e then 1 else 0) 0 L t) =
        inBox3 L e + inBox3 L (e.1 + 1, e.2) := by
    intro ⟨ex, ey⟩
    by_cases hR : ex = 3 * (L : ℤ) ∧ -(3 * (L : ℤ)) ≤ ey ∧ ey ≤ 3 * (L : ℤ)
    · rcases hR with ⟨rfl, hey1, hey2⟩
      set t₀ : ℕ := S + (ey + 3 * (L : ℤ)).toNat
      have ht₀ : t₀ < 4 * S := by omega
      have hterm : ∀ t ∈ Finset.range (4 * S),
          dualEdgeVal (fun x => if x = (3 * (L : ℤ), ey) then 1 else 0) 0 L t =
            if t = t₀ then 1 else 0 := by
        intro t ht; rw [Finset.mem_range] at ht
        unfold dualEdgeVal
        by_cases c1 : t < S
        · rw [ite_eq_left c1]; simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
        · by_cases c2 : t < 2 * S
          · rw [ite_eq_right c1, ite_eq_left c2]
            have hiff : ((3 * (L : ℤ), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1))) =
                (3 * (L : ℤ), ey)) ↔ t = t₀ := by simp only [Prod.mk.injEq, true_and]; omega
            simp [hiff]
          · by_cases c3 : t < 3 * S
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
              simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
              have hn1 : ¬((-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1))) =
                  (3 * (L : ℤ), ey)) := by simp only [Prod.mk.injEq]; omega
              simp [hn1, show t ≠ t₀ by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr ht₀)]
      have ha : inBox3 L (3 * (L : ℤ), ey) = 1 := by
        unfold inBox3; dsimp; exact ite_eq_left ⟨by omega, by omega, hey1, hey2⟩
      have hb : inBox3 L (3 * (L : ℤ) + 1, ey) = 0 := by
        unfold inBox3; dsimp; exact ite_eq_right (fun h => by omega)
      rw [ha, hb, add_zero]
    · by_cases hLft : ex = -(3 * (L : ℤ)) - 1 ∧ -(3 * (L : ℤ)) ≤ ey ∧ ey ≤ 3 * (L : ℤ)
      · rcases hLft with ⟨rfl, hey1, hey2⟩
        set t₀ : ℕ := 3 * S + (3 * (L : ℤ) - ey).toNat
        have ht₀ : t₀ < 4 * S := by omega
        have hterm : ∀ t ∈ Finset.range (4 * S),
            dualEdgeVal (fun x => if x = (-(3 * (L : ℤ)) - 1, ey) then 1 else 0) 0 L t =
              if t = t₀ then 1 else 0 := by
          intro t ht; rw [Finset.mem_range] at ht
          unfold dualEdgeVal
          by_cases c1 : t < S
          · rw [ite_eq_left c1]; simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
          · by_cases c2 : t < 2 * S
            · rw [ite_eq_right c1, ite_eq_left c2]
              have hn1 : ¬((3 * (L : ℤ), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1))) =
                  (-(3 * (L : ℤ)) - 1, ey)) := by simp only [Prod.mk.injEq]; omega
              simp [hn1, show t ≠ t₀ by omega]
            · by_cases c3 : t < 3 * S
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
                simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
                have hiff : ((-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1))) =
                    (-(3 * (L : ℤ)) - 1, ey)) ↔ t = t₀ := by simp only [Prod.mk.injEq, true_and]; omega
                simp [hiff]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr ht₀)]
        have ha : inBox3 L (-(3 * (L : ℤ)) - 1, ey) = 0 := by
          unfold inBox3; dsimp; exact ite_eq_right (fun h => by omega)
        have hb : inBox3 L (-(3 * (L : ℤ)) - 1 + 1, ey) = 1 := by
          unfold inBox3; dsimp; exact ite_eq_left ⟨by omega, by omega, hey1, hey2⟩
        rw [ha, hb, zero_add]
      · have hterm : ∀ t ∈ Finset.range (4 * S),
            dualEdgeVal (fun x => if x = (ex, ey) then 1 else 0) 0 L t = 0 := by
          intro t ht; rw [Finset.mem_range] at ht
          unfold dualEdgeVal
          by_cases c1 : t < S
          · rw [ite_eq_left c1]; rfl
          · by_cases c2 : t < 2 * S
            · rw [ite_eq_right c1, ite_eq_left c2]
              have hn : ¬((3 * (L : ℤ), -(3 * (L : ℤ)) + ((t : ℤ) - (6 * (L : ℤ) + 1))) = (ex, ey)) := by
                simp only [Prod.mk.injEq]; omega
              simp [hn]
            · by_cases c3 : t < 3 * S
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]; rfl
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
                have hn : ¬((-(3 * (L : ℤ)) - 1, 3 * (L : ℤ) - ((t : ℤ) - 3 * (6 * (L : ℤ) + 1))) = (ex, ey)) := by
                  simp only [Prod.mk.injEq]; omega
                simp [hn]
        rw [Finset.sum_eq_zero hterm]
        unfold inBox3; dsimp only; split_ifs <;> try omega
        · exact (zmod2_add_self 1).symm
        · rfl
  have hsingleV : ∀ (e : ℤ × ℤ),
      (∑ t ∈ Finset.range (4 * S), dualEdgeVal 0 (fun x => if x = e then 1 else 0) L t) =
        inBox3 L e + inBox3 L (e.1, e.2 + 1) := by
    intro ⟨ex, ey⟩
    by_cases hT : ey = 3 * (L : ℤ) ∧ -(3 * (L : ℤ)) ≤ ex ∧ ex ≤ 3 * (L : ℤ)
    · rcases hT with ⟨rfl, hex1, hex2⟩
      set t₀ : ℕ := 2 * S + (3 * (L : ℤ) - ex).toNat
      have ht₀ : t₀ < 4 * S := by omega
      have hterm : ∀ t ∈ Finset.range (4 * S),
          dualEdgeVal 0 (fun x => if x = (ex, 3 * (L : ℤ)) then 1 else 0) L t =
            if t = t₀ then 1 else 0 := by
        intro t ht; rw [Finset.mem_range] at ht
        unfold dualEdgeVal
        by_cases c1 : t < S
        · rw [ite_eq_left c1]
          have hn : ¬((-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1) = (ex, 3 * (L : ℤ))) := by
            simp only [Prod.mk.injEq]; omega
          simp [hn, show t ≠ t₀ by omega]
        · by_cases c2 : t < 2 * S
          · rw [ite_eq_right c1, ite_eq_left c2]; simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
          · by_cases c3 : t < 3 * S
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
              have hiff : ((3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), 3 * (L : ℤ)) =
                  (ex, 3 * (L : ℤ))) ↔ t = t₀ := by simp only [Prod.mk.injEq, and_true]; omega
              simp [hiff]
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
              simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr ht₀)]
      have ha : inBox3 L (ex, 3 * (L : ℤ)) = 1 := by
        unfold inBox3; dsimp; exact ite_eq_left ⟨hex1, hex2, by omega, by omega⟩
      have hb : inBox3 L (ex, 3 * (L : ℤ) + 1) = 0 := by
        unfold inBox3; dsimp; exact ite_eq_right (fun h => by omega)
      rw [ha, hb, add_zero]
    · by_cases hBot : ey = -(3 * (L : ℤ)) - 1 ∧ -(3 * (L : ℤ)) ≤ ex ∧ ex ≤ 3 * (L : ℤ)
      · rcases hBot with ⟨rfl, hex1, hex2⟩
        set t₀ : ℕ := (ex + 3 * (L : ℤ)).toNat
        have ht₀ : t₀ < 4 * S := by omega
        have hterm : ∀ t ∈ Finset.range (4 * S),
            dualEdgeVal 0 (fun x => if x = (ex, -(3 * (L : ℤ)) - 1) then 1 else 0) L t =
              if t = t₀ then 1 else 0 := by
          intro t ht; rw [Finset.mem_range] at ht
          unfold dualEdgeVal
          by_cases c1 : t < S
          · rw [ite_eq_left c1]
            have hiff : ((-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1) =
                (ex, -(3 * (L : ℤ)) - 1)) ↔ t = t₀ := by simp only [Prod.mk.injEq, and_true]; omega
            simp [hiff]
          · by_cases c2 : t < 2 * S
            · rw [ite_eq_right c1, ite_eq_left c2]; simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
            · by_cases c3 : t < 3 * S
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
                have hn : ¬((3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), 3 * (L : ℤ)) =
                    (ex, -(3 * (L : ℤ)) - 1)) := by simp only [Prod.mk.injEq]; omega
                simp [hn, show t ≠ t₀ by omega]
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
                simp only [Pi.zero_apply]; rw [ite_eq_right (by omega)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr ht₀)]
        have ha : inBox3 L (ex, -(3 * (L : ℤ)) - 1) = 0 := by
          unfold inBox3; dsimp; exact ite_eq_right (fun h => by omega)
        have hb : inBox3 L (ex, -(3 * (L : ℤ)) - 1 + 1) = 1 := by
          unfold inBox3; dsimp; exact ite_eq_left ⟨hex1, hex2, by omega, by omega⟩
        rw [ha, hb, zero_add]
      · have hterm : ∀ t ∈ Finset.range (4 * S),
            dualEdgeVal 0 (fun x => if x = (ex, ey) then 1 else 0) L t = 0 := by
          intro t ht; rw [Finset.mem_range] at ht
          unfold dualEdgeVal
          by_cases c1 : t < S
          · rw [ite_eq_left c1]
            have hn : ¬((-(3 * (L : ℤ)) + (t : ℤ), -(3 * (L : ℤ)) - 1) = (ex, ey)) := by
              simp only [Prod.mk.injEq]; omega
            simp [hn]
          · by_cases c2 : t < 2 * S
            · rw [ite_eq_right c1, ite_eq_left c2]; rfl
            · by_cases c3 : t < 3 * S
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
                have hn : ¬((3 * (L : ℤ) - ((t : ℤ) - 2 * (6 * (L : ℤ) + 1)), 3 * (L : ℤ)) = (ex, ey)) := by
                  simp only [Prod.mk.injEq]; omega
                simp [hn]
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]; rfl
        rw [Finset.sum_eq_zero hterm]
        unfold inBox3; dsimp only; split_ifs <;> try omega
        · exact (zmod2_add_self 1).symm
        · rfl
  rcases hadj with rfl | rfl | rfl | rfl
  · rw [stepH_right, stepV_right]; exact hsingle p
  · rw [stepH_left, stepV_left, hsingle (p.1 - 1, p.2), add_comm]
    have : (p.1 - 1 + 1, p.2) = p := by ext <;> simp
    rw [this]
  · rw [stepH_up, stepV_up]; exact hsingleV p
  · rw [stepH_down, stepV_down, hsingleV (p.1, p.2 - 1), add_comm]
    have : (p.1, p.2 - 1 + 1) = p := by ext <;> simp
    rw [this]

lemma sum_dualEdgeVal_walk (L : ℕ) (hL : 1 ≤ L) :
    ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []) (_ : IsGridWalk P),
      ∑ t ∈ Finset.range (4 * (6 * L + 1)), dualEdgeVal (walkH P) (walkV P) L t =
        inBox3 L (P.head hP) + inBox3 L (P.getLast hP)
  | [], hP, _ => absurd rfl hP
  | [a], _, _ => by
    simp only [walkH, walkV, List.head_cons, List.getLast_singleton, zmod2_add_self]
    refine Finset.sum_eq_zero fun t _ => ?_
    unfold dualEdgeVal; split_ifs <;> rfl
  | a :: b :: rest, _, ⟨hadj, hrest⟩ => by
    simp only [walkH, walkV, dualEdgeVal_add, Finset.sum_add_distrib,
      sum_dualEdgeVal_step L hL hadj,
      sum_dualEdgeVal_walk L hL (b :: rest) (List.cons_ne_nil _ _) hrest,
      List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)]
    exact zmod2_cancel_mid _ _ _

/-! ### Cyclic mixed-arc lemma on `Fin K` -/

lemma cyclic_mixed_arc {K : ℕ} (hK : 0 < K) (f a b : Fin K → ZMod 2)
    (hdisj : ∀ t : Fin K, a t = 1 → b t = 0)
    (hstep : ∀ t : Fin K, f ⟨(t.1 + 1) % K, Nat.mod_lt _ hK⟩ + f t = a t + b t)
    (hodd : ∑ t : Fin K, a t = 1) :
    ∃ (t₀ : Fin K) (len : ℕ), 1 ≤ len ∧ len < K ∧
      ((a t₀ = 1 ∧ b ⟨(t₀.1 + len) % K, Nat.mod_lt _ hK⟩ = 1) ∨
        (b t₀ = 1 ∧ a ⟨(t₀.1 + len) % K, Nat.mod_lt _ hK⟩ = 1)) ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ len → f ⟨(t₀.1 + d) % K, Nat.mod_lt _ hK⟩ = 1) ∧
      (∀ d : ℕ, 1 ≤ d → d < len →
        a ⟨(t₀.1 + d) % K, Nat.mod_lt _ hK⟩ = 0 ∧ b ⟨(t₀.1 + d) % K, Nat.mod_lt _ hK⟩ = 0) := by
  classical
  let nxt : Fin K → Fin K := fun t => ⟨(t.1 + 1) % K, Nat.mod_lt _ hK⟩
  let adv : Fin K → ℕ → Fin K := fun t d => ⟨(t.1 + d) % K, Nat.mod_lt _ hK⟩
  have hadv_succ : ∀ t d, adv t (d + 1) = nxt (adv t d) := by
    intro t d; ext; dsimp [adv, nxt]
    rw [← add_assoc, Nat.add_mod ((t.1 + d) % K), Nat.mod_mod, ← Nat.add_mod]
  have hadv_zero : ∀ t, adv t 0 = t := by
    intro t; ext; dsimp [adv]; exact Nat.mod_eq_of_lt t.2
  have hadv_K : ∀ t, adv t K = t := by
    intro t; ext; dsimp [adv]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
  let S : Finset (Fin K) := Finset.univ.filter fun t => f t = 0 ∧ f (nxt t) = 1
  let T : Finset (Fin K) := Finset.univ.filter fun t => f t = 1 ∧ f (nxt t) = 0
  have hex0 : ∃ t : Fin K, f t = 0 := by
    by_contra hall
    push Not at hall
    have hf1 : ∀ t, f t = 1 := fun t => (zmod2_eq_zero_or_one (f t)).resolve_left (hall t)
    have ha0 : ∀ t, a t = 0 := by
      intro t
      have hs := hstep t
      rw [hf1, hf1, zmod2_add_self] at hs
      rcases zmod2_eq_zero_or_one (a t) with h0 | h1
      · exact h0
      · rw [h1, hdisj t h1, add_zero] at hs; exact absurd hs.symm (by decide)
    simp [ha0] at hodd
  have hex_len : ∀ t ∈ S, ∃ d : ℕ, 1 ≤ d ∧ d < K ∧ f (adv t (d + 1)) = 0 := by
    intro t ht
    have ht0 : f t = 0 := (Finset.mem_filter.mp ht).2.1
    refine ⟨K - 1, ?_, by omega, ?_⟩
    · by_contra hlt
      have hK1 : K = 1 := by omega
      subst hK1
      have hnxt : nxt t = t := Subsingleton.elim _ _
      have h1 : f (nxt t) = 1 := (Finset.mem_filter.mp ht).2.2
      rw [hnxt, ht0] at h1; exact absurd h1 (by decide)
    · have : K - 1 + 1 = K := by omega
      rw [this, hadv_K]; exact ht0
  let lenFn (t : Fin K) : ℕ :=
    if h : t ∈ S then Nat.find (hex_len t h) else 0
  let exitFn (t : Fin K) : Fin K := adv t (lenFn t)
  have hlen_spec : ∀ t (ht : t ∈ S),
      1 ≤ lenFn t ∧ lenFn t < K ∧
      f (nxt (exitFn t)) = 0 ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ lenFn t → f (adv t d) = 1) := by
    intro t ht
    have hdef : lenFn t = Nat.find (hex_len t ht) := dite_eq_left ht
    have hspec := Nat.find_spec (hex_len t ht)
    refine ⟨hdef ▸ hspec.1, hdef ▸ hspec.2.1, ?_, ?_⟩
    · dsimp [exitFn]; rw [← hadv_succ, hdef]; exact hspec.2.2
    · intro d hd1 hd2
      by_cases hd1eq : d = 1
      · subst hd1eq
        have : adv t 1 = nxt t := by rw [← hadv_zero t, ← hadv_succ, hadv_zero]
        rw [this]; exact (Finset.mem_filter.mp ht).2.2
      · have hmin := Nat.find_min (hex_len t ht) (m := d - 1) (by omega)
        have hd_lt : d - 1 < K := by omega
        have hnot0 : f (adv t (d - 1 + 1)) ≠ 0 := fun h0 => hmin ⟨by omega, hd_lt, h0⟩
        have hd_eq : d - 1 + 1 = d := by omega
        rw [hd_eq] at hnot0
        exact (zmod2_eq_zero_or_one _).resolve_left hnot0
  have hexit_mem : ∀ t ∈ S, exitFn t ∈ T := by
    intro t ht
    have hs := hlen_spec t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hs.2.2.1⟩
    exact hs.2.2.2 (lenFn t) hs.1 le_rfl
  have hmod_cancel : ∀ a x y : ℕ, x < K → y < K → (a + x) % K = (a + y) % K → x = y := by
    intro a x y hx hy hxy
    have h1 : ((a + x) + (K - a % K)) % K = ((a + y) + (K - a % K)) % K := by
      rw [Nat.add_mod (a + x), hxy, ← Nat.add_mod]
    have ha : ∀ z : ℕ, z < K → ((a + z) + (K - a % K)) % K = z := by
      intro z hz
      have hdiv : a = K * (a / K) + a % K := (Nat.div_add_mod a K).symm
      have hrem : a % K < K := Nat.mod_lt a hK
      have hsum : (a + z) + (K - a % K) = z + K * (a / K + 1) := by
        rw [mul_add, mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    rw [ha x hx, ha y hy] at h1
    exact h1
  have hsub_mod : ∀ u w : Fin K, u ≠ w →
      1 ≤ (u.1 + K - w.1) % K ∧ (u.1 + K - w.1) % K < K ∧
      (w.1 + (u.1 + K - w.1) % K) % K = u.1 := by
    intro u w hne
    have hlt : (u.1 + K - w.1) % K < K := Nat.mod_lt _ hK
    have hsum : (w.1 + (u.1 + K - w.1) % K) % K = u.1 := by
      rw [Nat.add_mod w.1, Nat.mod_mod, ← Nat.add_mod]
      have h1 : w.1 + (u.1 + K - w.1) = u.1 + K := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
    have hpos : 1 ≤ (u.1 + K - w.1) % K := by
      by_contra h0
      have hz : (u.1 + K - w.1) % K = 0 := by omega
      rw [hz, add_zero, Nat.mod_eq_of_lt w.2] at hsum
      exact hne (Fin.ext hsum.symm)
    exact ⟨hpos, hlt, hsum⟩
  have hexit_inj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, exitFn t₁ = exitFn t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    have hs₁ := hlen_spec t₁ ht₁
    have hs₂ := hlen_spec t₂ ht₂
    obtain ⟨hr_pos, hr_lt, hr_sum⟩ := hsub_mod t₂ t₁ (Ne.symm hne)
    set r : ℕ := (t₂.1 + K - t₁.1) % K
    have ht₂_eq : adv t₁ r = t₂ := Fin.ext hr_sum
    have hft₂ : f (adv t₁ r) = 0 := by rw [ht₂_eq]; exact (Finset.mem_filter.mp ht₂).2.1
    have hlt_r : lenFn t₁ < r := by
      by_contra hle
      have h1 := hs₁.2.2.2 r hr_pos (by omega)
      rw [hft₂] at h1; exact absurd h1 (by decide)
    have hdist : (t₂.1 + lenFn t₂) % K = (t₂.1 + (K - r + lenFn t₁)) % K := by
      have h1 := congrArg Fin.val heq
      dsimp [exitFn, adv] at h1
      rw [← h1]
      rw [← hr_sum, Nat.add_mod ((t₁.1 + r) % K), Nat.mod_mod, ← Nat.add_mod]
      have h2 : t₁.1 + r + (K - r + lenFn t₁) = (t₁.1 + lenFn t₁) + K := by omega
      rw [h2, Nat.add_mod_right]
    have hlen₂ : lenFn t₂ = K - r + lenFn t₁ :=
      hmod_cancel t₂.1 (lenFn t₂) (K - r + lenFn t₁) hs₂.2.1 (by omega) hdist
    have h1 := hs₂.2.2.2 (K - r) (by omega) (by omega)
    have ht₁_eq : adv t₂ (K - r) = t₁ := by
      ext; dsimp [adv]
      rw [← hr_sum, Nat.add_mod ((t₁.1 + r) % K), Nat.mod_mod, ← Nat.add_mod]
      have h3 : t₁.1 + r + (K - r) = t₁.1 + K := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt t₁.2]
    rw [ht₁_eq] at h1
    have h0 : f t₁ = 0 := (Finset.mem_filter.mp ht₁).2.1
    rw [h0] at h1; exact absurd h1 (by decide)
  have hexit_surj : ∀ u ∈ T, ∃ t ∈ S, exitFn t = u := by
    intro u hu
    have hex_back : ∃ m : ℕ, 1 ≤ m ∧ m < K ∧ f (adv u (K - m)) = 0 := by
      rcases hex0 with ⟨w, hw⟩
      have hu1 : f u = 1 := (Finset.mem_filter.mp hu).2.1
      have hne : u ≠ w := fun heq => by rw [heq, hw] at hu1; exact absurd hu1 (by decide)
      obtain ⟨hm1, hm2, hm_sum⟩ := hsub_mod u w hne
      set m : ℕ := (u.1 + K - w.1) % K
      refine ⟨m, hm1, hm2, ?_⟩
      have hw_eq : adv u (K - m) = w := by
        ext; dsimp [adv]
        rw [← hm_sum, Nat.add_mod ((w.1 + m) % K), Nat.mod_mod, ← Nat.add_mod]
        have h1 : w.1 + m + (K - m) = w.1 + K := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt w.2]
      rw [hw_eq]; exact hw
    let m := Nat.find hex_back
    have hm := Nat.find_spec hex_back
    let t := adv u (K - m)
    have ht0 : f t = 0 := hm.2.2
    have hadv_t : ∀ d : ℕ, d ≤ m → adv t d = adv u (K - m + d) := by
      intro d _; ext; dsimp [adv, t]
      rw [Nat.add_mod ((u.1 + (K - m)) % K), Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hpos_d : ∀ d : ℕ, 1 ≤ d → d ≤ m → f (adv t d) = 1 := by
      intro d hd1 hd2
      by_cases hdm : d = m
      · subst hdm
        rw [hadv_t m le_rfl]
        have : K - m + m = K := by omega
        rw [this, hadv_K]
        exact (Finset.mem_filter.mp hu).2.1
      · have hlt : m - d < m := by omega
        have hmin := Nat.find_min hex_back hlt
        have hnot0 : f (adv u (K - (m - d))) ≠ 0 := fun h0 => hmin ⟨by omega, by omega, h0⟩
        have heq_idx : K - m + d = K - (m - d) := by omega
        rw [hadv_t d hd2, heq_idx]
        exact (zmod2_eq_zero_or_one _).resolve_left hnot0
    have htS : t ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0, ?_⟩
      have h1 := hpos_d 1 le_rfl hm.1
      have : adv t 1 = nxt t := by rw [← hadv_zero t, ← hadv_succ, hadv_zero]
      rwa [this] at h1
    refine ⟨t, htS, ?_⟩
    have hlen_eq : lenFn t = m := by
      have hs := hlen_spec t htS
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := hs.2.2.1
        dsimp [exitFn] at h0
        rw [← hadv_succ] at h0
        have h1 := hpos_d (lenFn t + 1) (by omega) (by omega)
        rw [h0] at h1; exact absurd h1 (by decide)
      · have h1 := hs.2.2.2 (m + 1) (by omega) (by omega)
        have hnxtu : adv t (m + 1) = nxt u := by
          rw [hadv_succ, hadv_t m le_rfl]
          have : K - m + m = K := by omega
          rw [this, hadv_K]
        rw [hnxtu, (Finset.mem_filter.mp hu).2.2] at h1
        exact absurd h1 (by decide)
    dsimp [exitFn]
    rw [hlen_eq, hadv_t m le_rfl]
    have : K - m + m = K := by omega
    rw [this, hadv_K]
  have hsum_ST : ∑ t ∈ S, (a t + a (exitFn t)) = 1 := by
    have hdisjST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro t htS htT
      have h0 := (Finset.mem_filter.mp htS).2.1
      have h1 := (Finset.mem_filter.mp htT).2.1
      rw [h0] at h1; exact absurd h1 (by decide)
    have hsum_T : ∑ u ∈ T, a u = ∑ t ∈ S, a (exitFn t) :=
      (Finset.sum_bij (fun t _ => exitFn t) hexit_mem hexit_inj
        (fun u hu => let ⟨t, ht, he⟩ := hexit_surj u hu; ⟨t, ht, he⟩) (fun _ _ => rfl)).symm
    have hsum_all : ∑ t : Fin K, a t = ∑ t ∈ S ∪ T, a t := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      by_contra ha0
      have ha1 : a t = 1 := (zmod2_eq_zero_or_one _).resolve_left ha0
      have hb0 : b t = 0 := hdisj t ha1
      have hst := hstep t
      rw [ha1, hb0, add_zero] at hst
      rcases zmod2_eq_zero_or_one (f t) with hft | hft <;>
        rcases zmod2_eq_zero_or_one (f (nxt t)) with hfn | hfn
      · rw [hft, hfn] at hst; exact absurd hst (by decide)
      · exact ht (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hft, hfn⟩))
      · exact ht (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hft, hfn⟩))
      · rw [hft, hfn] at hst; exact absurd hst (by decide)
    rw [Finset.sum_add_distrib, ← hsum_T, ← Finset.sum_union hdisjST, ← hsum_all, hodd]
  have ⟨t₀, ht₀S, hmix⟩ : ∃ t₀ ∈ S, a t₀ + a (exitFn t₀) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum_ST]; decide)
  have hs := hlen_spec t₀ ht₀S
  refine ⟨t₀, lenFn t₀, hs.1, hs.2.1, ?_, hs.2.2.2, ?_⟩
  · have hst0 := hstep t₀
    have hst1 := hstep (exitFn t₀)
    have hft0 : f t₀ = 0 := (Finset.mem_filter.mp ht₀S).2.1
    have hfn0 : f (nxt t₀) = 1 := (Finset.mem_filter.mp ht₀S).2.2
    have hft1 : f (exitFn t₀) = 1 := hs.2.2.2 (lenFn t₀) hs.1 le_rfl
    have hfn1 : f (nxt (exitFn t₀)) = 0 := hs.2.2.1
    rw [hft0, hfn0, add_zero] at hst0
    rw [hft1, hfn1, zero_add] at hst1
    rcases zmod2_eq_zero_or_one (a t₀) with ha0 | ha1 <;>
      rcases zmod2_eq_zero_or_one (a (exitFn t₀)) with ha0' | ha1'
    · rw [ha0, ha0'] at hmix; exact absurd rfl hmix
    · rw [ha0, zero_add] at hst0
      exact Or.inr ⟨hst0.symm, ha1'⟩
    · rw [ha0', zero_add] at hst1
      exact Or.inl ⟨ha1, hst1.symm⟩
    · rw [ha1, ha1', zmod2_add_self] at hmix; exact absurd rfl hmix
  · intro d hd1 hd2
    have hfd1 : f (adv t₀ d) = 1 := hs.2.2.2 d hd1 hd2.le
    have hfd2 : f (nxt (adv t₀ d)) = 1 := by
      rw [← hadv_succ]; exact hs.2.2.2 (d + 1) (by omega) (by omega)
    have hst := hstep (adv t₀ d)
    rw [hfd1, hfd2, zmod2_add_self] at hst
    rcases zmod2_eq_zero_or_one (a (adv t₀ d)) with ha0 | ha1
    · rw [ha0, zero_add] at hst; exact ⟨ha0, hst.symm⟩
    · rw [ha1, hdisj _ ha1, add_zero] at hst; exact absurd hst.symm (by decide)

end Conjectures.BrownianBuriedPoints.GridAccess
