import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find

private def Route {V : Type} (A : V → V → Prop) (n : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f n = v ∧ ∀ i < n, A (f i) (f (i+1))

private theorem joinRoute {V : Type} {A : V → V → Prop} {m n : ℕ} {x y z : V}
    (h : Route A m x y) (g : Route A n y z) : Route A (m+n) x z := by
  obtain ⟨f, hf, he, ha⟩ := h
  obtain ⟨p, hp, pe, pa⟩ := g
  let r := fun i : ℕ => if i < m then f i else p (i-m)
  have left : ∀ i ≤ m, r i = f i := by
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ite_eq_left hlt
    · simp [r, hp, he]
  have right : ∀ i, m ≤ i → r i = p (i-m) := by
    intro i hi
    exact ite_eq_right (not_lt.mpr hi)
  refine ⟨r, (left 0 (Nat.zero_le _)).trans hf, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, pe]
  intro i hi
  by_cases him : i < m
  · rw [left i him.le, left (i+1) him]
    exact ha i him
  · rw [right i (by omega), right (i+1) (by omega), show i+1-m = i-m+1 by omega]
    exact pa _ (by omega)

-- The old suffix after the last new arc and the old prewalk before the first
-- new arc concatenate to a return, omitting at least one step of the cycle.
private theorem returnRoute {V : Type} {A : V → V → Prop} {k : ℕ} {u v : V}
    (avoid : ∀ x m, 0 < m → m ≤ k → ¬ Route A m x x)
    (sat : ¬ ∀ x m, 0 < m → m ≤ k →
      ¬ Route (fun a b => A a b ∨ (a=u ∧ b=v)) m x x) :
    ∃ i < k, Route A i v u := by
  classical
  by_contra no
  apply sat
  intro x m hm hk
  rintro ⟨f, h0, hend, hs⟩
  let D := (Finset.range m).filter (fun i => ¬ A (f i) (f (i+1)))
  have mem : ∀ i, i ∈ D ↔ i < m ∧ ¬ A (f i) (f (i+1)) := by
    intro i
    simp only [D, Finset.mem_filter, Finset.mem_range]
  have hD : D.Nonempty := by
    by_contra he
    apply avoid x m hm hk
    refine ⟨f, h0, hend, ?_⟩
    intro i hi
    by_contra bad
    exact he ⟨i, (mem i).mpr ⟨hi, bad⟩⟩
  let a := D.min' hD
  let b := D.max' hD
  have ha : a ∈ D := D.min'_mem hD
  have hb : b ∈ D := D.max'_mem hD
  have hab : a ≤ b := D.min'_le b hb
  obtain ⟨ham, hna⟩ := (mem a).mp ha
  obtain ⟨hbm, hnb⟩ := (mem b).mp hb
  have fav : f a = u := ((hs a ham).resolve_left hna).1
  have fbv : f (b+1) = v := ((hs b hbm).resolve_left hnb).2
  have suffix : Route A (m-(b+1)) v x := by
    refine ⟨fun j => f (b+1+j), fbv, ?_, ?_⟩
    · change f (b+1+(m-(b+1))) = x
      rwa [show b+1+(m-(b+1)) = m by omega]
    intro i hi
    change A (f (b+1+i)) (f (b+1+(i+1)))
    rw [← Nat.add_assoc]
    by_contra bad
    have hle : b+1+i ≤ b := D.le_max' _ ((mem _).mpr ⟨by omega, bad⟩)
    omega
  have prewalk : Route A a x u := by
    refine ⟨f, h0, fav, ?_⟩
    intro i hi
    by_contra bad
    have hle : a ≤ i := D.min'_le _ ((mem _).mpr ⟨by omega, bad⟩)
    omega
  exact no ⟨_, by show m-(b+1)+a < k; omega, joinRoute suffix prewalk⟩

theorem Conjectures.CaccettaHaggkvist.OpenWedgeDistance : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    (2 ≤ k → ∀ A, Avoid A → Sat A → ∀ u v w, A u v → A v w → ¬ A u w → Lapse A w u (k-1))) := by
  classical
  intro k V instV neV
  dsimp only
  intro hk A avoid sat u v w huv hvw huw
  have two : Route A 2 u w := by
    refine ⟨fun i => if i = 0 then u else if i = 1 then v else w, rfl, rfl, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact huv
    · exact hvw
  have lower : ∀ j, Route A j w u → k-1 ≤ j := by
    intro j hj
    by_contra h
    exact avoid u (2+j) (by omega) (by omega) (joinRoute two hj)
  obtain ⟨i, hi, ri⟩ := returnRoute (k := k) (u := u) (v := w) (A := A) avoid (sat u w huw)
  have low := lower i ri
  have eq : i = k-1 := by omega
  refine ⟨eq ▸ ri, ?_⟩
  intro j hj rj
  exact (not_le.mpr hj) (lower j rj)
