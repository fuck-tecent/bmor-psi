import Mathlib

namespace P556Bridge

def forces (n m : ℕ) : Prop :=
  ∀ c : Sym2 (Fin m) → Fin 3, ∃ i : Fin 3, ∃ f : Fin n ↪ Fin m,
    ∀ u v, (SimpleGraph.cycleGraph n).Adj u v → c s(f u, f v) = i

-- Double the vertices of a pentagon, using one colour within each pair.
def paint (x y : Fin 9) : Fin 3 :=
  let a := x.val / 2
  let b := y.val / 2
  if a = b then 2 else if (a+1) % 5 = b ∨ (b+1) % 5 = a then 0 else 1

theorem paint_symm : ∀ x y, paint x y = paint y x := by decide

set_option maxHeartbeats 4000000 in
theorem paint_free : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    paint x y = paint x z → paint x y ≠ paint y z := by decide

theorem small {m : ℕ} (hm : m ≤ 9) : ¬ forces 3 m := by
  let e := Fin.castLEEmb hm
  let c : Sym2 (Fin m) → Fin 3 :=
    Sym2.lift ⟨fun a b => paint (e a) (e b), fun a b => paint_symm _ _⟩
  intro h
  obtain ⟨i, f, hf⟩ := h c
  let g := f.trans e
  have edge (u v : Fin 3) (h : u ≠ v) : paint (g u) (g v) = i :=
    hf u v (by rw [SimpleGraph.cycleGraph_three_eq_top]; exact h)
  exact paint_free (g 0) (g 1) (g 2) (g.injective.ne (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide))
    ((edge 0 1 (by decide)).trans (edge 0 2 (by decide)).symm)
    ((edge 0 1 (by decide)).trans (edge 1 2 (by decide)).symm)

-- In a triangle-free colouring, the neighbours in one colour omit that colour.
theorem bound {m : ℕ} (c : Sym2 (Fin m) → Fin 3)
    (free : ∀ x y z : Fin m, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = c s(x,z) → c s(x,y) ≠ c s(y,z))
    (k : ℕ) (S : Finset (Fin m)) (T : Finset (Fin 3))
    (ht : T.card ≤ k) (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) ∈ T) :
    S.card ≤ 4 ^ k := by
  induction k generalizing S T with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro x hx y hy
    by_contra h
    have := Finset.card_pos.mpr ⟨_, cover x hx y hy h⟩
    omega
  | succ k ih =>
    by_contra! h
    rw [pow_succ] at h
    have hp : 0 < 4 ^ k := by positivity
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨i,hi,hlarge⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S.erase x) (t := T) (f := fun y => c s(x,y)) (n := 4 ^ k)
      (fun y hy => cover x hx y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm)
      (by
        rw [Finset.card_erase_of_mem hx]
        have ht3 : T.card ≤ 3 := by simpa using Finset.card_le_univ T
        have := Nat.mul_le_mul_right (4 ^ k) ht3
        omega)
    apply hlarge.not_ge
    apply ih _ (T.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    intro y hy z hz hne
    obtain ⟨hy', hxy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz', hxz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hyx,hyS⟩ := Finset.mem_erase.mp hy'
    obtain ⟨hzx,hzS⟩ := Finset.mem_erase.mp hz'
    refine Finset.mem_erase.mpr ⟨?_, cover y hyS z hzS hne⟩
    exact fun he => free x y z hyx.symm hzx.symm hne (hxy.trans hxz.symm) (hxy.trans he.symm)

theorem large : forces 3 65 := by
  intro c
  by_contra h
  have free : ∀ x y z : Fin 65, x ≠ y → x ≠ z → y ≠ z →
      c s(x,y) = c s(x,z) → c s(x,y) ≠ c s(y,z) := by
    intro x y z hxy hxz hyz h1 h2
    let f : Fin 3 → Fin 65 := ![x,y,z]
    have inj : Function.Injective f := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [f, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
    apply h
    refine ⟨c s(x,y), ⟨f,inj⟩, ?_⟩
    intro a b hab
    change c s(f a, f b) = _
    have hne := hab.ne
    fin_cases a <;> fin_cases b <;> first
      | exact (hne rfl).elim
      | rfl
      | exact h1.symm
      | exact h2.symm
      | rw [Sym2.eq_swap]; first | rfl | exact h1.symm | exact h2.symm
  have := bound c free 3 Finset.univ Finset.univ (by simp) (by simp)
  norm_num at this

theorem lower : 9 < sInf {m | forces 3 m} := by
  exact lt_of_not_ge fun h => small h (Nat.sInf_mem (show {m | forces 3 m}.Nonempty from ⟨65,large⟩))

end P556Bridge
