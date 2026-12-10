import Mathlib

theorem Conjectures.Cuts.Refute82efcfb4dd7682f150e659c2 : ¬ (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (N : ℕ) (g : Fin N → Ω → ZMod 2),
      (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)).card
        ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (Finset.univ.filter (fun ω : Ω => g i ω = g j ω)).card ∧
      ((∀ (i j : Fin N), i ≠ j → Function.Injective (fun ω : Ω => g i ω - g j ω)) →
        (Finset.univ.filter (fun ω : Ω => ∃ i j : Fin N, i ≠ j ∧ g i ω = g j ω)).card = 0)) := by
  intro h
  -- 反例：Ω = ZMod 2，N = 2，g 0 为常函数 0，g 1 为恒等映射。
  -- 两对差分分别是 -ω 与 ω，都单射；但 ω = 0 处 g 0 0 = g 1 0，碰撞集非空。
  -- 故第二合取项要求的 card = 0 不成立。
  let g : Fin 2 → ZMod 2 → ZMod 2 := fun i ω => if i = 0 then 0 else ω
  have hg0 : ∀ ω : ZMod 2, g 0 ω = 0 := by
    intro ω
    simp [g]
  have hg1 : ∀ ω : ZMod 2, g 1 ω = ω := by
    intro ω
    simp [g]
  have hd := h (ZMod 2) 2 g
  have hmem : (0 : ZMod 2) ∈ (Finset.univ.filter (fun ω : ZMod 2 => ∃ i j : Fin 2, i ≠ j ∧ g i ω = g j ω)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, 1, by decide, by rw [hg0, hg1]⟩
  have hpos : 0 < (Finset.univ.filter (fun ω : ZMod 2 => ∃ i j : Fin 2, i ≠ j ∧ g i ω = g j ω)).card :=
    Finset.card_pos.mpr ⟨0, hmem⟩
  have hinj : ∀ (i j : Fin 2), i ≠ j → Function.Injective (fun ω : ZMod 2 => g i ω - g j ω) := by
    intro i j hij
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · have he : (fun ω : ZMod 2 => g 0 ω - g 1 ω) = fun ω => -ω := by
        funext ω
        rw [hg0, hg1]
        ring
      rw [he]
      exact neg_injective
    · have he : (fun ω : ZMod 2 => g 1 ω - g 0 ω) = fun ω => ω := by
        funext ω
        rw [hg1, hg0]
        ring
      rw [he]
      exact fun a b hab => hab
    · exact absurd rfl hij
  have hc := hd.2 hinj
  omega
