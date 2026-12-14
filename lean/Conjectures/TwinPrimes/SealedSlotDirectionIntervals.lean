import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.TwinPrimes.SealedSlotDirectionIntervals : (by
  classical
  exact
    ∀ D u L M R d : ℝ, 3/5 < D → D < 5/8 → 0 ≤ u → u ≤ 1/3 →
    0 ≤ L → 0 ≤ M → 0 ≤ R → 0 ≤ d → L+M+R+d = D →
    let a := 2*D-1
    let b := (2-2*D)/3
    let t := u-L
    ((∃ x y z : ℝ, L ≤ x ∧ M ≤ y ∧ R ≤ z ∧ x+y+z=D ∧
     x ≤ u ∧ 2*u+y+2*z ≤ 1 ∧ 2*u+5*y+2*z ≤ 2 ∧ (x=L ∨ y=M ∨ z=R)) ↔
     ((0 ≤ t ∧ t ≤ (M+d-a)/2 ∧ t ≤ 3*(b-M)/2 ∧ t ≤ 3*(b-a)/8) ∨
     (a ≤ M ∧ M ≤ b ∧ 0 ≤ t ∧ t ≤ d+min ((M-a)/2) (3*(b-M)/2)) ∨
     (max 0 (M+d-b) ≤ t ∧ t ≤ min d (M+d-a))))) := by
  classical
  intro D u L M R d hD1 hD2 hu0 hu1 hL hM hR hd hsum a b t
  have ha : a = 2 * D - 1 := rfl
  have hb : 3 * b = 2 - 2 * D := by
    dsimp only [b]
    linarith
  have ht : t = u - L := rfl
  constructor
  · rintro ⟨x, y, z, hxL, hyM, hzR, hxyz, hxu, h1, h2, hx | hy | hz⟩
    · left
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · right
      left
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · rw [← sub_le_iff_le_add', le_min_iff]
        constructor <;> linarith
    · by_cases htd : t ≤ d
      · right
        right
        refine ⟨max_le ?_ ?_, le_min htd ?_⟩ <;> linarith
      · right
        left
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · linarith
        · rw [← sub_le_iff_le_add', le_min_iff]
          constructor <;> linarith
  · rintro (⟨ht0, h1, h2, h3⟩ | ⟨haM, hMb, ht0, h1⟩ | ⟨h1, h2⟩)
    · refine ⟨L, max M (a + 2 * t), D - L - max M (a + 2 * t), ?_⟩
      rcases le_total M (a + 2 * t) with hle | hle
      · rw [max_eq_right hle]
        refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> linarith
      · rw [max_eq_left hle]
        refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> linarith
    · rw [← sub_le_iff_le_add', le_min_iff] at h1
      refine ⟨L + min t d, M, D - (L + min t d) - M, ?_⟩
      rcases le_total t d with hle | hle
      · rw [min_eq_left hle]
        refine ⟨?_, le_rfl, ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inl rfl)⟩ <;> linarith
      · rw [min_eq_right hle]
        refine ⟨?_, le_rfl, ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inl rfl)⟩ <;> linarith
    · rcases max_le_iff.mp h1 with ⟨h1a, h1b⟩
      rcases le_min_iff.mp h2 with ⟨h2a, h2b⟩
      refine ⟨u, M + d - t, R, ?_, ?_, le_rfl, ?_, le_rfl, ?_, ?_, Or.inr (Or.inr rfl)⟩ <;> linarith
