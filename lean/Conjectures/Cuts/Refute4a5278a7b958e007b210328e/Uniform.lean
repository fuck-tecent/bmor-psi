import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Tuning

open Real Filter
noncomputable section
namespace Shift18

private theorem uniform_min {I : Type} [Fintype I] (d : I → ℝ)
    (hd : ∀ i, 0 < d i) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ i, t ≤ d i := by
  classical
  let s := insert 1 (Finset.univ.image d)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
  · have hp : ∀ x ∈ s, 0 < x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · norm_num
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hd i
    exact hp _ (s.min'_mem hs)
  · intro i
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)

theorem tuning_all (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (I : Type) [Fintype I]
    (u : I → ℝ) (hu : ∀ i, 10 ≤ u i) (ε : ℝ) (he : 0 < ε) :
    ∃ d B δ : ℝ, 0 < d ∧ 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ i : I,
      let K := scale N (u i)
      100*N ≤ K ∧ (K:ℝ) ≤ B*N ∧ Real.log K ≤ l G K ∧ l G K ≤ 3*Real.log K ∧
        ∀ y c : ℝ, |y-N| ≤ δ*N → base K ≤ c → c ≤ base K + (K:ℝ)/10 →
        d*K ≤ y ∧ y ≤ K ∧ Real.log K/3 ≤ Real.log K - b y ∧
        |l G K - 4*(Real.log K - b y) + 2*u i| ≤ ε ∧
        ∀ m ∈ Finset.Icc (2:ℕ) 4, |code G K c y m - scaleFreq K (u i) m| ≤ ε := by
  classical
  choose d B δ hd hB hδ _ h using fun i => tuning G hG (u i) (hu i) ε he
  obtain ⟨d₀,hd₀,_,hd'⟩ := uniform_min d hd
  obtain ⟨δ₀,hδ₀,hδ₁,hδ'⟩ := uniform_min δ hδ
  let s := insert 1 (Finset.univ.image B)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hB' (i : I) : B i ≤ s.max' hs := by
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  refine ⟨d₀, s.max' hs, δ₀, hd₀, Finset.le_max' _ _ (Finset.mem_insert_self _ _),
    hδ₀, hδ₁, eventually_all.mpr ?_⟩
  intro i
  filter_upwards [h i] with N hN
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hN
  refine ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (hB' i) (Nat.cast_nonneg _)),h₃,h₄,?_⟩
  intro y c hy hc hc'
  obtain ⟨hw,hw'⟩ := h₅ y c
    (hy.trans (mul_le_mul_of_nonneg_right (hδ' i) (Nat.cast_nonneg _))) hc hc'
  exact ⟨(mul_le_mul_of_nonneg_right (hd' i) (Nat.cast_nonneg _)).trans hw,hw'⟩

end Shift18
