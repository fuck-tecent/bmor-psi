import Mathlib
namespace HardCap
theorem reach_integrable {n a p : ℝ} (hn : 0 < n) (ha : 0 < a) (han : a < n)
    (hpa : 1+a/n < p) (hp2 : p < 2) (P : ℝ → Prop) (initial : P (n/2))
    (step : ∀ b d : ℝ, P b → a < d → d < n → d ≤ p*b → P ((d-a)/(2-p))) :
    ∃ b : ℝ, n < p*b ∧ P b := by
  have hp : 1<p := by linarith [div_pos ha hn]
  have hp0 : 0<p := by linarith
  have hden := sub_pos.mpr hp2
  have hgain : 0<n*(p-1)-a := by
    have h := (div_lt_iff₀ hn).mp (show a/n<p-1 by linarith)
    nlinarith
  have hgap : 0<n-a-(2-p)*(n/p) := by
    rw [← mul_div_assoc,sub_pos,div_lt_iff₀ hp0]
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr han)]
  let δ := min (n*(p-1)-a) (n-a-(2-p)*(n/p))/(2*(2-p))
  have hδ : 0<δ := div_pos (lt_min hgain hgap) (mul_pos two_pos hden)
  have hδ1 : (2-p)*δ < n*(p-1)-a := by
    have H : δ*(2*(2-p)) ≤ n*(p-1)-a := by
      dsimp [δ]; rw [div_mul_cancel₀ _ (mul_pos two_pos hden).ne']; exact min_le_left _ _
    nlinarith [mul_pos hden hδ]
  have hδ2 : (2-p)*δ < n-a-(2-p)*(n/p) := by
    have H : δ*(2*(2-p)) ≤ n-a-(2-p)*(n/p) := by
      dsimp [δ]; rw [div_mul_cancel₀ _ (mul_pos two_pos hden).ne']; exact min_le_right _ _
    nlinarith [mul_pos hden hδ]
  by_contra! no
  have iter (i : ℕ) : P (n/2+i*δ) := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      let b := n/2+(i:ℝ)*δ
      have hlo : n/2≤b := by dsimp [b]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
      have hhi : b≤n/p := by
        apply (le_div_iff₀ hp0).2
        by_contra! HH
        exact no b (by linarith) ih
      let d := a+(2-p)*(b+δ)
      have hda : a<d := by dsimp [d]; nlinarith [mul_pos hden (show 0<b+δ by linarith)]
      have hdn : d<n := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_left hhi hden.le]
      have hdb : d≤p*b := by dsimp [d]; nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hp).le]
      have H := step b d ih hda hdn hdb
      have eqn : (d-a)/(2-p)=n/2+(i.succ:ℝ)*δ := by dsimp [d,b]; push_cast; field_simp [hden.ne']; ring
      rwa [eqn] at H
  obtain ⟨i,hi⟩ := exists_nat_gt ((n/p)/δ)
  have hb := (div_lt_iff₀ hδ).mp hi
  exact no _ (by nlinarith [(div_lt_iff₀ hp0).mp (show n/p<n/2+(i:ℝ)*δ by linarith)]) (iter i)
end HardCap
