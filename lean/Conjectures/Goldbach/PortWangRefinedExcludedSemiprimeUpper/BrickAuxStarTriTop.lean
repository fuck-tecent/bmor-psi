import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriGeom

/- BrickAuxStarTriTop -/
section

/-! Decode the frequency cutoff. Positivity of the attained endpoint rules out
truncation at zero in every active natural-number difference. -/

namespace EXBrick.Star.Tri

private lemma top_bounds {n s q w d q₀ w₀ : ℕ} (hn : 0 < n)
    (ht : n ≤ top s q w d q₀ w₀) :
    q ≤ s ∧ n + w ≤ 404900 ∧ n + w + d ≤ 594900 ∧
      (d ≤ 196900 ∨ n + 2*d ≤ 493820 + q₀ ∨
        (n + w + 3*d ≤ 988820 ∧
          (5*d + 594900 ≤ 1481460 + q₀ + w₀ ∨ 101080 + d ≤ s + w₀))) := by
  simp only [top] at ht
  split_ifs at ht <;> omega

theorem top_sound {s q w d q₀ w₀ : ℕ} {ν Q W D : ℝ}
    (hν : 0.024 ≤ ν) (hs : (s:ℝ)/10^6 ≤ ν-0.00002)
    (he : ν-0.00002 ≤ (top s q w d q₀ w₀:ℝ)/10^6)
    (hq : Q ≤ (q:ℝ)/10^6) (hw : W ≤ (w:ℝ)/10^6) (hd : D ≤ (d:ℝ)/10^6)
    (hq₀ : (q₀:ℝ)/10^6 ≤ Q) (hw₀ : (w₀:ℝ)/10^6 ≤ W) :
    State ν Q W D := by
  let n := top s q w d q₀ w₀
  change ν-0.00002 ≤ (n:ℝ)/10^6 at he
  have hn : 0 < n := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    linarith only [hν,he]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := top_bounds (s := s) (q := q) (w := w) (d := d)
    (q₀ := q₀) (w₀ := w₀) hn le_rfl
  have h₁' : (q:ℝ) ≤ s := by exact_mod_cast h₁
  have h₂' : (n:ℝ) + w ≤ 404900 := by exact_mod_cast h₂
  have h₃' : (n:ℝ) + w + d ≤ 594900 := by exact_mod_cast h₃
  refine ⟨by linarith only [hq,hs,h₁'], by linarith only [hw,he,h₂'],
    by linarith only [hw,hd,he,h₃'], ?_⟩
  rcases h₄ with h | h | ⟨h,h'⟩
  · have h' : (d:ℝ) ≤ 196900 := by exact_mod_cast h
    exact Or.inl (by linarith only [hd,h'])
  · have h' : (n:ℝ) + 2*d ≤ 493820 + (q₀:ℝ) := by exact_mod_cast h
    exact Or.inr (Or.inl (by linarith only [hd,he,hq₀,h']))
  · have h'' : (n:ℝ) + w + 3*d ≤ 988820 := by exact_mod_cast h
    refine Or.inr (Or.inr ⟨by linarith only [hd,he,hw,h''], ?_⟩)
    rcases h' with h' | h'
    · have hx : 5*(d:ℝ) + 594900 ≤ 1481460 + (q₀:ℝ) + w₀ := by exact_mod_cast h'
      exact Or.inl (by linarith only [hd,hq₀,hw₀,hx])
    · have hx : 101080 + (d:ℝ) ≤ (s:ℝ) + w₀ := by exact_mod_cast h'
      exact Or.inr (by linarith only [hd,hs,hw₀,hx])

end EXBrick.Star.Tri

end
