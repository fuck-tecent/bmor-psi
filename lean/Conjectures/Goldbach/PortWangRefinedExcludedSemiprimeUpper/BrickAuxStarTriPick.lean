import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriGeom

/- BrickAuxStarTriPick -/
section

/-! Interpret the four ternary digits of an allocation as a partition of
the labelled entries. Each bound is checked one digit at a time, so the
argument also works for repeated entries or zeroes. -/

noncomputable section
namespace EXBrick.Star.Tri

private def digit (n g : ℕ) (x : ℝ) : Multiset ℝ :=
  if n % 3 = g then {x} else 0

private theorem digit_sum (n : ℕ) (x : ℝ) :
    digit n 0 x + digit n 1 x + digit n 2 x = {x} := by
  have he : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases he with h | h | h <;> simp [digit, h]

private def group (m g : ℕ) (a b t z : ℝ) : Multiset ℝ :=
  digit m g a + digit (m/3) g b + digit (m/9) g t + digit (m/27) g z

private theorem group_eq (m : ℕ) (a b t z : ℝ) :
    z ::ₘ t ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℝ) =
      group m 0 a b t z + group m 1 a b t z + group m 2 a b t z := by
  symm
  calc
    _ = (digit (m/27) 0 z + digit (m/27) 1 z + digit (m/27) 2 z) +
        ((digit (m/9) 0 t + digit (m/9) 1 t + digit (m/9) 2 t) +
        ((digit m 0 a + digit m 1 a + digit m 2 a) +
        (digit (m/3) 0 b + digit (m/3) 1 b + digit (m/3) 2 b))) := by unfold group; ac_rfl
    _ = _ := by simp only [digit_sum, Multiset.singleton_add]; rfl

private theorem digit_upper (n g : ℕ) {x : ℝ} {X : ℕ} (h : x ≤ (X:ℝ)/10^6) :
    (digit n g x).sum ≤ ((if n % 3 = g then X else 0 : ℕ) : ℝ)/10^6 := by
  by_cases e : n % 3 = g <;> simp [digit,e,h]

private theorem digit_lower (n g : ℕ) {x : ℝ} {X : ℕ} (h : (X:ℝ)/10^6 ≤ x) :
    ((if n % 3 = g then X else 0 : ℕ) : ℝ)/10^6 ≤ (digit n g x).sum := by
  by_cases e : n % 3 = g <;> simp [digit,e,h]

theorem pick_bounds (m : ℕ) {a b t z : ℝ} {u v l A B H : ℕ}
    (ha : (u:ℝ)/10^6 ≤ a ∧ a ≤ (A:ℝ)/10^6)
    (hb : (v:ℝ)/10^6 ≤ b ∧ b ≤ (B:ℝ)/10^6)
    (ht : (l:ℝ)/10^6 ≤ t ∧ t ≤ (H:ℝ)/10^6)
    (hz : 0 ≤ z ∧ z ≤ t) :
    ∃ q w d : Multiset ℝ, z ::ₘ t ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℝ) = q+w+d ∧
      q.sum ≤ (pick m 0 A B H H:ℝ)/10^6 ∧
      w.sum ≤ (pick m 1 A B H H:ℝ)/10^6 ∧
      d.sum ≤ (pick m 2 A B H H:ℝ)/10^6 ∧
      (pick m 0 u v l 0:ℝ)/10^6 ≤ q.sum ∧
      (pick m 1 u v l 0:ℝ)/10^6 ≤ w.sum := by
  have hhi (g : ℕ) : (group m g a b t z).sum ≤ (pick m g A B H H : ℝ)/10^6 := by
    simp only [group, pick, Multiset.sum_add, Nat.cast_add, add_div]
    exact add_le_add (add_le_add (add_le_add (digit_upper _ _ ha.2)
      (digit_upper _ _ hb.2)) (digit_upper _ _ ht.2)) (digit_upper _ _ (hz.2.trans ht.2))
  have hlo (g : ℕ) : (pick m g u v l 0 : ℝ)/10^6 ≤ (group m g a b t z).sum := by
    simp only [group, pick, Multiset.sum_add, Nat.cast_add, add_div]
    have hz' : ((0:ℕ):ℝ)/10^6 ≤ z := by simpa using hz.1
    exact add_le_add (add_le_add (add_le_add (digit_lower _ _ ha.1)
      (digit_lower _ _ hb.1)) (digit_lower _ _ ht.1)) (digit_lower _ _ hz')
  exact ⟨_,_,_,group_eq m a b t z,hhi 0,hhi 1,hhi 2,hlo 0,hlo 1⟩

end EXBrick.Star.Tri
end

end
