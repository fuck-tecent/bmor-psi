import Conjectures.Goldbach.BuchstabD1aMultibandL1.Limits
open ChenMass ChenMass.Grid ChenMass.Pack.Hybrid Filter Finset
namespace Wedge717.Adaptive
set_option maxHeartbeats 5000000 in
theorem middle {y : ℕ} (hl : 33000 < y) (hu : y ≤ 99840) :
    ∃ H, Zone (unit y) H ∧ unit (limit y+6) ≤ H := by
  generalize hr : limit y = t
  unfold limit at hr
  rw [ite_eq_right hl.not_ge,ite_eq_right hu.not_gt] at hr
  split at hr
  · split at hr
    · split at hr
      · split at hr
        · split at hr
          · have lh : (33000:ℝ) ≤ y := by exact_mod_cast (by omega : 33000 ≤ y)
            have uh : (y:ℝ) ≤ 36000 := by exact_mod_cast (by omega : y ≤ 36000)
            refine ⟨574500/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩
            · rw [← hr]
              norm_num [unit]
          · have lh : (36000:ℝ) ≤ y := by exact_mod_cast (by omega : 36000 ≤ y)
            have uh : (y:ℝ) ≤ 39000 := by exact_mod_cast (by omega : y ≤ 39000)
            refine ⟨574500/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)
            · rw [← hr]
              norm_num [unit]
        · have lh : (39000:ℝ) ≤ y := by exact_mod_cast (by omega : 39000 ≤ y)
          have uh : (y:ℝ) ≤ 42000 := by exact_mod_cast (by omega : y ≤ 42000)
          refine ⟨574750/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))
          · rw [← hr]
            norm_num [unit]
      · split at hr
        · split at hr
          · have lh : (42000:ℝ) ≤ y := by exact_mod_cast (by omega : 42000 ≤ y)
            have uh : (y:ℝ) ≤ 45000 := by exact_mod_cast (by omega : y ≤ 45000)
            refine ⟨575750/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))
            · rw [← hr]
              norm_num [unit]
          · have lh : (45000:ℝ) ≤ y := by exact_mod_cast (by omega : 45000 ≤ y)
            have uh : (y:ℝ) ≤ 48000 := by exact_mod_cast (by omega : y ≤ 48000)
            refine ⟨576250/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))
            · rw [← hr]
              norm_num [unit]
        · have lh : (48000:ℝ) ≤ y := by exact_mod_cast (by omega : 48000 ≤ y)
          have uh : (y:ℝ) ≤ 51000 := by exact_mod_cast (by omega : y ≤ 51000)
          refine ⟨576750/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))
          · rw [← hr]
            norm_num [unit]
    · split at hr
      · split at hr
        · split at hr
          · have lh : (51000:ℝ) ≤ y := by exact_mod_cast (by omega : 51000 ≤ y)
            have uh : (y:ℝ) ≤ 54000 := by exact_mod_cast (by omega : y ≤ 54000)
            refine ⟨577250/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))
            · rw [← hr]
              norm_num [unit]
          · have lh : (54000:ℝ) ≤ y := by exact_mod_cast (by omega : 54000 ≤ y)
            have uh : (y:ℝ) ≤ 57000 := by exact_mod_cast (by omega : y ≤ 57000)
            refine ⟨577250/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))
            · rw [← hr]
              norm_num [unit]
        · have lh : (57000:ℝ) ≤ y := by exact_mod_cast (by omega : 57000 ≤ y)
          have uh : (y:ℝ) ≤ 60000 := by exact_mod_cast (by omega : y ≤ 60000)
          refine ⟨574750/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))
          · rw [← hr]
            norm_num [unit]
      · split at hr
        · split at hr
          · have lh : (60000:ℝ) ≤ y := by exact_mod_cast (by omega : 60000 ≤ y)
            have uh : (y:ℝ) ≤ 63000 := by exact_mod_cast (by omega : y ≤ 63000)
            refine ⟨572250/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))))
            · rw [← hr]
              norm_num [unit]
          · have lh : (63000:ℝ) ≤ y := by exact_mod_cast (by omega : 63000 ≤ y)
            have uh : (y:ℝ) ≤ 66000 := by exact_mod_cast (by omega : y ≤ 66000)
            refine ⟨570750/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))))
            · rw [← hr]
              norm_num [unit]
        · have lh : (66000:ℝ) ≤ y := by exact_mod_cast (by omega : 66000 ≤ y)
          have uh : (y:ℝ) ≤ 69000 := by exact_mod_cast (by omega : y ≤ 69000)
          refine ⟨571500/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))))))
          · rw [← hr]
            norm_num [unit]
  · split at hr
    · split at hr
      · split at hr
        · split at hr
          · have lh : (69000:ℝ) ≤ y := by exact_mod_cast (by omega : 69000 ≤ y)
            have uh : (y:ℝ) ≤ 72000 := by exact_mod_cast (by omega : y ≤ 72000)
            refine ⟨572750/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))))))
            · rw [← hr]
              norm_num [unit]
          · have lh : (72000:ℝ) ≤ y := by exact_mod_cast (by omega : 72000 ≤ y)
            have uh : (y:ℝ) ≤ 75000 := by exact_mod_cast (by omega : y ≤ 75000)
            refine ⟨574000/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))))))))
            · rw [← hr]
              norm_num [unit]
        · have lh : (75000:ℝ) ≤ y := by exact_mod_cast (by omega : 75000 ≤ y)
          have uh : (y:ℝ) ≤ 78000 := by exact_mod_cast (by omega : y ≤ 78000)
          refine ⟨575250/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))))))))
          · rw [← hr]
            norm_num [unit]
      · split at hr
        · split at hr
          · have lh : (78000:ℝ) ≤ y := by exact_mod_cast (by omega : 78000 ≤ y)
            have uh : (y:ℝ) ≤ 81000 := by exact_mod_cast (by omega : y ≤ 81000)
            refine ⟨576250/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))))))))))
            · rw [← hr]
              norm_num [unit]
          · have lh : (81000:ℝ) ≤ y := by exact_mod_cast (by omega : 81000 ≤ y)
            have uh : (y:ℝ) ≤ 84000 := by exact_mod_cast (by omega : y ≤ 84000)
            refine ⟨576250/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))))))))))
            · rw [← hr]
              norm_num [unit]
        · have lh : (84000:ℝ) ≤ y := by exact_mod_cast (by omega : 84000 ≤ y)
          have uh : (y:ℝ) ≤ 87000 := by exact_mod_cast (by omega : y ≤ 87000)
          refine ⟨577750/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))))))))))))
          · rw [← hr]
            norm_num [unit]
    · split at hr
      · split at hr
        · split at hr
          · have lh : (87000:ℝ) ≤ y := by exact_mod_cast (by omega : 87000 ≤ y)
            have uh : (y:ℝ) ≤ 90000 := by exact_mod_cast (by omega : y ≤ 90000)
            refine ⟨577500/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))))))))))))
            · rw [← hr]
              norm_num [unit]
          · have lh : (90000:ℝ) ≤ y := by exact_mod_cast (by omega : 90000 ≤ y)
            have uh : (y:ℝ) ≤ 93000 := by exact_mod_cast (by omega : y ≤ 93000)
            refine ⟨576250/1000000,?_,?_⟩
            · unfold Zone unit
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))))))))))))))
            · rw [← hr]
              norm_num [unit]
        · have lh : (93000:ℝ) ≤ y := by exact_mod_cast (by omega : 93000 ≤ y)
          have uh : (y:ℝ) ≤ 96000 := by exact_mod_cast (by omega : y ≤ 96000)
          refine ⟨576500/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))))))))))))))
          · rw [← hr]
            norm_num [unit]
      · split at hr
        · have lh : (96000:ℝ) ≤ y := by exact_mod_cast (by omega : 96000 ≤ y)
          have uh : (y:ℝ) ≤ 99000 := by exact_mod_cast (by omega : y ≤ 99000)
          refine ⟨574500/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [lh],by linarith only [uh],rfl⟩)))))))))))))))))))))
          · rw [← hr]
            norm_num [unit]
        · have lh : (99000:ℝ) ≤ y := by exact_mod_cast (by omega : 99000 ≤ y)
          have uh : (y:ℝ) ≤ 102000 := by exact_mod_cast (by omega : y ≤ 102000)
          refine ⟨575250/1000000,?_,?_⟩
          · unfold Zone unit
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [lh],by linarith only [uh],rfl⟩))))))))))))))))))))))
          · rw [← hr]
            norm_num [unit]

def Coverage : Prop :=
  ∀ {m H d : ℝ}, Zone m H → m ≤ 0.3328 → m + d + 1/100000 ≤ H →
    Fits (unit 26999) m d

theorem estimate (hc : Coverage) {x y : ℕ} (hv : widetest (row x y) = true) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      Grid.charge N (row x y) ≤ (rate0 (unit 26999) (unit x) (unit y)
        (scale (row x y)) + ε) * WangSieve.H N := by
  by_cases hs : y ≤ 33000 ∨ 99840 < y
  · have hs' : limit y ≤ 169482 := by unfold limit; split_ifs <;> omega
    obtain ⟨hz,hz',hx,hy,hy',ha,_,hl,hu,hb⟩ := widetest_spec hv
    have ht : test (row x y) = true := by
      unfold test
      apply decide_eq_true
      refine ⟨hz,hz',hx,hy,hy',ha,?_,hl,hu,hb⟩
      change y + min 134995 (limit y - y) + 3 ≤ 169485
      change y ≤ 100000 at hy'
      omega
    exact single_mark (cell ht)
  obtain ⟨h₁,h₂⟩ := not_or.mp hs
  obtain ⟨H,hz,hh⟩ := middle (lt_of_not_ge h₁) (le_of_not_gt h₂)
  have hu : unit y ≤ 0.3328 := by
    have hy : (y:ℝ) ≤ 99840 := by exact_mod_cast le_of_not_gt h₂
    unfold unit
    linarith
  have he : unit y + unit ((row x y).r + 3) + 1/100000 ≤ H := by
    have hL : y ≤ limit y := by
      unfold limit
      split_ifs <;> omega
    have hq : (y:ℝ) + ((row x y).r : ℝ) ≤ limit y := by
      exact_mod_cast (show y + min 134995 (limit y - y) ≤ limit y by omega)
    unfold unit at hh ⊢
    push_cast at hh ⊢
    linarith
  have h := widecell hv
  exact Compare.from_target (h.pos.trans h.low.le)
    (ChenMass.Pack.Hybrid.weighted (hc hz hu he) (by norm_num [row,unit]) h)

end Wedge717.Adaptive
