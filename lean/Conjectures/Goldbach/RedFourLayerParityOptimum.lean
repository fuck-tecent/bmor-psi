import Mathlib

theorem Conjectures.Goldbach.RedFourLayerParityOptimum : (by
  classical
  exact
    let law := fun p : ℕ → ℝ => (∀ i ∈ Finset.Icc 1 4, 0 ≤ p i) ∧
      (∑ i ∈ Finset.Icc 1 4, p i) = 1
    let U := fun p : ℕ → ℝ => ∑ i ∈ Finset.Icc 1 4, p i * i
    let V := fun p : ℕ → ℝ => ∑ i ∈ Finset.Icc 1 4, p i * (-1:ℝ)^i
    let W := fun p : ℕ → ℝ => ∑ i ∈ Finset.Icc 1 4, p i * (i.choose 2 : ℝ)
    ∀ p : ℕ → ℝ, law p →
      8*p 1 = 4*W p-10*U p+17-V p ∧
      (p 1 = 0 → p 3 = (1-V p)/2 ∧ p 4 = (2*U p-5+V p)/4) ∧
      IsLeast {x : ℝ | ∃ q : ℕ → ℝ, law q ∧ U q = U p ∧ V q = V p ∧ q 1 = x}
        (max 0 ((5-V p-2*U p)/4))) := by
  classical
  intro law U V W p hp
  have hs : Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) := by decide
  have h : ∀ a, law a ↔ 0 ≤ a 1 ∧ 0 ≤ a 2 ∧ 0 ≤ a 3 ∧ 0 ≤ a 4 ∧
      a 1 + a 2 + a 3 + a 4 = 1 := by
    intro a
    simp [law,hs,add_assoc,and_assoc]
  have u : ∀ a, U a = a 1 + 2*a 2 + 3*a 3 + 4*a 4 := by
    intro a;norm_num [U,hs]; ring
  have v : ∀ a, V a = -a 1 + a 2 - a 3 + a 4 := by
    intro a;norm_num [V,hs]; ring
  have w : W p = p 2 + 3*p 3 + 6*p 4 := by
    norm_num [W,hs,Nat.choose]; ring
  obtain ⟨h1,h2,h3,h4,h5⟩ := (h p).mp hp
  rw [w,u p,v p]
  refine ⟨by linarith,fun he => ⟨by linarith,by linarith⟩,?_,?_⟩
  · let t := min (p 1) (p 4)
    have ht : 0 ≤ t := le_min h1 h4
    let q := fun i : ℕ => if i = 1 ∨ i = 4 then p i - t else p i + t
    refine ⟨q,(h q).mpr ?_,?_,?_,?_⟩
    · norm_num [q]
      exact ⟨min_le_left _ _,by linarith,by linarith,
        min_le_right _ _,by linarith⟩
    · rw [u];norm_num [q];ring
    · rw [v];norm_num [q];ring
    · norm_num [q]
      unfold t
      rcases le_total (p 1) (p 4) with he|he
      · rw [min_eq_left he,max_eq_left (by linarith)];ring
      · rw [min_eq_right he,max_eq_right (by linarith)];linarith
  · rintro x ⟨q,hq,hu,hv,rfl⟩
    obtain ⟨a,_,_,b,c⟩ := (h q).mp hq
    rw [u q] at hu
    rw [v q] at hv
    exact max_le a (by linarith)
