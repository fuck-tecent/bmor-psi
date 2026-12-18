import Mathlib

private noncomputable def stepS (a x y z : ℝ) := x + (y+z+(a-3)*x-x^2)/5

private lemma monoS {a x y z X Y Z : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) (hX : X ≤ 1) :
    stepS a x y z ≤ stepS a X Y Z := by
  unfold stepS
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ a+2-X-x by linarith)]

private lemma solveS (n j : ℕ) (hj : 30 ≤ j) (hn : j+60 < n)
    (g : ℕ → ℝ) (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 2)
    (h₁ : g j = 2) (h₂ : g (j+30) = 2) :
    ∃ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i < n, u ((i+30) % n)+u ((i+n-30) % n)+(g i-3)*u i-(u i)^2 = 0) ∧
      ∃ i < n, 1/4 ≤ u i := by
  let p := fun i : ℕ => (i+30) % n
  let q := fun i : ℕ => (i+n-30) % n
  let T : (ℕ → Set.Icc (0:ℝ) 1) →o (ℕ → Set.Icc (0:ℝ) 1) :=
    { toFun := fun u i => ⟨stepS (g i) (u i) (u (p i)) (u (q i)), by
        constructor
        · exact le_trans (show 0 ≤ stepS (g i) 0 0 0 by simp [stepS])
            (monoS (hg i).1 (u i).2.1 (u (p i)).2.1 (u (q i)).2.1 (u i).2.2)
        · exact le_trans (monoS (hg i).1 (u i).2.2 (u (p i)).2.2 (u (q i)).2.2 le_rfl)
            (show stepS (g i) 1 1 1 ≤ 1 by unfold stepS; linarith [(hg i).2])⟩
      monotone' := fun u v huv i =>
        monoS (hg i).1 (huv i) (huv (p i)) (huv (q i)) (v i).2.2 }
  let s : ℕ → Set.Icc (0:ℝ) 1 := fun i =>
    if i = j ∨ i = j+30 then ⟨1/4, by constructor <;> norm_num⟩
    else if i = j-30 ∨ i = j+60 then ⟨1/16, by constructor <;> norm_num⟩
    else ⟨0, by constructor <;> norm_num⟩
  have hp (i k : ℕ) (e : i+30 = k) (b : k < n) : p i = k := by
    simp [p, e, Nat.mod_eq_of_lt b]
  have hq (i k : ℕ) (e : k+30 = i) (b : k < n) : q i = k := by
    unfold q
    rw [show i+n-30 = k+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b]
  have sa : (s j : ℝ) = 1/4 := by simp [s]
  have sb : (s (j+30) : ℝ) = 1/4 := by simp [s]
  have sc : (s (j-30) : ℝ) = 1/16 := by
    simp [s, show j-30 ≠ j by omega, show j-30 ≠ j+30 by omega]
  have sd : (s (j+60) : ℝ) = 1/16 := by simp [s]
  have hs : s ≤ T s := by
    intro i
    change (s i : ℝ) ≤ stepS (g i) (s i) (s (p i)) (s (q i))
    unfold stepS
    by_cases h : i = j ∨ i = j+30
    · rcases h with e | e <;> subst i
      · rw [h₁, hp j (j+30) rfl (by omega), hq j (j-30) (by omega) (by omega), sa, sb, sc]
        norm_num
      · rw [h₂, hp (j+30) (j+60) (by omega) (by omega), hq (j+30) j rfl (by omega), sb, sd, sa]
        norm_num
    by_cases k : i = j-30 ∨ i = j+60
    · rcases k with rfl | rfl
      · rw [hp (j-30) j (by omega) (by omega), sc, sa]
        linarith [(hg (j-30)).1, (s (q (j-30))).2.1]
      · rw [hq (j+60) (j+30) (by omega) (by omega), sd, sb]
        linarith [(hg (j+60)).1, (s (p (j+60))).2.1]
    rw [show (s i : ℝ) = 0 by simp [s, h, k]]
    linarith [(s (p i)).2.1, (s (q i)).2.1]
  refine ⟨fun i => T.gfp i, fun i _ => (T.gfp i).2, ?_, j, by omega, le_trans sa.ge (T.le_gfp hs j)⟩
  · intro i _
    have e := congrArg Subtype.val (congrFun T.map_gfp i)
    change stepS (g i) (T.gfp i) (T.gfp (p i)) (T.gfp (q i)) = (T.gfp i : ℝ) at e
    unfold stepS p q at e
    linarith


theorem Conjectures.Goldbach.Gs05SurvivingSeed : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; ∀ n : ℕ, 65536 ≤ n → Even n → let P := (Finset.Ico 3 n).filter Nat.Prime; let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℝ)+(if n-i ∈ P then 1 else 0 : ℝ); 5 ≤ ((Finset.range n).filter (fun j => 30 ≤ j ∧ j+60 < n ∧ h j = 2 ∧ h (j+30) = 2)).card → ∀ B : Finset ℕ, B.card ≤ 2 → let g := fun i => if i ∈ B then (0:ℝ) else h i; ∃ u : ℕ → ℝ, (∀ i < n, u i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i < n, D (g i) (u i) (u ((i+30) % n)) (u ((i+n-30) % n)) = 0) ∧ ∃ i < n, 1/4 ≤ u i) := by
  classical
  intro D n _ _ P h H B hB g
  let A := (Finset.range n).filter (fun j => 30 ≤ j ∧ j+60 < n ∧ h j = 2 ∧ h (j+30) = 2)
  let C := B.image (fun i => i-30)
  have ht : ¬ A ⊆ B ∪ C := by
    intro sub
    have hc : C.card ≤ B.card := Finset.card_image_le
    have ha := (Finset.card_le_card sub).trans (Finset.card_union_le B C)
    change 5 ≤ A.card at H
    omega
  obtain ⟨j, hj, out⟩ := Finset.not_subset.mp ht
  obtain ⟨_, lo, hi, a, b⟩ := Finset.mem_filter.mp hj
  have l : j ∉ B := fun e => out (Finset.mem_union_left _ e)
  have r : j+30 ∉ B := fun e => out (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j+30, e, by omega⟩))
  apply solveS n j lo hi g _ (by simp [g, l, a]) (by simp [g, r, b])
  intro i
  simp only [g, h, Set.mem_Icc]
  split_ifs <;> norm_num
