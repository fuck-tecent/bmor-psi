import Mathlib

theorem Conjectures.TwinPrimes.LeaveOneOutConvexEnvelope : (by
  classical
  exact
    ∀ K : ℝ, 0 < K →
    let f := fun x : ℝ => x*min K x
    let g := fun x : ℝ => if x ≤ K/2 then x^2 else K*x-K^2/4
    let ok := fun u : ℝ → ℝ => ConvexOn ℝ (Set.Ici 0) u ∧ ∀ x, 0 ≤ x → u x ≤ f x
    let bound := fun (k : ℕ) (c : ℝ) => ∀ m : ℕ, k ≤ m →
     ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i) →
     let x := (∑ i, a i)/m
     (m:ℝ)*g x ≤ (∑ i, a i * min K (x-a i/m)) + c*(∑ i, (a i)^2)/m
    ok g ∧ (∀ u, ok u → ∀ x, 0 ≤ x → u x ≤ g x) ∧
    bound 1 1 ∧ (∀ c : ℝ, c < 1 → ¬ bound 2 c)) := by
  classical
  intro K hK f g ok bound
  have minor : ∀ x, 0 ≤ x → g x ≤ f x := by
    intro x hx
    dsimp [g, f]
    split
    · rename_i h
      rw [min_eq_right (show x ≤ K by linarith)]
      exact le_of_eq (pow_two x)
    · rcases le_total K x with h | h
      · rw [min_eq_left h]
        nlinarith [sq_nonneg K]
      · rw [min_eq_right h]
        nlinarith [sq_nonneg (x - K/2)]
  have support : ∀ z : ℝ, ∃ t : ℝ, g z = 2*t*z-t^2 ∧
      ∀ x : ℝ, 2*t*x-t^2 ≤ g x := by
    intro z
    have aux : ∀ t : ℝ, t ≤ K/2 → ∀ x : ℝ, 2*t*x-t^2 ≤ g x := by
      intro t ht x
      dsimp [g]
      split
      · nlinarith [sq_nonneg (x-t)]
      · rename_i h
        nlinarith [sq_nonneg (K/2-t),
          mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_ge h))]
    by_cases hz : z ≤ K/2
    · refine ⟨z, ?_, aux z hz⟩
      dsimp [g]
      rw [ite_eq_left hz]
      ring
    · refine ⟨K/2, ?_, aux _ le_rfl⟩
      dsimp [g]
      rw [ite_eq_right hz]
      ring
  refine ⟨⟨⟨convex_Ici _, ?_⟩, minor⟩, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    obtain ⟨t, ht, hl⟩ := support (a*x+b*y)
    rw [ht]
    nlinarith only [mul_le_mul_of_nonneg_left (hl x) ha,
      mul_le_mul_of_nonneg_left (hl y) hb,
      congrArg (fun s : ℝ => s*t^2) hab]
  · intro u hu x hx
    rcases hu with ⟨hc, hf⟩
    dsimp [g]
    split
    · rename_i h
      have hh := hf x hx
      dsimp [f] at hh
      rw [min_eq_right (show x ≤ K by linarith)] at hh
      nlinarith
    · rename_i h
      by_contra! hbad
      let d := u x - (K*x-K^2/4)
      have hd : 0 < d := sub_pos.mpr hbad
      let b := d / (d + K^2/4)
      have hp : 0 < d + K^2/4 := add_pos_of_pos_of_nonneg hd (by positivity)
      have hb : 0 < b := div_pos hd hp
      have hb1 : b ≤ 1 := by
        apply (div_le_iff₀ hp).2
        nlinarith [sq_nonneg K]
      have he : b * (d + K^2/4) = d := div_mul_cancel₀ _ hp.ne'
      let y := (x - (1-b)*(K/2))/b
      have hy : 0 ≤ y := by
        refine div_nonneg ?_ hb.le
        nlinarith [mul_pos hb hK]
      have eq : (1-b)*(K/2)+b*y = x := by
        dsimp [y]
        rw [mul_div_cancel₀ _ hb.ne']
        ring
      have hk : 0 ≤ K/2 := by positivity
      have hh := hc.2 (show K/2 ∈ Set.Ici (0 : ℝ) from hk)
        (show y ∈ Set.Ici (0 : ℝ) from hy)
        (sub_nonneg.mpr hb1) hb.le (sub_add_cancel 1 b)
      simp only [smul_eq_mul, eq] at hh
      have h1 : u (K/2) ≤ K/2*(K/2) :=
        (hf _ hk).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hk)
      have h2 : u y ≤ y*K :=
        (hf _ hy).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hy)
      have hu' : u x ≤ (1-b)*(K/2*(K/2))+b*(y*K) :=
        hh.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb1))
          (mul_le_mul_of_nonneg_left h2 hb.le))
      have hd' : d = u x - (K*x-K^2/4) := rfl
      nlinarith only [hu', hd', he, mul_pos hb hd,
        congrArg (fun s : ℝ => K*s) eq]
  · intro m hm a ha x
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hx : 0 ≤ x := div_nonneg (Finset.sum_nonneg fun i _ => ha i) hm'.le
    have he : (m : ℝ) * x = ∑ i, a i := mul_div_cancel₀ _ hm'.ne'
    calc
      (m : ℝ)*g x ≤ (m : ℝ)*(x*min K x) :=
        mul_le_mul_of_nonneg_left (minor x hx) hm'.le
      _ = ∑ i, a i * min K x := by rw [← mul_assoc, he, Finset.sum_mul]
      _ ≤ ∑ i, (a i * min K (x-a i/m) + (a i)^2/m) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : min K x ≤ min K (x-a i/m) + a i/m := by
          apply sub_le_iff_le_add.mp
          exact le_min (by linarith [min_le_left K x, div_nonneg (ha i) hm'.le])
            (sub_le_sub (min_le_right K x) le_rfl)
        refine (mul_le_mul_of_nonneg_left hi (ha i)).trans_eq ?_
        ring
      _ = _ := by rw [Finset.sum_add_distrib, one_mul, Finset.sum_div]
  · intro c hc hb
    have hh := hb 2 le_rfl (fun i => if i = 0 then K else 0) (by
      intro i
      split <;> linarith)
    simp [g, min_eq_right hK.le] at hh
    nlinarith [mul_pos (sub_pos.mpr hc) (sq_pos_of_pos hK)]
