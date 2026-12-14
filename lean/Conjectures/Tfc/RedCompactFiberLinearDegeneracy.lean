import Mathlib

open Metric

set_option maxHeartbeats 600000 in
theorem Conjectures.Tfc.RedCompactFiberLinearDegeneracy : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ Z : Set (ℝ × E), IsCompact Z →
    ∀ F : ℝ → E → E, ∀ L : ℝ × E → E →L[ℝ] E,
      Continuous L → (∀ t x, HasFDerivAt (F t) (L (t,x)) x) →
      (∀ z ∈ Z, F z.1 z.2 = 0) →
      (∀ n : ℕ, ∃ t : ℝ, ∃ S : Finset E, n < S.card ∧ ∀ x ∈ S, (t,x) ∈ Z) →
      ∃ z ∈ Z, ∀ c : ℝ, 0 < c → ∃ v : E, ‖L z v‖ < c * ‖v‖) := by
  classical
  intro E _ _ _ Z hZ F L hc hd hz hm
  by_contra! h
  have hloc (z : Z) : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ∀ x y : E,
      (t,x) ∈ Z → (t,y) ∈ Z → (t,x) ∈ ball z.val r → (t,y) ∈ ball z.val r → x = y := by
    obtain ⟨c,hc',hb⟩ := h z z.property
    obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z.val))
      (c/2) (by positivity)
    refine ⟨r,hr,?_⟩
    intro t x y hx hy hxr hyr
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hxr hyr
    have hu (u : E) (hu : u ∈ ball z.val.2 r) : ‖L z.val - L (t,u)‖ ≤ c/2 := by
      rw [← dist_eq_norm,dist_comm]
      exact (he (by rw [Prod.dist_eq]; exact max_lt hxr.1 hu)).le
    have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := (⇑(L z.val) - F t)) (f' := fun u => L z.val - L (t,u))
      (fun u _ => ((L z.val).hasFDerivAt.sub (hd t u)).hasFDerivWithinAt)
      hu (convex_ball _ _) (mem_ball.mpr hxr.2) (mem_ball.mpr hyr.2)
    have hx0 : F t x = 0 := hz (t,x) hx
    have hy0 : F t y = 0 := hz (t,y) hy
    simp only [Pi.sub_apply,hx0,hy0,sub_zero,← map_sub] at hh
    by_contra hne
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    nlinarith [hb (y-x)]
  choose r hr huniq using hloc
  obtain ⟨T,hT⟩ := hZ.elim_finite_subcover (fun z : Z => ball z.val (r z))
    (fun _ => isOpen_ball) (fun z hz' => Set.mem_iUnion.mpr
      ⟨⟨z,hz'⟩,mem_ball_self (hr _)⟩)
  obtain ⟨t,S,hcard,hs⟩ := hm T.card
  have hh (x : E) (hx : x ∈ S) : ∃ z ∈ T, (t,x) ∈ ball z.val (r z) :=
    by
      obtain ⟨z,hz',hu⟩ := Set.mem_iUnion₂.mp (hT (hs x hx))
      exact ⟨z,hz',hu⟩
  let pick (x : E) (hx : x ∈ S) := (hh x hx).choose
  have hp (x : E) (hx : x ∈ S) := (hh x hx).choose_spec
  apply hcard.not_ge
  rw [← Finset.card_attach]
  exact Finset.card_le_card_of_injOn (s := S.attach) (t := T) (fun x => pick x x.property)
    (fun x _ => (hp x x.property).1) (by
      intro x _ y _ he
      change pick x x.property = pick y y.property at he
      apply Subtype.ext
      apply huniq (pick y y.property) t _ _ (hs x x.property) (hs y y.property)
      · rw [← he]; exact (hp x x.property).2
      exact (hp y y.property).2)
