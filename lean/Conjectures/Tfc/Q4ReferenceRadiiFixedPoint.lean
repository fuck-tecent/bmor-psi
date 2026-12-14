import Mathlib

theorem Conjectures.Tfc.Q4ReferenceRadiiFixedPoint : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : E → E) (P : E →L[ℝ] E) (b : E) (D : E → E →L[ℝ] E),
      Function.Injective P →
      ‖P (F b)‖ ≤ 1554 / (10 : ℝ)^18 →
      (∀ x ∈ Metric.closedBall b (1/100),
        HasFDerivAt (fun y => y - P (F y)) (D x) x ∧ ‖D x‖ ≤ 2/5) →
      ∃ x, F x = 0 ∧ ‖x-b‖ < 3 / (10 : ℝ)^15 ∧
        ∀ y ∈ Metric.closedBall b (1/100), F y = 0 → y = x) := by
  classical
  intro E _ _ _ F P b D hP hb hd
  let T (x : E) := x - P (F x)
  let S := Metric.closedBall b (1/100)
  have h0 : b ∈ S := Metric.mem_closedBall_self (by norm_num)
  have hc : ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ (2/5:ℝ) * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall b (1/100:ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := T) (f' := D) (fun z hz => (hd z hz).1.hasFDerivWithinAt)
      (fun z hz => (hd z hz).2) hy hx
  have hr : dist (T b) b ≤ 1554 / (10:ℝ)^18 := by
    simpa [dist_eq_norm,T] using hb
  have hm : Set.MapsTo T S S := by
    intro x hx
    change dist (T x) b ≤ 1/100
    change dist x b ≤ 1/100 at hx
    linarith only [dist_triangle (T x) (T b) b, hc x hx b h0, hx, hr]
  have hcon : ContractingWith (⟨2/5,by norm_num⟩ : NNReal) (hm.restrict T S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => hc _ x.property _ y.property⟩
    exact_mod_cast (show (2/5:ℝ) < 1 by norm_num)
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hcon h0 (edist_ne_top _ _)
  change T x = x at hfix
  refine ⟨x, ?_, ?_, ?_⟩
  · apply hP
    simpa [T] using hfix
  · rw [← dist_eq_norm]
    linarith only [dist_triangle (T x) (T b) b, hc x hx b h0, hr,
      congrArg (fun z => dist z b) hfix]
  · intro y hy hfy
    have hh := hc y hy x hx
    rw [hfix,show T y = y by simp [T,hfy]] at hh
    exact dist_le_zero.mp (by linarith only [hh])
