import Mathlib

open MeasureTheory Metric

theorem Conjectures.Erdos.Cn1084Capacity : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let R := fun m : ℕ => ((m : ℝ)^(1/(d : ℝ)) - 1)/2
    ∀ m : ℕ, 1 ≤ m → ∀ (A : Finset E), sep A → ∀ z : E,
      (A.filter (fun x => dist x z ≤ R m)).card ≤ m) := by
  classical
  intro d hd E sep R m hm A hA z
  let S := A.filter (fun x => dist x z ≤ R m)
  let B := fun x : E => ball x (1/2)
  let t := (m : ℝ)^(1/(d : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hdis : Set.PairwiseDisjoint (↑S) B := by
    intro x hx y hy hxy
    have h := hA x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    apply Set.disjoint_left.mpr
    intro u hu hv
    have h₁ : dist u x < 1/2 := hu
    have h₂ : dist u y < 1/2 := hv
    linarith [dist_triangle_left x y u]
  have hsub : (⋃ x ∈ S, B x) ⊆ ball z (t * (1/2)) := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.mp hu
    have h : dist u x < 1/2 := hux
    have hz : dist x z ≤ (t-1)/2 := (Finset.mem_filter.mp hx).2
    exact mem_ball.mpr (by linarith [dist_triangle u x z])
  have hvol := measureReal_mono (μ := volume) hsub
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun x _ => measure_ball_lt_top.ne)] at hvol
  have hB (x : E) : volume.real (B x) = volume.real (B 0) :=
    Measure.addHaar_real_ball_center volume x _
  have ht' : t ^ d = (m : ℝ) := by
    unfold t
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have hbig : volume.real (ball z (t * (1/2))) = (m : ℝ) * volume.real (B 0) := by
    rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume z ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    change (t ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) * _ = _
    rw [finrank_euclideanSpace_fin, ht']
    rfl
  rw [hbig, Finset.sum_congr rfl (fun x _ => hB x), Finset.sum_const, nsmul_eq_mul] at hvol
  have hp : 0 < volume.real (B 0) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0:ℝ) < 1/2)).ne'
      measure_ball_lt_top.ne
  exact_mod_cast le_of_mul_le_mul_right hvol hp
