import Mathlib

lemma layer_key (S : Finset (ℕ × ℕ)) (w c : ℕ × ℕ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * c i) ^ 2 / (∑ i ∈ S, w i) +
        (∑ i ∈ S, w i * (c i - (∑ i ∈ S, w i * c i) / (∑ i ∈ S, w i)) ^ 2) =
      ∑ i ∈ S, w i * (c i) ^ 2 := by
  classical
  set m : ℝ := ∑ i ∈ S, w i with hm
  set b : ℝ := ∑ i ∈ S, w i * c i with hb
  by_cases hm0 : m = 0
  · have hzero : ∀ i ∈ S, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hw i hi)).1 (by rw [← hm]; exact hm0)
    have hb0 : b = 0 := by
      rw [hb]
      exact Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, zero_mul])
    rw [hm0, hb0]
    have h1 : (∑ i ∈ S, w i * (c i - 0 / 0) ^ 2) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, zero_mul])
    have h2 : (∑ i ∈ S, w i * (c i) ^ 2) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, zero_mul])
    rw [h1, h2]
    norm_num
  · have expand : ∀ i ∈ S, w i * (c i - b / m) ^ 2
        = w i * (c i) ^ 2 - 2 * (b / m) * (w i * c i) + (b / m) ^ 2 * w i := by
      intro i hi
      ring
    have hsum : (∑ i ∈ S, w i * (c i - b / m) ^ 2)
        = (∑ i ∈ S, w i * (c i) ^ 2) - 2 * (b / m) * (∑ i ∈ S, w i * c i)
          + (b / m) ^ 2 * (∑ i ∈ S, w i) := by
      rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum, ← hm, ← hb]
    field_simp
    ring

theorem Conjectures.Erdos.SmoothTriplesLayerProjectionIdentity : (by
  classical
  exact ∀ (I : Finset (ℕ × ℕ)) (tag : ℕ × ℕ → ℕ) (w c : ℕ × ℕ → ℝ),
    (∀ i ∈ I, 0 ≤ w i) →
    let A := fun j : ℕ => I.filter (fun i => tag i = j)
    let m := fun j : ℕ => ∑ i ∈ A j, w i
    let b := fun j : ℕ => ∑ i ∈ A j, w i * c i
    (∑ j ∈ I.image tag, (b j) ^ 2 / m j) +
      (∑ i ∈ I, w i * (c i - b (tag i) / m (tag i)) ^ 2) =
      ∑ i ∈ I, w i * (c i) ^ 2) := by
  intro I tag w c hw
  dsimp only
  have hkey : ∀ j ∈ I.image tag,
      (∑ i ∈ I.filter (fun i => tag i = j), w i * c i) ^ 2 /
          (∑ i ∈ I.filter (fun i => tag i = j), w i) +
        (∑ i ∈ I.filter (fun i => tag i = j),
          w i * (c i - (∑ i ∈ I.filter (fun i => tag i = j), w i * c i) /
            (∑ i ∈ I.filter (fun i => tag i = j), w i)) ^ 2) =
        ∑ i ∈ I.filter (fun i => tag i = j), w i * (c i) ^ 2 := by
    intro j hj
    exact layer_key (I.filter (fun i => tag i = j)) w c
      (fun i hi => hw i (Finset.mem_filter.1 hi).1)
  have hfib : (∑ j ∈ I.image tag, ∑ i ∈ I.filter (fun i => tag i = j),
        w i * (c i - (∑ k ∈ I.filter (fun k => tag k = j), w k * c k) /
          (∑ k ∈ I.filter (fun k => tag k = j), w k)) ^ 2) =
      ∑ i ∈ I, w i * (c i - (∑ k ∈ I.filter (fun k => tag k = tag i), w k * c k) /
          (∑ k ∈ I.filter (fun k => tag k = tag i), w k)) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := I) (t := I.image tag) (g := tag)
      (f := fun i => w i * (c i - (∑ k ∈ I.filter (fun k => tag k = tag i), w k * c k) /
          (∑ k ∈ I.filter (fun k => tag k = tag i), w k)) ^ 2)
      (fun i hi => Finset.mem_image_of_mem tag hi)]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    have ht : tag i = j := (Finset.mem_filter.1 hi).2
    rw [ht]
  have hfib2 : (∑ j ∈ I.image tag, ∑ i ∈ I.filter (fun i => tag i = j),
        w i * (c i) ^ 2) = ∑ i ∈ I, w i * (c i) ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (s := I) (t := I.image tag) (g := tag)
      (f := fun i => w i * (c i) ^ 2) (fun i hi => Finset.mem_image_of_mem tag hi)
  rw [← hfib, ← Finset.sum_add_distrib, ← hfib2]
  apply Finset.sum_congr rfl
  intro j hj
  exact hkey j hj
