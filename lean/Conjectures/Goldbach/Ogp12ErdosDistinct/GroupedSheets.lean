import Conjectures.Goldbach.Ogp12ErdosDistinct.LongEnergy

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def joined (h : ℕ) (s t : ℝ × ℝ) := whole (h * (s.1 - t.1)) ∧ whole (h * (s.2 - t.2))

def Friends (q h : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, joined h (point q i) (point q j)

def groupDFT (q : ℕ) (S : Finset (ℕ × ℕ)) := gridDFT S (fun j => -point q j)

theorem group_parseval {q h : ℕ} (hq : 0 < q) {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid q)
    (hg : Friends q h S) (A : ℕ × ℕ → ℂ) :
    ∑ i ∈ grid h, ‖groupDFT q S A i‖ ^ 2 = (h : ℝ) ^ 2 * ∑ j ∈ S, ‖A j‖ ^ 2 := by
  have he : GridSeparated h S (point q) := by
    intro i hi j hj hne
    exact ⟨(hg i hi j hj).1, (hg i hi j hj).2, (grid_separated hq i (hs hi) j (hs hj) hne).2.2⟩
  exact grid_parseval he.neg A

lemma whole.mul_mod {h u v : ℕ} {x : ℝ} (hx : whole (h * x)) (huv : Nat.ModEq h v u) :
    whole (((u : ℝ) - v) * x) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp huv
  have h : (u : ℝ) - v = h * (k : ℝ) := by exact_mod_cast hk
  exact ⟨k * n, by rw [h, Int.cast_mul, ← hn]; ring⟩

lemma whole.add {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x + y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m + n, by push_cast; rfl⟩

lemma wave_translate {x y : ℝ} (h : whole (x - y)) : wave x = wave y := by
  calc
    _ = wave ((x - y) + y) := by rw [sub_add_cancel]
    _ = _ := by rw [wave_add, whole_wave.mp h, one_mul]

lemma group_periodic {q h : ℕ} {S : Finset (ℕ × ℕ)} (hg : Friends q h S) (A : ℕ × ℕ → ℂ)
    {i δ : ℕ × ℕ} (hi : Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2) :
    ‖groupDFT q S A i‖ = ‖groupDFT q S A δ‖ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp [groupDFT, gridDFT]
  let B := fun (i j : ℕ × ℕ) => (i.1 : ℝ) * (-(point q j)).1 + i.2 * (-(point q j)).2
  let t := B i r - B δ r
  have he (j : ℕ × ℕ) (hj : j ∈ S) : gridWave i (-point q j) = wave t * gridWave δ (-point q j) := by
    rw [gridWave, gridWave, ← wave_add]
    apply wave_translate
    have hx := (hg j hj r hr).1.mul_mod hi.1
    have hy := (hg j hj r hr).2.mul_mod hi.2
    convert hx.add hy using 1
    unfold t B; simp only [Prod.fst_neg, Prod.snd_neg]; ring
  have heq : groupDFT q S A i = wave t * groupDFT q S A δ := by
    unfold groupDFT gridDFT; rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [he j hj, mul_left_comm]
  rw [heq, norm_mul, wave_unit, one_mul]

def groupCount (q h c : ℕ) (W : Finset (ℤ × ℤ)) (δ : ℕ × ℕ) :=
  ∑ i ∈ grid q with residue h i = δ, (W.filter fun w => admissible q c w i).card

lemma group_count {q h c : ℕ} (hq : 0 < q) (hh : h ∣ q) (hc : c.Coprime q)
    (W : Finset (ℤ × ℤ)) (δ : ℕ × ℕ) (hδ : δ ∈ grid h) :
    groupCount q h c W δ * h ≤ (W.filter fun w => admissible h c w δ).card * (q.divisors.card ^ 3 * q) := by
  let F := (grid q).filter fun i => residue h i = δ
  have hf (i : ℕ × ℕ) (hi : i ∈ F) : Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2 := by
    have he := (mem_filter.mp hi).2
    exact ⟨(congrArg Prod.fst he).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hδ).1)).symm,
      (congrArg Prod.snd he).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hδ).2)).symm⟩
  let G := fun w => F.filter fun i => admissible q c w i
  have had (w : ℤ × ℤ) {i : ℕ × ℕ} (hi : i ∈ G w) : admissible h c w δ := by
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    have he : Nat.ModEq h (form i.1 i.2) (form δ.1 δ.2) := by
      simpa only [form, one_mul] using ((hf i hi).1.pow 2).add ((hf i hi).2.pow 2)
    exact (he.symm.mul_left (rad w)).trans (ha.of_dvd hh)
  have heq : groupCount q h c W δ = ∑ w ∈ W, (G w).card := by
    unfold groupCount G F
    simpa using (sum_comm (s := (grid q).filter fun i => residue h i = δ) (t := W)
      (f := fun i w => if admissible q c w i then (1 : ℕ) else 0))
  rw [heq, sum_mul, ← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun w _ => ?_
  split
  · exact mask_lifts hq hh hc δ (filter_subset _ _ |>.trans (filter_subset _ _))
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => hf i (mem_filter.mp hi).1)
  next hn =>
    have he : G w = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hi => hn (had w hi)
    simp [he]

def groupCost (q c : ℕ) (W : Finset (ℤ × ℤ)) (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℂ) :=
  ∑ i ∈ grid q, ((W.filter fun w => admissible q c w i).card : ℝ) * ‖groupDFT q S A i‖ ^ 2

theorem group_weight {q h c : ℕ} (hq : 0 < q) (hh : h ∣ q) (hc : c.Coprime q)
    {W : Finset (ℤ × ℤ)} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid q) (hg : Friends q h S)
    (A : ℕ × ℕ → ℂ) {U : ℝ} (hu : ∀ δ ∈ grid h, ((W.filter fun w => admissible h c w δ).card : ℝ) ≤ U) :
    groupCost q c W S A ≤ U * tau q ^ 3 * q * h * ∑ j ∈ S, ‖A j‖ ^ 2 := by
  have hp := Nat.pos_of_dvd_of_pos hh hq
  have hm (i : ℕ × ℕ) (_ : i ∈ grid q) : residue h i ∈ grid h :=
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), mem_range.mpr (Nat.mod_lt _ hp)⟩
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < h)).mp
  rw [show U * tau q ^ 3 * q * h * (∑ j ∈ S, ‖A j‖ ^ 2) * h =
    U * (tau q ^ 3 * q) * ((h : ℝ) ^ 2 * (∑ j ∈ S, ‖A j‖ ^ 2)) by ring,
    ← group_parseval hq hs hg, groupCost, ← sum_fiberwise_of_maps_to hm, sum_mul, mul_sum]
  refine sum_le_sum fun δ hδ => ?_
  let F := (grid q).filter fun i => residue h i = δ
  let C := fun i => ((W.filter fun w => admissible q c w i).card : ℝ)
  have he : ∑ i ∈ F, C i * ‖groupDFT q S A i‖ ^ 2 = (groupCount q h c W δ : ℝ) * ‖groupDFT q S A δ‖ ^ 2 := by
    rw [groupCount, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_filter.mp hi).2
    have he' : Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2 := by
      rw [← hi']; simp [residue, Nat.ModEq]
    rw [group_periodic hg A he']
  rw [he, mul_right_comm]
  have ht : 0 ≤ tau q ^ 3 * q := by unfold tau; positivity
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu δ hδ) ht)
  unfold tau; exact_mod_cast group_count hq hh hc W δ hδ

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
