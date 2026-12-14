import Conjectures.Goldbach.Ogp12ErdosDistinct.SheetWeights

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def BoundedNorms (W : Finset (ℤ × ℤ)) (Y T : ℝ) : Prop :=
  ∀ w ∈ W, 0 < rad w ∧ (rad w : ℝ) ≤ Y ∧ tau (rad w) ≤ T

lemma BoundedNorms.mono {W V : Finset (ℤ × ℤ)} {Y T : ℝ} (h : BoundedNorms W Y T) (hs : V ⊆ W) :
    BoundedNorms V Y T := fun w hw => h w (hs hw)

lemma norm_count {W : Finset (ℤ × ℤ)} {Y T : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ T) (hw : BoundedNorms W Y T)
    {q : ℕ} (hq : 0 < q) (he : ∀ w ∈ W, ∀ v ∈ W, Nat.ModEq q (rad w) (rad v)) :
    (W.card : ℝ) ≤ 4 * T * (Y / q + 1) := by
  have hq' : (0 : ℝ) < q := by positivity
  have hsub : (W.image rad).image (· / q) ⊆ range (⌊Y / q⌋₊ + 1) := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right (hw w hw').2.1 hq'.le))))
  have hi : Set.InjOn (fun n : ℕ => n / q) (W.image rad) := by
    intro m hm n hn h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hm
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    exact div_mod_inj h (he w hw v hv)
  have hc : ((W.image rad).card : ℝ) ≤ Y / q + 1 := by
    rw [← card_image_of_injOn hi]
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4 * T))
  rw [card_eq_sum_card_image rad W, Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨w, hwm, rfl⟩ := mem_image.mp hn
  obtain ⟨hp, _, hu⟩ := hw w hwm
  have hs : (W.filter fun v => rad v = rad w) ⊆ JacobiTwoSquaresPort.repTwoSquaresFinset (rad w) :=
    fun _ h => mem_circle.mpr (mem_filter.mp h).2
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (rep_bound hp))).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left hu (by norm_num)

lemma admissible_count {W : Finset (ℤ × ℤ)} {Y T : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ T) (hw : BoundedNorms W Y T)
    {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) (i : ℕ × ℕ) :
    ((W.filter fun w => admissible q c w i).card : ℝ) ≤ 4 * T * (Y / q + 1) := by
  apply norm_count hy ht (hw.mono (filter_subset _ _)) hq
  intro w hw' v hv
  have h₁ := (mem_filter.mp hw').2
  exact Nat.ModEq.cancel_right_of_coprime (unit_of_product hc h₁).2.symm
    (h₁.trans (mem_filter.mp hv).2.symm)

lemma weight_all {X Y T : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ T) {W : Finset (ℤ × ℤ)} (hw : BoundedNorms W Y T)
    {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) {p : ℤ → ℂ} (hp : ∀ w ∈ W, NormalKernel X q w p)
    (t : ℝ × ℝ) (i : ℕ × ℕ) : sheetWeight q c W p t i ≤ 4 * T * (Y / q + 1) := by
  rw [sheetWeight, ← sum_filter]
  refine le_trans ?_ (admissible_count hy ht hw hq hc i)
  exact (sum_le_sum (fun w h => response_le (hp w (mem_filter.mp h).1) t)).trans_eq (by simp)

lemma near_neg {D t : ℝ} : NearInteger D (-t) ↔ NearInteger D t := by
  constructor
  · rintro ⟨a, ha⟩; refine ⟨-a, ?_⟩
    rw [Int.cast_neg, ← neg_sub_neg, neg_neg, abs_sub_comm]; exact ha
  · rintro ⟨a, ha⟩; exact ⟨-a, by rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]; exact ha⟩

lemma near_turn {D : ℝ} {q : ℕ} {w : ℤ × ℤ} {t : ℝ × ℝ} :
    NearInteger D (lineArg q w t) ↔ NearInteger D (q * (t.1 * (turn w).1 + t.2 * (turn w).2)) := by
  rw [lineArg, near_neg, phaseDot, mul_comm t.1, mul_comm t.2]

lemma turn_injective : Function.Injective turn := by
  intro w v h
  simp only [turn, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.2 h.1

def resonant (q c : ℕ) (W : Finset (ℤ × ℤ)) (D : ℝ) (t : ℝ × ℝ) (i : ℕ × ℕ) := by
  classical
  exact W.filter fun w => admissible q c w i ∧ NearInteger D (lineArg q w t)

lemma resonance_bound {W : Finset (ℤ × ℤ)} {N P D : ℝ} (hn : 0 ≤ N) (hp : 0 ≤ P) {q c : ℕ}
    (hq : 0 < q) (hc : c.Coprime q) (t : ℝ × ℝ) (i : ℕ × ℕ)
    (hx : ∀ w ∈ W, ∀ z ∈ W, |((turn w).1 : ℝ) - (turn z).1| ≤ q * N)
    (hy : ∀ w ∈ W, ∀ z ∈ W, |((turn w).2 : ℝ) - (turn z).2| ≤ q * N)
    (h : ¬ longCluster q N P D t.1 t.2) :
    P * (resonant q c W D t i).card ≤ tau q ^ 3 * q * (N + 1) * N := by
  classical
  let S := resonant q c W D t i
  have hs (w : ℤ × ℤ) (hw : w ∈ S) : w ∈ W ∧ admissible q c w i ∧ NearInteger D (lineArg q w t) :=
    mem_filter.mp hw
  by_contra! hlt
  have hn' : 0 ≤ tau q ^ 3 * q * (N + 1) * N := by unfold tau; positivity
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (hn'.trans_lt hlt) hp))
  have hw' := (hs w hw).2.1
  obtain ⟨hu, hv⟩ := unit_of_product hc hw'
  apply h
  refine ⟨rad w, hu, S.image turn, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    exact hx a (hs a ha').1 b (hs b hb').1
  · intro a ha b hb
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    exact hy a (hs a ha').1 b (hs b hb').1
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    rw [← rad_int, rad_turn, Int.natCast_modEq_iff]
    exact Nat.ModEq.cancel_right_of_coprime hv.symm (((hs z hz).2.1).trans hw'.symm)
  · rw [card_image_of_injective _ turn_injective]; exact hlt.le
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    exact near_turn.mp (hs z hz).2.2

lemma weight_near {X D : ℝ} (hx : 1 ≤ X) (hd : 0 < D) (q c : ℕ) {W : Finset (ℤ × ℤ)}
    (hp : ∀ w ∈ W, NormalKernel X q w (bandKernel X D)) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetWeight q c W (bandKernel X D) t i ≤
    (resonant q c W D t i).card + W.card * (1 / X ^ 16) ^ 2 := by
  classical
  have he : ((resonant q c W D t i).card : ℝ) =
      ∑ w ∈ W, if admissible q c w i ∧ NearInteger D (lineArg q w t) then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
  rw [he, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  by_cases ha : admissible q c w i
  · simp only [ha, true_and, ↓reduceIte]
    split
    · exact (response_le (hp w hw) t).trans (le_add_of_nonneg_right (sq_nonneg _))
    next hn => rw [zero_add]; exact pow_le_pow_left₀ (norm_nonneg _) (bandKernel_decay hx hd hn) _
  · simp [ha, sq_nonneg]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
