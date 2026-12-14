import Conjectures.Goldbach.Ogp12ErdosDistinct.LineSpectrum

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def sheetWeight (q c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ) (t : ℝ × ℝ) (i : ℕ × ℕ) :=
  ∑ w ∈ W, if admissible q c w i then response q w p t else 0

def maskCost (q c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) :=
  ∑ w ∈ W, response q w p t * ‖sample (mask q c w f) t‖ ^ 2

theorem maskCost_sheet {q : ℕ} (hq : 0 < q) (c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) :
    (q : ℝ) ^ 2 * ∑ j ∈ grid q, maskCost q c W p f (t + point q j) =
      ∑ i ∈ grid q, sheetWeight q c W p t i * ‖sheetDFT q (sheet q t f) i‖ ^ 2 := by
  unfold maskCost sheetWeight
  simp only [response_sheet hq, sum_mul]
  rw [sum_comm, mul_sum, sum_comm (s := grid q)]
  refine sum_congr rfl fun w _ => ?_
  change (q : ℝ) ^ 2 * (∑ j ∈ grid q, response q w p t * ‖sheet q t (mask q c w f) j‖ ^ 2) = _
  rw [← mul_sum, mul_left_comm, ← sheet_parseval hq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sheet_mask hq c w t hf]; split <;> simp

lemma sheet_bound {q : ℕ} (hq : 0 < q) (c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) {U : ℝ}
    (hu : ∀ i ∈ grid q, sheetWeight q c W p t i ≤ U) :
    ∑ j ∈ grid q, maskCost q c W p f (t + point q j) ≤ U * ∑ j ∈ grid q, ‖sheet q t f j‖ ^ 2 := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp
  rw [maskCost_sheet hq c W p hf, mul_left_comm _ U, ← sheet_parseval hq, mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hu i hi) (sq_nonneg _)

lemma grid_partition {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m) (F : ℝ × ℝ → ℝ) :
    ∑ j ∈ grid m, F (point m j) = ∑ i ∈ grid (m / q), ∑ k ∈ grid q, F (point m i + point q k) := by
  let n := m / q
  have he : n * q = m := Nat.div_mul_cancel hd
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hm hd) hq
  let g (i k : ℕ) := i + n * k
  have hg (i k : ℕ) (hi : i ∈ range n) (hk : k ∈ range q) : g i k ∈ range m := by
    have h₁ := mem_range.mp hi
    have h₂ := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (mem_range.mp hk))
    rw [Nat.mul_succ, he] at h₂
    apply mem_range.mpr; unfold g; omega
  have hi {i j k l : ℕ} (hi : i ∈ range n) (hj : j ∈ range n) (h : g i k = g j l) :
      i = j ∧ k = l := by
    have h' := congrArg (· % n) h
    simp only [g, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] at h'
    subst j
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel h)⟩
  have hpoint (i k : ℕ) : (g i k : ℝ) / m = i / (m : ℝ) + k / (q : ℝ) := by
    have he' : (n : ℝ) * q = m := by exact_mod_cast he
    unfold g; push_cast; field_simp; nlinarith only [congrArg (fun x : ℝ => x * k) he']
  let lift := fun z : (ℕ × ℕ) × ℕ × ℕ => (g z.1.1 z.2.1, g z.1.2 z.2.2)
  let S := grid n ×ˢ grid q
  have hs : Set.MapsTo lift S (grid m) := by
    intro z hz
    obtain ⟨hu, hv⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨hg _ _ (mem_product.mp hu).1 (mem_product.mp hv).1,
      hg _ _ (mem_product.mp hu).2 (mem_product.mp hv).2⟩
  have hinj : Set.InjOn lift S := by
    intro z hz u hu h
    have hz' := mem_product.mp (mem_product.mp hz).1
    have hu' := mem_product.mp (mem_product.mp hu).1
    have h₁ := hi hz'.1 hu'.1 (congrArg Prod.fst h)
    have h₂ := hi hz'.2 hu'.2 (congrArg Prod.snd h)
    exact Prod.ext (Prod.ext h₁.1 h₂.1) (Prod.ext h₁.2 h₂.2)
  have heq : (grid n ×ˢ grid q).image lift = grid m := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ h => hs h))
    rw [card_image_of_injOn hinj]
    simp only [S, grid, card_product, card_range]
    rw [← he]; exact le_of_eq (by ring)
  calc
    _ = ∑ z ∈ grid n ×ˢ grid q, F (point m (lift z)) := by
      rw [← heq, sum_image hinj]
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => congrArg F (Prod.ext ?_ ?_)
      · exact hpoint _ _
      · exact hpoint _ _

theorem maskCost_bound {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m) (c : ℕ)
    (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ) {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite)
    (U : ℝ × ℝ → ℝ) (hu : ∀ t : ℝ × ℝ, ∀ i ∈ grid q, sheetWeight q c W p t i ≤ U t) :
    ∑ j ∈ grid m, maskCost q c W p f (point m j) ≤
      ∑ j ∈ grid m, U (point m j) * ‖sample f (point m j)‖ ^ 2 := by
  rw [grid_partition hm hq hd, grid_partition hm hq hd (fun t => U t * ‖sample f t‖ ^ 2)]
  refine sum_le_sum fun i _ => ?_
  let t := point m i
  have hgrid : (grid q).Nonempty := ⟨(0, 0), mem_product.mpr ⟨mem_range.mpr hq, mem_range.mpr hq⟩⟩
  obtain ⟨k, _, hk⟩ := exists_min_image (grid q) (fun k => U (t + point q k)) hgrid
  have h (j : ℕ × ℕ) (hj : j ∈ grid q) : sheetWeight q c W p t j ≤ U (t + point q k) := by
    simpa only [sheetWeight, response_sheet hq] using hu (t + point q k) j hj
  refine (sheet_bound hq c W p hf t h).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hk j hj) (sq_nonneg _)

theorem packet_weight {X : ℝ} {m q : ℕ} (hm : 2 * ⌊4 * X⌋₊ < m) (hq : 0 < q) (hd : q ∣ m)
    (c : ℕ) {W : Finset (ℤ × ℤ)} (hw : ∀ w ∈ W, 0 < rad w)
    {p : ℤ → ℂ} (hp : ∀ w ∈ W, NormalKernel X q w p)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite)
    (hb : ∀ w ∈ W, boundedMask X q c w (mask q c w f)) (U : ℝ × ℝ → ℝ)
    (hu : ∀ t : ℝ × ℝ, ∀ i ∈ grid q, sheetWeight q c W p t i ≤ U t) :
    (m : ℝ) ^ 2 * ∑ w ∈ W, packetEnergy q c w p f ≤
      ∑ j ∈ grid m, U (point m j) * ‖sample f (point m j)‖ ^ 2 := by
  refine le_trans ?_ (maskCost_bound (by omega : 0 < m) hq hd c W p hf U hu)
  unfold maskCost; rw [mul_sum, sum_comm (s := grid m)]
  exact sum_le_sum fun w h => (packet_samples hq c (hw w h) (hp w h) (hb w h) hm).le

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
