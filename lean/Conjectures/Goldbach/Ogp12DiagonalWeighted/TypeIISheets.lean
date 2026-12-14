import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIGrid
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIILongCover

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Matrix
open scoped Classical
noncomputable section

-- Section 1: Sheet weights and grid partition for a fixed quadruple Q

def sheetWeightQ (Q : FormQuad) (q c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    (t : ℝ × ℝ) (i : ℕ × ℕ) : ℝ :=
  ∑ w ∈ W, if admissibleQ Q q c w i then responseQ Q.2.2.2 q w p t else 0

def maskCostQ (Q : FormQuad) (q c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) : ℝ :=
  ∑ w ∈ W, responseQ Q.2.2.2 q w p t * ‖sample (maskQ Q q c w f) t‖ ^ 2

theorem maskCost_sheet_Q {a b : ℤ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {q : ℕ} (hq : 0 < q) (c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) :
    (q : ℝ) ^ 2 * ∑ j ∈ grid q, maskCostQ Q q c W p f (t + point q j) =
      ∑ i ∈ grid q, sheetWeightQ Q q c W p t i * ‖sheetDFT q (sheetQ q t f) i‖ ^ 2 := by
  unfold maskCostQ sheetWeightQ
  simp only [responseQ_sheet Q.2.2.2 hq, sum_mul]
  rw [sum_comm, mul_sum, sum_comm (s := grid q)]
  refine sum_congr rfl fun w _ => ?_
  change (q : ℝ) ^ 2 * (∑ j ∈ grid q, responseQ Q.2.2.2 q w p t *
    ‖sheetQ q t (maskQ Q q c w f) j‖ ^ 2) = _
  rw [← mul_sum, mul_left_comm, ← sheet_parseval hq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sheet_mask_Q hA hq c w t hf]; split <;> simp

lemma sheet_bound_Q {a b : ℤ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {q : ℕ} (hq : 0 < q) (c : ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) {U : ℝ}
    (hu : ∀ i ∈ grid q, sheetWeightQ Q q c W p t i ≤ U) :
    ∑ j ∈ grid q, maskCostQ Q q c W p f (t + point q j) ≤
      U * ∑ j ∈ grid q, ‖sheetQ q t f j‖ ^ 2 := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp
  rw [maskCost_sheet_Q hA hq c W p hf, mul_left_comm _ U, ← sheet_parseval hq, mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hu i hi) (sq_nonneg _)

lemma grid_partition {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m) (F : ℝ × ℝ → ℝ) :
    ∑ j ∈ grid m, F (point m j) =
      ∑ i ∈ grid (m / q), ∑ k ∈ grid q, F (point m i + point q k) := by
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

theorem maskCost_bound_Q {a b : ℤ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hd : q ∣ m) (c : ℕ)
    (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ) {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite)
    (U : ℝ × ℝ → ℝ) (hu : ∀ t : ℝ × ℝ, ∀ i ∈ grid q, sheetWeightQ Q q c W p t i ≤ U t) :
    ∑ j ∈ grid m, maskCostQ Q q c W p f (point m j) ≤
      ∑ j ∈ grid m, U (point m j) * ‖sample f (point m j)‖ ^ 2 := by
  rw [grid_partition hm hq hd, grid_partition hm hq hd (fun t => U t * ‖sample f t‖ ^ 2)]
  refine sum_le_sum fun i _ => ?_
  let t := point m i
  have hgrid : (grid q).Nonempty := ⟨(0, 0), mem_product.mpr ⟨mem_range.mpr hq, mem_range.mpr hq⟩⟩
  obtain ⟨k, _, hk⟩ := exists_min_image (grid q) (fun k => U (t + point q k)) hgrid
  have h (j : ℕ × ℕ) (hj : j ∈ grid q) : sheetWeightQ Q q c W p t j ≤ U (t + point q k) := by
    simpa only [sheetWeightQ, responseQ_sheet Q.2.2.2 hq] using hu (t + point q k) j hj
  refine (sheet_bound_Q hA hq c W p hf t h).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hk j hj) (sq_nonneg _)

theorem packet_weight_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X : ℝ} {m q : ℕ} (hm : 4 * ⌊4 * X⌋₊ < m) (hq : 0 < q) (hd : q ∣ m)
    (c : ℕ) {W : Finset (ℤ × ℤ)} (hw : ∀ w ∈ W, 0 < radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : ∀ w ∈ W, NormalKernelQ b Q X q w p)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite)
    (hbnd : ∀ w ∈ W, boundedMaskQ Q X q c w (maskQ Q q c w f)) (U : ℝ × ℝ → ℝ)
    (hu : ∀ t : ℝ × ℝ, ∀ i ∈ grid q, sheetWeightQ Q q c W p t i ≤ U t) :
    (m : ℝ) ^ 2 * ∑ w ∈ W, packetEnergyQ Q q c w p f ≤
      ∑ j ∈ grid m, U (point m j) * ‖sample f (point m j)‖ ^ 2 := by
  refine le_trans ?_ (maskCost_bound_Q hA (by omega : 0 < m) hq hd c W p hf U hu)
  unfold maskCostQ; rw [mul_sum, sum_comm (s := grid m)]
  exact sum_le_sum fun w h =>
    (packet_samples_Q ha hb hab hA hB hQ c (hw w h) (hp w h) (hbnd w h) hm).le

-- Section 2: Norm classes and resonant directions for a fixed quadruple Q

def repConst (a b : ℕ) : ℝ := 56 * ((a * b : ℕ) : ℝ) ^ 3

lemma repConst_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < repConst a b := by
  unfold repConst; positivity

def BoundedNormsQ (Q : FormQuad) (W : Finset (ℤ × ℤ)) (Y T : ℝ) : Prop :=
  ∀ w ∈ W, 0 < radForm Q.2.1 w ∧ (radForm Q.2.1 w : ℝ) ≤ Y ∧ tau (radForm Q.2.1 w) ≤ T

lemma BoundedNormsQ.mono {Q : FormQuad} {W V : Finset (ℤ × ℤ)} {Y T : ℝ}
    (h : BoundedNormsQ Q W Y T) (hs : V ⊆ W) : BoundedNormsQ Q V Y T :=
  fun w hw => h w (hs hw)

lemma norm_count_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {W : Finset (ℤ × ℤ)} {Y T : ℝ} (hy : 0 ≤ Y) (_ht : 0 ≤ T) (hw : BoundedNormsQ Q W Y T)
    {q : ℕ} (hq : 0 < q)
    (he : ∀ w ∈ W, ∀ v ∈ W, Nat.ModEq q (radForm Q.2.1 w) (radForm Q.2.1 v)) :
    (W.card : ℝ) ≤ repConst a b * T ^ 2 * (Y / q + 1) := by
  have hq' : (0 : ℝ) < q := by positivity
  have hrc : 0 ≤ repConst a b := (repConst_pos ha hb).le
  have hsub : (W.image (radForm Q.2.1)).image (· / q) ⊆ range (⌊Y / q⌋₊ + 1) := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hr
    obtain ⟨w, hw', rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right (hw w hw').2.1 hq'.le))))
  have hi : Set.InjOn (fun n : ℕ => n / q) (W.image (radForm Q.2.1)) := by
    intro m hm n hn h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hm
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    exact div_mod_inj h (he w hw v hv)
  have hc : ((W.image (radForm Q.2.1)).card : ℝ) ≤ Y / q + 1 := by
    rw [← card_image_of_injOn hi]
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ repConst a b * T ^ 2))
  rw [card_eq_sum_card_image (radForm Q.2.1) W, Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨w, hwm, rfl⟩ := mem_image.mp hn
  obtain ⟨hp, _, hu⟩ := hw w hwm
  have hs : (W.filter fun v => radForm Q.2.1 v = radForm Q.2.1 w) ⊆
      (discQ Q.2.1 (radForm Q.2.1 w)).filter fun v => radForm Q.2.1 v = radForm Q.2.1 w := by
    intro v hv
    have heq := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨(mem_discQ hB).mpr (by rw [Nat.floor_natCast, heq]), heq⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (rep_bound_form ha hb hB hp))).trans ?_
  have hcast : ((56 * (a * b) ^ 3 * (radForm Q.2.1 w).divisors.card ^ 2 : ℕ) : ℝ) =
      repConst a b * (tau (radForm Q.2.1 w)) ^ 2 := by
    unfold repConst tau; push_cast; ring
  rw [hcast]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold tau; positivity) hu 2) hrc

lemma admissible_count_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {W : Finset (ℤ × ℤ)} {Y T : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ T) (hw : BoundedNormsQ Q W Y T)
    {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) (i : ℕ × ℕ) :
    ((W.filter fun w => admissibleQ Q q c w i).card : ℝ) ≤
      repConst a b * T ^ 2 * (Y / q + 1) := by
  apply norm_count_Q ha hb hB hy ht (hw.mono (filter_subset _ _)) hq
  intro w hw' v hv
  have h₁ := (mem_filter.mp hw').2
  exact Nat.ModEq.cancel_right_of_coprime (unit_of_product hc h₁).2.symm
    (h₁.trans (mem_filter.mp hv).2.symm)

lemma weight_all_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X Y T : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ T) {W : Finset (ℤ × ℤ)} (hw : BoundedNormsQ Q W Y T)
    {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q)
    {p : ℤ → ℂ} (hp : ∀ w ∈ W, NormalKernelQ b Q X q w p)
    (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetWeightQ Q q c W p t i ≤ repConst a b * T ^ 2 * (Y / q + 1) := by
  rw [sheetWeightQ, ← sum_filter]
  refine le_trans ?_ (admissible_count_Q ha hb hB hy ht hw hq hc i)
  exact (sum_le_sum (fun w h => responseQ_le (hp w (mem_filter.mp h).1) t)).trans_eq (by simp)

lemma near_neg {D t : ℝ} : NearInteger D (-t) ↔ NearInteger D t := by
  constructor
  · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩
    rw [Int.cast_neg, ← neg_sub_neg, neg_neg, abs_sub_comm]; exact hk
  · rintro ⟨k, hk⟩; exact ⟨-k, by rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]; exact hk⟩

lemma near_turn_Q {D : ℝ} {C : Matrix (Fin 2) (Fin 2) ℤ} {q : ℕ} {w : ℤ × ℤ} {t : ℝ × ℝ} :
    NearInteger D (lineArgQ C q w t) ↔
      NearInteger D (q * (t.1 * (turnQ C w).1 + t.2 * (turnQ C w).2)) := by
  rw [lineArgQ, near_neg, phaseDot, mul_comm t.1, mul_comm t.2]

def resonantQ (Q : FormQuad) (q c : ℕ) (W : Finset (ℤ × ℤ)) (D : ℝ)
    (t : ℝ × ℝ) (i : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  W.filter fun w => admissibleQ Q q c w i ∧ NearInteger D (lineArgQ Q.2.2.2 q w t)

lemma resonance_bound_Q {a b : ℕ} {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {W : Finset (ℤ × ℤ)} {N P D : ℝ} (hn : 0 ≤ N) (hp : 0 ≤ P) {q c : ℕ}
    (hq : 0 < q) (hc : c.Coprime q) (t : ℝ × ℝ) (i : ℕ × ℕ)
    (hx : ∀ w ∈ W, ∀ z ∈ W, |((turnQ Q.2.2.2 w).1 : ℝ) - (turnQ Q.2.2.2 z).1| ≤ q * N)
    (hy : ∀ w ∈ W, ∀ z ∈ W, |((turnQ Q.2.2.2 w).2 : ℝ) - (turnQ Q.2.2.2 z).2| ≤ q * N)
    (h : ¬ longClusterQ Q q N P D t.1 t.2) :
    P * (resonantQ Q q c W D t i).card ≤ tau q ^ 3 * q * (N + 1) * N := by
  let S := resonantQ Q q c W D t i
  have hs (w : ℤ × ℤ) (hw : w ∈ S) :
      w ∈ W ∧ admissibleQ Q q c w i ∧ NearInteger D (lineArgQ Q.2.2.2 q w t) :=
    mem_filter.mp hw
  by_contra! hlt
  have hn' : 0 ≤ tau q ^ 3 * q * (N + 1) * N := by unfold tau; positivity
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (hn'.trans_lt hlt) hp))
  have hw' := (hs w hw).2.1
  obtain ⟨hu, hv⟩ := unit_of_product hc hw'
  apply h
  refine ⟨radForm Q.2.1 w, hu, S,
    fun z hz u hu' => hx z (hs z hz).1 u (hs u hu').1,
    fun z hz u hu' => hy z (hs z hz).1 u (hs u hu').1,
    ?_, hlt.le,
    fun z hz => near_turn_Q.mp (hs z hz).2.2⟩
  intro z hz
  rw [← radForm_int hB z, Int.natCast_modEq_iff]
  exact Nat.ModEq.cancel_right_of_coprime hv.symm (((hs z hz).2.1).trans hw'.symm)

lemma weight_near_Q {b : ℕ} {Q : FormQuad} {X D : ℝ} (hx : 1 ≤ X) (hd : 0 < D)
    (q c : ℕ) {W : Finset (ℤ × ℤ)}
    (hp : ∀ w ∈ W, NormalKernelQ b Q X q w (bandKernel X D)) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetWeightQ Q q c W (bandKernel X D) t i ≤
      (resonantQ Q q c W D t i).card + W.card * (1 / X ^ 16) ^ 2 := by
  have he : ((resonantQ Q q c W D t i).card : ℝ) =
      ∑ w ∈ W, if admissibleQ Q q c w i ∧ NearInteger D (lineArgQ Q.2.2.2 q w t)
        then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
  rw [he, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  by_cases ha : admissibleQ Q q c w i
  · simp only [ha, true_and, ↓reduceIte]
    split
    · exact (responseQ_le (hp w hw) t).trans (le_add_of_nonneg_right (sq_nonneg _))
    next hn =>
      rw [zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (bandKernel_decay hx hd hn) _
  · simp [ha, sq_nonneg]

-- Section 3: Long-range packet energy for a fixed quadruple Q

lemma turnQ_coords {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {Y : ℝ} {w : ℤ × ℤ} (hw : (radForm Q.2.1 w : ℝ) ≤ Y) :
    |((turnQ Q.2.2.2 w).1 : ℝ)| ≤ Real.sqrt (2 * (b : ℝ) * Y) ∧
    |((turnQ Q.2.2.2 w).2 : ℝ)| ≤ Real.sqrt (2 * (b : ℝ) * Y) := by
  have hT := (quadruple_identities (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hab) hQ).2.2.2 (vec2 (0, 0)) (vec2 w) 0 0 |>.1
  have hvec : vec2 (turnQ Q.2.2.2 w) = (JMat * Q.2.2.2).mulVec (vec2 w) := by
    simp [turnQ, vec2_vecToPair]
  have hsqZ : (turnQ Q.2.2.2 w).1 ^ 2 + (turnQ Q.2.2.2 w).2 ^ 2 ≤
      2 * ((b : ℤ) * quadForm Q.2.1 (vec2 w)) := by
    have h1 := isReduced_sq_le hA (vec2 (turnQ Q.2.2.2 w))
    have h2 : quadForm Q.1 (vec2 (turnQ Q.2.2.2 w)) = (b : ℤ) * quadForm Q.2.1 (vec2 w) := by
      rw [hvec, hT]
    rw [h2] at h1
    simpa [vec2] using h1
  have hsqR : ((turnQ Q.2.2.2 w).1 : ℝ) ^ 2 + ((turnQ Q.2.2.2 w).2 : ℝ) ^ 2 ≤
      2 * (b : ℝ) * Y := by
    have h1 : ((turnQ Q.2.2.2 w).1 : ℝ) ^ 2 + ((turnQ Q.2.2.2 w).2 : ℝ) ^ 2 ≤
        2 * (b : ℝ) * (radForm Q.2.1 w : ℝ) := by
      have hcast : ((turnQ Q.2.2.2 w).1 : ℝ) ^ 2 + ((turnQ Q.2.2.2 w).2 : ℝ) ^ 2 ≤
          2 * ((b : ℝ) * (quadForm Q.2.1 (vec2 w) : ℝ)) := by exact_mod_cast hsqZ
      rw [← radForm_int hB w, Int.cast_natCast] at hcast
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact ⟨Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans hsqR),
    Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans hsqR)⟩

structure PacketQ (a b : ℕ) (Q : FormQuad) (X R Y T D : ℝ) (Qset : Finset ℕ) (c : ℕ → ℕ)
    (W : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ) : Prop where
  size : 1 ≤ X
  radius : 0 < R
  norm : 0 ≤ Y
  cutoff : 0 ≤ T
  width : 0 < D
  norms : BoundedNormsQ Q W Y T
  moduli : ∀ q ∈ Qset, (R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) ∧ (c q).Coprime q ∧ tau q ≤ T
  normal : ∀ q ∈ Qset, ∀ w ∈ W, NormalKernelQ b Q X q w (bandKernel X D)
  support : Function.support f ⊆ discQ Q.1 X
  maskBound : ∀ q ∈ Qset, ∀ w ∈ W, boundedMaskQ Q X q (c q) w (maskQ Q q (c q) w f)

structure LongRangeQ (b : ℕ) (R Y D N P M E V ρ : ℝ) : Prop where
  side : 4 * Real.sqrt (2 * (b : ℝ) * Y) ≤ R * N
  loss : 1 ≤ P
  length : 4 * P < N
  density : 2 * P ≤ M
  width : 64 * P ^ 2 * D ≤ 1
  error : 24 * P ^ 2 * D ≤ N * E
  dispersion : 98304 * M ^ 5 * E ≤ 1
  order : (1024 * M ^ 5) ^ 2 ≤ V
  displacement : 36864 * M ^ 5 * E / R ^ 2 ≤ ρ

def capWeightQ (a b : ℕ) (R Y T : ℝ) : ℝ := repConst a b * T ^ 2 * (2 * Y / R + 1)

def rareWeightQ (X R T N P : ℝ) (W : Finset (ℤ × ℤ)) : ℝ :=
  T ^ 3 * R * (N + 1) * N / P + W.card * (1 / X ^ 16) ^ 2

def longWeightQ (a b : ℕ) (Q : FormQuad) (X R Y T D N P : ℝ) (W : Finset (ℤ × ℤ))
    (q : ℕ) (t : ℝ × ℝ) : ℝ :=
  rareWeightQ X R T N P W + (if longClusterQ Q q N P D t.1 t.2 then capWeightQ a b R Y T else 0)

def totalEnergyQ (Q : FormQuad) (Qset : Finset ℕ) (c : ℕ → ℕ) (W : Finset (ℤ × ℤ))
    (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) : ℝ :=
  ∑ q ∈ Qset, ∑ w ∈ W, packetEnergyQ Q q (c q) w p f

lemma PacketQ.pos {a b : ℕ} {Q : FormQuad} {X R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} (h : PacketQ a b Q X R Y T D Qset c W f)
    (q : ℕ) (hq : q ∈ Qset) : 0 < q :=
  Nat.cast_pos.mp (by linarith [h.radius, (h.moduli q hq).1.1] : 0 < (q : ℝ))

lemma PacketQ.card {a b : ℕ} {Q : FormQuad} {X R Y T D : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} (h : PacketQ a b Q X R Y T D Qset c W f) :
    (Qset.card : ℝ) ≤ R := by
  have hs : Qset ⊆ Icc 1 ⌊R⌋₊ := fun q hq =>
    mem_Icc.mpr ⟨h.pos q hq, Nat.le_floor (h.moduli q hq).1.2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le h.radius.le

lemma long_nonneg_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {Q : FormQuad}
    {X R Y T D N P M E V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (h : PacketQ a b Q X R Y T D Qset c W f) (l : LongRangeQ b R Y D N P M E V ρ) :
    0 ≤ capWeightQ a b R Y T ∧ 0 ≤ rareWeightQ X R T N P W := by
  have hx := h.size
  have hr := h.radius
  have hy := h.norm
  have ht := h.cutoff
  have hp := l.loss
  have hn : 0 < N := by linarith [l.length]
  have hrc := (repConst_pos ha hb).le
  unfold capWeightQ rareWeightQ; constructor <;> positivity

lemma long_sheet_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X R Y T D N P M E V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (h : PacketQ a b Q X R Y T D Qset c W f) (l : LongRangeQ b R Y D N P M E V ρ)
    {q : ℕ} (hq : q ∈ Qset) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetWeightQ Q q (c q) W (bandKernel X D) t i ≤ longWeightQ a b Q X R Y T D N P W q t := by
  have hq' := h.pos q hq
  have hr := h.radius
  have hp : 0 < P := by linarith [l.loss]
  have hn : 0 < N := by linarith [l.length]
  have hrc := (repConst_pos ha hb).le
  obtain ⟨⟨h₁, h₂⟩, hc, ht⟩ := h.moduli q hq
  rw [longWeightQ]; split
  · refine (weight_all_Q ha hb hB h.norm h.cutoff h.norms hq' hc (h.normal q hq) t i).trans
      (le_add_of_nonneg_of_le (long_nonneg_Q ha hb h l).2 ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left ((div_le_div_iff₀ (by positivity) hr).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left h₁ h.norm])) _)
      (by positivity : 0 ≤ repConst a b * T ^ 2)
  next hh =>
    have hside : Real.sqrt (2 * (b : ℝ) * Y) + Real.sqrt (2 * (b : ℝ) * Y) ≤ q * N := by
      linarith only [mul_le_mul_of_nonneg_right h₁ hn.le, l.side]
    have hu (w : ℤ × ℤ) (hw : w ∈ W) := turnQ_coords ha hb hab hA hB hQ (h.norms w hw).2.1
    have hcount := resonance_bound_Q hB hn.le hp.le hq' hc t i
      (fun w hw z hz => (abs_sub _ _).trans ((add_le_add (hu w hw).1 (hu z hz).1).trans hside))
      (fun w hw z hz => (abs_sub _ _).trans ((add_le_add (hu w hw).2 (hu z hz).2).trans hside)) hh
    refine (weight_near_Q h.size h.width q (c q) (h.normal q hq) t i).trans ?_
    rw [add_zero, rareWeightQ]
    apply add_le_add_left
    rw [le_div_iff₀ hp, mul_comm]
    refine hcount.trans ?_
    have ht' : 0 ≤ tau q := by unfold tau; positivity
    have ht₀ := h.cutoff
    gcongr

def longMinorQ (a b : ℕ) (X R Y T N P M : ℝ) (W : Finset (ℤ × ℤ)) : ℝ :=
  R * rareWeightQ X R T N P W + (2 * P * R / M) * capWeightQ a b R Y T

lemma long_sum_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X R Y T D N P M E V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (h : PacketQ a b Q X R Y T D Qset c W f) (l : LongRangeQ b R Y D N P M E V ρ)
    {t : ℝ × ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ∑ q ∈ Qset, longWeightQ a b Q X R Y T D N P W q t ≤
      longMinorQ a b X R Y T N P M W +
        (if t ∈ gridDiskCover V ρ then R * capWeightQ a b R Y T else 0) := by
  let S := Qset.filter fun q => longClusterQ Q q N P D t.1 t.2
  obtain ⟨hcap, hrare⟩ := long_nonneg_Q ha hb h l
  have hr := h.radius
  have hp : 0 < P := by linarith [l.loss]
  have hm : 0 < M := by linarith [l.density]
  simp only [longWeightQ, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold longMinorQ
  rw [add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right h.card hrare) ?_
  split
  · have hsub : (S.card : ℝ) ≤ R :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h.card
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hsub hcap)
  next hnot =>
    rw [add_zero]
    apply mul_le_mul_of_nonneg_right _ hcap
    change (S.card : ℝ) ≤ _
    rw [le_div_iff₀ hm, mul_comm]
    by_contra! hbig
    obtain ⟨u, hu, hu', a', b', ha', hb'⟩ := long_covering_Q ha hb hab hB hQ hr l.loss l.length
      l.density h.width.le l.width l.error l.dispersion
      (fun q hq => (h.moduli q (mem_filter.mp hq).1).1) hbig.le
      (fun _ hq => (mem_filter.mp hq).2)
    exact hnot (mem_diskCover ht hu (hu'.trans l.order)
      (ha'.trans l.displacement) (hb'.trans l.displacement))

theorem long_energy_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X R Y T D N P M E V ρ : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ}
    {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}
    (h : PacketQ a b Q X R Y T D Qset c W f) (l : LongRangeQ b R Y D N P M E V ρ)
    (hv : 1 ≤ V) (hρ : 0 < ρ) {U A : ℝ} (hs : diskSaving V ρ U f)
    (ha' : (∑' z, ‖f z‖ ^ 2) ≤ A) :
    totalEnergyQ Q Qset c W (bandKernel X D) f ≤
      longMinorQ a b X R Y T N P M W * A +
        R * capWeightQ a b R Y T * (36 * V ^ 3 * ρ ^ 2 * U ^ 2) := by
  obtain ⟨m, hm, hmd, hdiv⟩ := grid_exists_Q Qset h.pos (4 * X) hρ
  have hm' : 0 < m := by omega
  have hmX : 4 * ⌊X⌋₊ < m := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.floor_mono
    (by linarith [h.size] : X ≤ 4 * X))) hm
  have hf := (discQ Q.1 X).finite_toSet.subset h.support
  have hr := h.radius
  have hp : 0 < P := by linarith [l.loss]
  have hm₀ : 0 < M := by linarith [l.density]
  obtain ⟨hcap, hrare⟩ := long_nonneg_Q ha hb h l
  have hpos : 0 ≤ longMinorQ a b X R Y T N P M W := by unfold longMinorQ; positivity
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m : ℝ) ^ 2)).mp
  rw [totalEnergyQ, mul_sum]
  refine (sum_le_sum fun q hq => packet_weight_Q ha hb hab hA hB hQ hm (h.pos q hq) (hdiv q hq)
    (c q) (fun w hw => (h.norms w hw).1) (h.normal q hq) hf (h.maskBound q hq)
    (longWeightQ a b Q X R Y T D N P W q) (fun t i _ => long_sheet_Q ha hb hab hA hB hQ h l hq t i)).trans ?_
  rw [sum_comm]
  simp only [← sum_mul]
  refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (long_sum_Q ha hb hab hB hQ h l (grid_point hj)) (sq_nonneg (‖sample f (point m j)‖))).trans ?_
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter, ← mul_sum]
  rw [sample_parseval_Q hA hmX h.support, mul_add,
    mul_left_comm ((m : ℝ) ^ 2) (longMinorQ a b X R Y T N P M W)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha' (sq_nonneg _)) hpos
  · rw [mul_left_comm ((m : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (sampled_major_Q hm' hv hρ hmd hs) (by positivity)

-- Section 4: Conic lifts with congruence mod h and GroupedSheets for a fixed quadruple Q

def conicLiftFormH (M : Matrix (Fin 2) (Fin 2) ℤ) (q h c : ℕ) (δ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (range q ×ˢ range q).filter fun i =>
    Nat.ModEq q (radForm M (liftResidue i)) c ∧ Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2

private lemma mem_conicLiftFormH {M : Matrix (Fin 2) (Fin 2) ℤ} {q h c : ℕ} {δ i : ℕ × ℕ} :
    i ∈ conicLiftFormH M q h c δ ↔
      (i.1 < q ∧ i.2 < q) ∧ Nat.ModEq q (radForm M (liftResidue i)) c ∧
        Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2 := by
  simp only [conicLiftFormH, mem_filter, mem_product, mem_range]

private lemma quadForm_modEq_int_H {a b : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsReduced a b M) {q : ℕ} {x₁ y₁ x₂ y₂ : ℤ}
    (hx : Int.ModEq (q : ℤ) x₁ x₂) (hy : Int.ModEq (q : ℤ) y₁ y₂) :
    Int.ModEq (q : ℤ) (quadForm M (vec2 (x₁, y₁))) (quadForm M (vec2 (x₂, y₂))) := by
  rw [quadForm_expand M hM.sym, quadForm_expand M hM.sym]
  simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmid : Int.ModEq (q : ℤ) (2 * M 0 1 * x₁ * y₁) (2 * M 0 1 * x₂ * y₂) := by
    have h1 := ((hx.mul hy).mul_left (2 * M 0 1))
    convert h1 using 1 <;> ring
  exact (((hx.pow 2).mul_left (M 0 0)).add hmid).add ((hy.pow 2).mul_left (M 1 1))

private lemma emod_toNat_lt_H {q : ℕ} (hq : 0 < q) (x : ℤ) : (x % (q : ℤ)).toNat < q := by
  have h0 : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (by omega)
  have h1 : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x (by omega)
  omega

private lemma emod_toNat_cast_H {q : ℕ} (hq : 0 < q) (x : ℤ) :
    ((x % (q : ℤ)).toNat : ℤ) = x % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private lemma emod_toNat_modEq_H {q h : ℕ} (hq : 0 < q) (hh : h ∣ q) {x y : ℤ}
    (hxy : Int.ModEq (h : ℤ) x y) :
    Nat.ModEq h (x % (q : ℤ)).toNat (y % (q : ℤ)).toNat := by
  rw [← Int.natCast_modEq_iff, emod_toNat_cast_H hq, emod_toNat_cast_H hq]
  have hhq : (h : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hh
  have hx : Int.ModEq (h : ℤ) (x % (q : ℤ)) x := (Int.mod_modEq x (q : ℤ)).of_dvd hhq
  have hy : Int.ModEq (h : ℤ) (y % (q : ℤ)) y := (Int.mod_modEq y (q : ℤ)).of_dvd hhq
  exact hx.trans (hxy.trans hy.symm)

private lemma prime_lifts_form_H {a b q h c p₀ e : ℕ} (ha : 0 < a) (hb : 0 < b)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsReduced a b M) (hprim : IsPrimitiveForm M)
    (hp₀ : p₀.Prime) (he : 0 < e) (hq : q = p₀ ^ e) (hh : h ∣ q) (hc : c.Coprime q)
    (δ : ℕ × ℕ) :
    (conicLiftFormH M q h c δ).card * h ≤ q.divisors.card ^ 3 * q := by
  have hq_pos : 0 < q := hq.symm ▸ pow_pos hp₀.pos e
  have hdet : M 0 0 * M 1 1 - M 0 1 ^ 2 = ((a * b : ℕ) : ℤ) := by
    have h10 : M 1 0 = M 0 1 := congrArg (fun N => N 0 1) hM.sym
    have hd := hM.det
    rw [Matrix.det_fin_two, h10] at hd
    push_cast; linear_combination hd
  have hM00_pos : 0 < M 0 0 := hM.pos
  have hM11_pos : 0 < M 1 1 := by
    have h1 : (0 : ℤ) < (a * b : ℕ) := by exact_mod_cast Nat.mul_pos ha hb
    nlinarith [sq_nonneg (M 0 1)]
  have hcop_iff (k : ℕ) : k.Coprime q ↔ ¬ p₀ ∣ k := by
    rw [hq, Nat.coprime_pow_right_iff he, Nat.coprime_comm, hp₀.coprime_iff_not_dvd]
  by_cases hp1 : ¬ (p₀ : ℤ) ∣ M 0 0
  · set pN := (M 0 0).toNat
    have hpN_cast : (pN : ℤ) = M 0 0 := Int.toNat_of_nonneg hM00_pos.le
    have hpN_cop : pN.Coprime q := (hcop_iff pN).mpr fun hd =>
      hp1 (hpN_cast ▸ Int.natCast_dvd_natCast.mpr hd)
    let φ : ℕ × ℕ → ℕ × ℕ := fun i =>
      (((M 0 0 * (i.1 : ℤ) + M 0 1 * (i.2 : ℤ)) % (q : ℤ)).toNat, i.2)
    let δ' : ℕ × ℕ :=
      (((M 0 0 * (δ.1 : ℤ) + M 0 1 * (δ.2 : ℤ)) % (q : ℤ)).toNat, δ.2)
    have hcard : (conicLiftFormH M q h c δ).card ≤ (conicLift 1 (a * b) q h (pN * c) δ').card := by
      refine card_le_card_of_injOn φ ?_ ?_
      · intro i hi
        obtain ⟨⟨hi1, hi2⟩, hmod, hx, hy⟩ := mem_conicLiftFormH.mp hi
        refine mem_conicLift.mpr ⟨⟨emod_toNat_lt_H hq_pos _, hi2⟩, ?_, ?_, hy⟩
        · rw [← Int.natCast_modEq_iff]
          have hform : ((form 1 (a * b) (φ i).1 (φ i).2 : ℕ) : ℤ) =
              ((φ i).1 : ℤ) ^ 2 + ((a * b : ℕ) : ℤ) * (i.2 : ℤ) ^ 2 := by
            simp [form, φ]
          rw [hform, emod_toNat_cast_H hq_pos]
          have h1 : Int.ModEq (q : ℤ)
              (((M 0 0 * (i.1 : ℤ) + M 0 1 * (i.2 : ℤ)) % (q : ℤ)) ^ 2 +
                ((a * b : ℕ) : ℤ) * (i.2 : ℤ) ^ 2)
              ((M 0 0 * (i.1 : ℤ) + M 0 1 * (i.2 : ℤ)) ^ 2 +
                ((a * b : ℕ) : ℤ) * (i.2 : ℤ) ^ 2) :=
            ((Int.mod_modEq _ _).pow 2).add_right _
          have hident : (M 0 0 * (i.1 : ℤ) + M 0 1 * (i.2 : ℤ)) ^ 2 +
              ((a * b : ℕ) : ℤ) * (i.2 : ℤ) ^ 2 =
              M 0 0 * quadForm M (vec2 (liftResidue i)) := by
            rw [quadForm_expand M hM.sym]
            simp only [liftResidue, vec2, Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination -(i.2 : ℤ) ^ 2 * hdet
          rw [hident, ← radForm_int hM] at h1
          refine h1.trans ?_
          rw [Nat.cast_mul, hpN_cast]
          exact (Int.natCast_modEq_iff.mpr hmod).mul_left (M 0 0)
        · refine emod_toNat_modEq_H hq_pos hh ?_
          exact ((Int.natCast_modEq_iff.mpr hx).mul_left (M 0 0)).add
            ((Int.natCast_modEq_iff.mpr hy).mul_left (M 0 1))
      · intro i hi j hj heq
        have hi' := (mem_conicLiftFormH.mp hi).1
        have hj' := (mem_conicLiftFormH.mp hj).1
        have hy : i.2 = j.2 := by simpa [φ] using congrArg Prod.snd heq
        have h1 : (M 0 0 * (i.1 : ℤ) + M 0 1 * (i.2 : ℤ)) % (q : ℤ) =
            (M 0 0 * (j.1 : ℤ) + M 0 1 * (j.2 : ℤ)) % (q : ℤ) := by
          have := congrArg (fun k : ℕ => (k : ℤ)) (congrArg Prod.fst heq)
          simpa [φ, emod_toNat_cast_H hq_pos] using this
        have hmod : Int.ModEq (q : ℤ) (M 0 0 * (i.1 : ℤ)) (M 0 0 * (j.1 : ℤ)) := by
          have h2 : Int.ModEq (q : ℤ) (M 0 0 * (i.1 : ℤ) + M 0 1 * (i.2 : ℤ))
              (M 0 0 * (j.1 : ℤ) + M 0 1 * (j.2 : ℤ)) := h1
          rw [hy] at h2
          exact Int.ModEq.add_right_cancel' (M 0 1 * (j.2 : ℤ)) h2
        have hnat : Nat.ModEq q (pN * i.1) (pN * j.1) := by
          rw [← Int.natCast_modEq_iff]; simpa [hpN_cast] using hmod
        exact Prod.ext
          ((Nat.ModEq.cancel_left_of_coprime hpN_cop.symm hnat).eq_of_lt_of_lt hi'.1 hj'.1) hy
    exact (Nat.mul_le_mul_right h hcard).trans
      (conic_lifts (Nat.coprime_one_left (a * b)) hq_pos hh (hpN_cop.mul_left hc) δ')
  · push Not at hp1
    by_cases hp2 : ¬ (p₀ : ℤ) ∣ M 1 1
    · set sN := (M 1 1).toNat
      have hsN_cast : (sN : ℤ) = M 1 1 := Int.toNat_of_nonneg hM11_pos.le
      have hsN_cop : sN.Coprime q := (hcop_iff sN).mpr fun hd =>
        hp2 (hsN_cast ▸ Int.natCast_dvd_natCast.mpr hd)
      let φ : ℕ × ℕ → ℕ × ℕ := fun i =>
        (i.1, ((M 0 1 * (i.1 : ℤ) + M 1 1 * (i.2 : ℤ)) % (q : ℤ)).toNat)
      let δ' : ℕ × ℕ :=
        (δ.1, ((M 0 1 * (δ.1 : ℤ) + M 1 1 * (δ.2 : ℤ)) % (q : ℤ)).toNat)
      have hcard : (conicLiftFormH M q h c δ).card ≤ (conicLift (a * b) 1 q h (sN * c) δ').card := by
        refine card_le_card_of_injOn φ ?_ ?_
        · intro i hi
          obtain ⟨⟨hi1, hi2⟩, hmod, hx, hy⟩ := mem_conicLiftFormH.mp hi
          refine mem_conicLift.mpr ⟨⟨hi1, emod_toNat_lt_H hq_pos _⟩, ?_, hx, ?_⟩
          · rw [← Int.natCast_modEq_iff]
            have hform : ((form (a * b) 1 (φ i).1 (φ i).2 : ℕ) : ℤ) =
                ((a * b : ℕ) : ℤ) * (i.1 : ℤ) ^ 2 + ((φ i).2 : ℤ) ^ 2 := by
              simp [form, φ]
            rw [hform, emod_toNat_cast_H hq_pos]
            have h1 : Int.ModEq (q : ℤ)
                (((a * b : ℕ) : ℤ) * (i.1 : ℤ) ^ 2 +
                  ((M 0 1 * (i.1 : ℤ) + M 1 1 * (i.2 : ℤ)) % (q : ℤ)) ^ 2)
                (((a * b : ℕ) : ℤ) * (i.1 : ℤ) ^ 2 +
                  (M 0 1 * (i.1 : ℤ) + M 1 1 * (i.2 : ℤ)) ^ 2) :=
              ((Int.mod_modEq _ _).pow 2).add_left _
            have hident : ((a * b : ℕ) : ℤ) * (i.1 : ℤ) ^ 2 +
                (M 0 1 * (i.1 : ℤ) + M 1 1 * (i.2 : ℤ)) ^ 2 =
                M 1 1 * quadForm M (vec2 (liftResidue i)) := by
              rw [quadForm_expand M hM.sym]
              simp only [liftResidue, vec2, Matrix.cons_val_zero, Matrix.cons_val_one]
              linear_combination -(i.1 : ℤ) ^ 2 * hdet
            rw [hident, ← radForm_int hM] at h1
            refine h1.trans ?_
            rw [Nat.cast_mul, hsN_cast]
            exact (Int.natCast_modEq_iff.mpr hmod).mul_left (M 1 1)
          · refine emod_toNat_modEq_H hq_pos hh ?_
            exact ((Int.natCast_modEq_iff.mpr hx).mul_left (M 0 1)).add
              ((Int.natCast_modEq_iff.mpr hy).mul_left (M 1 1))
        · intro i hi j hj heq
          have hi' := (mem_conicLiftFormH.mp hi).1
          have hj' := (mem_conicLiftFormH.mp hj).1
          have hx : i.1 = j.1 := by simpa [φ] using congrArg Prod.fst heq
          have h1 : (M 0 1 * (i.1 : ℤ) + M 1 1 * (i.2 : ℤ)) % (q : ℤ) =
              (M 0 1 * (j.1 : ℤ) + M 1 1 * (j.2 : ℤ)) % (q : ℤ) := by
            have := congrArg (fun k : ℕ => (k : ℤ)) (congrArg Prod.snd heq)
            simpa [φ, emod_toNat_cast_H hq_pos] using this
          have hmod : Int.ModEq (q : ℤ) (M 1 1 * (i.2 : ℤ)) (M 1 1 * (j.2 : ℤ)) := by
            have h2 : Int.ModEq (q : ℤ) (M 0 1 * (i.1 : ℤ) + M 1 1 * (i.2 : ℤ))
                (M 0 1 * (j.1 : ℤ) + M 1 1 * (j.2 : ℤ)) := h1
            rw [hx] at h2
            exact Int.ModEq.add_left_cancel' (M 0 1 * (j.1 : ℤ)) h2
          have hnat : Nat.ModEq q (sN * i.2) (sN * j.2) := by
            rw [← Int.natCast_modEq_iff]; simpa [hsN_cast] using hmod
          exact Prod.ext hx
            ((Nat.ModEq.cancel_left_of_coprime hsN_cop.symm hnat).eq_of_lt_of_lt hi'.2 hj'.2)
      exact (Nat.mul_le_mul_right h hcard).trans
        (conic_lifts (Nat.coprime_one_right (a * b)) hq_pos hh (hsN_cop.mul_left hc) δ')
    · push Not at hp2
      by_cases h2 : p₀ = 2
      · have hempty : conicLiftFormH M q h c δ = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro i hi
          have hmod := (mem_conicLiftFormH.mp hi).2.1
          have h2q : 2 ∣ q := by rw [hq, h2]; exact dvd_pow_self 2 he.ne'
          have h2_rad : (2 : ℤ) ∣ (radForm M (liftResidue i) : ℤ) := by
            rw [radForm_int hM, quadForm_expand M hM.sym]
            simp only [liftResidue, vec2, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [h2] at hp1 hp2
            exact dvd_add (dvd_add (dvd_mul_of_dvd_left hp1 _)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right (2 : ℤ) _) _) _))
              (dvd_mul_of_dvd_left hp2 _)
          have h2_nat : 2 ∣ radForm M (liftResidue i) := Int.natCast_dvd_natCast.mp h2_rad
          have h2_c : 2 ∣ c := (Nat.ModEq.dvd_iff (hmod.of_dvd h2q) dvd_rfl).mp h2_nat
          have hnot2 : ¬ 2 ∣ c := by rw [← h2]; exact (hcop_iff c).mp hc
          exact hnot2 h2_c
        rw [hempty, card_empty, zero_mul]; exact Nat.zero_le _
      · set s' : ℤ := M 0 0 + 2 * M 0 1 + M 1 1
        have hs'_pos : 0 < s' := by
          have hq1 : 0 < quadForm M (vec2 (1, 1)) := by
            have := isReduced_sq_le hM (vec2 (1, 1))
            have hv0 : (vec2 (1, 1) 0) ^ 2 + (vec2 (1, 1) 1) ^ 2 = 2 := by simp [vec2]
            linarith
          have heq : quadForm M (vec2 (1, 1)) = s' := by
            rw [quadForm_expand M hM.sym]
            simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one, s']
            ring
          linarith
        have hs'_ndvd : ¬ (p₀ : ℤ) ∣ s' := by
          intro hdiv
          have h2r : (p₀ : ℤ) ∣ 2 * M 0 1 := by
            have hsub := dvd_sub (dvd_sub hdiv hp1) hp2
            convert hsub using 1; dsimp [s']; ring
          have h1 : p₀ ∣ (M 0 0).natAbs := Int.ofNat_dvd_left.mp hp1
          have h2' : p₀ ∣ 2 * (M 0 1).natAbs := by
            have := Int.ofNat_dvd_left.mp h2r
            simpa [Int.natAbs_mul] using this
          have h3 : p₀ ∣ (M 1 1).natAbs := Int.ofNat_dvd_left.mp hp2
          have hg := Nat.dvd_gcd h1 (Nat.dvd_gcd h2' h3)
          rw [hprim] at hg
          exact hp₀.ne_one (Nat.dvd_one.mp hg)
        set sN := s'.toNat
        have hsN_cast : (sN : ℤ) = s' := Int.toNat_of_nonneg hs'_pos.le
        have hsN_cop : sN.Coprime q := (hcop_iff sN).mpr fun hd =>
          hs'_ndvd (hsN_cast ▸ Int.natCast_dvd_natCast.mpr hd)
        let φ : ℕ × ℕ → ℕ × ℕ := fun i =>
          ((((i.1 : ℤ) - (i.2 : ℤ)) % (q : ℤ)).toNat,
           (((M 0 0 + M 0 1) * (i.1 : ℤ) + (M 0 1 + M 1 1) * (i.2 : ℤ)) % (q : ℤ)).toNat)
        let δ' : ℕ × ℕ :=
          ((((δ.1 : ℤ) - (δ.2 : ℤ)) % (q : ℤ)).toNat,
           (((M 0 0 + M 0 1) * (δ.1 : ℤ) + (M 0 1 + M 1 1) * (δ.2 : ℤ)) % (q : ℤ)).toNat)
        have hcard : (conicLiftFormH M q h c δ).card ≤ (conicLift (a * b) 1 q h (sN * c) δ').card := by
          refine card_le_card_of_injOn φ ?_ ?_
          · intro i hi
            obtain ⟨⟨_, _⟩, hmod, hx, hy⟩ := mem_conicLiftFormH.mp hi
            refine mem_conicLift.mpr ⟨⟨emod_toNat_lt_H hq_pos _, emod_toNat_lt_H hq_pos _⟩, ?_, ?_, ?_⟩
            · rw [← Int.natCast_modEq_iff]
              have hform : ((form (a * b) 1 (φ i).1 (φ i).2 : ℕ) : ℤ) =
                  ((a * b : ℕ) : ℤ) * ((φ i).1 : ℤ) ^ 2 + ((φ i).2 : ℤ) ^ 2 := by
                simp [form, φ]
              rw [hform, emod_toNat_cast_H hq_pos, emod_toNat_cast_H hq_pos]
              have h1 : Int.ModEq (q : ℤ)
                  (((a * b : ℕ) : ℤ) * (((i.1 : ℤ) - (i.2 : ℤ)) % (q : ℤ)) ^ 2 +
                    (((M 0 0 + M 0 1) * (i.1 : ℤ) + (M 0 1 + M 1 1) * (i.2 : ℤ)) % (q : ℤ)) ^ 2)
                  (((a * b : ℕ) : ℤ) * ((i.1 : ℤ) - (i.2 : ℤ)) ^ 2 +
                    ((M 0 0 + M 0 1) * (i.1 : ℤ) + (M 0 1 + M 1 1) * (i.2 : ℤ)) ^ 2) :=
                (((Int.mod_modEq _ _).pow 2).mul_left _).add ((Int.mod_modEq _ _).pow 2)
              have hident : ((a * b : ℕ) : ℤ) * ((i.1 : ℤ) - (i.2 : ℤ)) ^ 2 +
                  ((M 0 0 + M 0 1) * (i.1 : ℤ) + (M 0 1 + M 1 1) * (i.2 : ℤ)) ^ 2 =
                  s' * quadForm M (vec2 (liftResidue i)) := by
                rw [quadForm_expand M hM.sym]
                simp only [liftResidue, vec2, Matrix.cons_val_zero, Matrix.cons_val_one, s']
                linear_combination -((i.1 : ℤ) - (i.2 : ℤ)) ^ 2 * hdet
              rw [hident, ← radForm_int hM] at h1
              refine h1.trans ?_
              rw [Nat.cast_mul, hsN_cast]
              exact (Int.natCast_modEq_iff.mpr hmod).mul_left s'
            · refine emod_toNat_modEq_H hq_pos hh ?_
              exact (Int.natCast_modEq_iff.mpr hx).sub (Int.natCast_modEq_iff.mpr hy)
            · refine emod_toNat_modEq_H hq_pos hh ?_
              exact ((Int.natCast_modEq_iff.mpr hx).mul_left (M 0 0 + M 0 1)).add
                ((Int.natCast_modEq_iff.mpr hy).mul_left (M 0 1 + M 1 1))
          · intro i hi j hj heq
            have hi' := (mem_conicLiftFormH.mp hi).1
            have hj' := (mem_conicLiftFormH.mp hj).1
            have h1 : Int.ModEq (q : ℤ) ((i.1 : ℤ) - (i.2 : ℤ)) ((j.1 : ℤ) - (j.2 : ℤ)) := by
              have h := congrArg (fun k : ℕ => (k : ℤ)) (congrArg Prod.fst heq)
              simp only [φ, emod_toNat_cast_H hq_pos] at h
              exact h
            have h2 : Int.ModEq (q : ℤ)
                ((M 0 0 + M 0 1) * (i.1 : ℤ) + (M 0 1 + M 1 1) * (i.2 : ℤ))
                ((M 0 0 + M 0 1) * (j.1 : ℤ) + (M 0 1 + M 1 1) * (j.2 : ℤ)) := by
              have h := congrArg (fun k : ℕ => (k : ℤ)) (congrArg Prod.snd heq)
              simp only [φ, emod_toNat_cast_H hq_pos] at h
              exact h
            have hx_mod : Int.ModEq (q : ℤ) (s' * (i.1 : ℤ)) (s' * (j.1 : ℤ)) := by
              have hc := (h1.mul_left (M 0 1 + M 1 1)).add h2
              convert hc using 1 <;> dsimp [s'] <;> ring
            have hy_mod : Int.ModEq (q : ℤ) (s' * (i.2 : ℤ)) (s' * (j.2 : ℤ)) := by
              have hc := h2.sub (h1.mul_left (M 0 0 + M 0 1))
              convert hc using 1 <;> dsimp [s'] <;> ring
            have hx_nat : Nat.ModEq q (sN * i.1) (sN * j.1) := by
              rw [← Int.natCast_modEq_iff]; simpa [hsN_cast] using hx_mod
            have hy_nat : Nat.ModEq q (sN * i.2) (sN * j.2) := by
              rw [← Int.natCast_modEq_iff]; simpa [hsN_cast] using hy_mod
            exact Prod.ext
              ((Nat.ModEq.cancel_left_of_coprime hsN_cop.symm hx_nat).eq_of_lt_of_lt hi'.1 hj'.1)
              ((Nat.ModEq.cancel_left_of_coprime hsN_cop.symm hy_nat).eq_of_lt_of_lt hi'.2 hj'.2)
        exact (Nat.mul_le_mul_right h hcard).trans
          (conic_lifts (Nat.coprime_one_right (a * b)) hq_pos hh (hsN_cop.mul_left hc) δ')

private lemma lift_restrict_form_H {a b q h c m : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsReduced a b M) (hm : 0 < m) (hd : m ∣ q) {δ i : ℕ × ℕ}
    (hi : i ∈ conicLiftFormH M q h c δ) :
    residue m i ∈ conicLiftFormH M m (h.gcd m) c δ := by
  obtain ⟨_, he, hx, hy⟩ := mem_conicLiftFormH.mp hi
  have h₁ : Nat.ModEq m (i.1 % m) i.1 := Nat.mod_mod _ _
  have h₂ : Nat.ModEq m (i.2 % m) i.2 := Nat.mod_mod _ _
  refine mem_conicLiftFormH.mpr ⟨⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩, ?_,
    (h₁.of_dvd (Nat.gcd_dvd_right _ _)).trans (hx.of_dvd (Nat.gcd_dvd_left _ _)),
    (h₂.of_dvd (Nat.gcd_dvd_right _ _)).trans (hy.of_dvd (Nat.gcd_dvd_left _ _))⟩
  refine Nat.ModEq.trans ?_ (he.of_dvd hd)
  rw [← Int.natCast_modEq_iff, radForm_int hM, radForm_int hM]
  exact quadForm_modEq_int_H hM (Int.natCast_modEq_iff.mpr h₁) (Int.natCast_modEq_iff.mpr h₂)

theorem conic_lifts_form_H {a b q h c : ℕ} (ha : 0 < a) (hb : 0 < b)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsReduced a b M) (hprim : IsPrimitiveForm M)
    (hq : 0 < q) (hh : h ∣ q) (hc : c.Coprime q) (δ : ℕ × ℕ) :
    (conicLiftFormH M q h c δ).card * h ≤ q.divisors.card ^ 3 * q := by
  induction q using Nat.recOnPosPrimePosCoprime generalizing h with
  | zero => omega
  | one =>
    have he := Nat.eq_one_of_dvd_one hh
    subst h
    simpa [conicLiftFormH] using (card_filter_le (range 1 ×ˢ range 1) (fun i =>
      Nat.ModEq 1 (radForm M (liftResidue i)) c ∧ Nat.ModEq 1 i.1 δ.1 ∧ Nat.ModEq 1 i.2 δ.2))
  | prime_pow p e hp he => exact prime_lifts_form_H ha hb hM hprim hp he rfl hh hc δ
  | coprime q₁ q₂ hq₁ hq₂ hq₁₂ ia ib =>
    let A := conicLiftFormH M q₁ (h.gcd q₁) c δ
    let B := conicLiftFormH M q₂ (h.gcd q₂) c δ
    have hcard : (conicLiftFormH M (q₁ * q₂) h c δ).card ≤ (A ×ˢ B).card := by
      refine card_le_card_of_injOn (fun i => (residue q₁ i, residue q₂ i)) ?_ ?_
      · intro i hi
        exact mem_product.mpr ⟨lift_restrict_form_H hM (by omega) (dvd_mul_right _ _) hi,
          lift_restrict_form_H hM (by omega) (dvd_mul_left _ _) hi⟩
      · intro i hi j hj he
        have hi' := (mem_conicLiftFormH.mp hi).1
        have hj' := (mem_conicLiftFormH.mp hj).1
        simp only [residue, Prod.mk.injEq] at he
        exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hq₁₂).mp
          ⟨he.1.1, he.2.1⟩).eq_of_lt_of_lt hi'.1 hj'.1)
          (((Nat.modEq_and_modEq_iff_modEq_mul hq₁₂).mp
          ⟨he.1.2, he.2.2⟩).eq_of_lt_of_lt hi'.2 hj'.2)
    obtain ⟨hc₁, hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
    have h₁ := ia (by omega) (Nat.gcd_dvd_right h q₁) hc₁
    have h₂ := ib (by omega) (Nat.gcd_dvd_right h q₂) hc₂
    have hg := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hq₁₂).mpr hh
    refine (Nat.mul_le_mul_right _ hcard).trans ?_
    rw [card_product, ← hg, hq₁₂.card_divisors_mul, mul_pow, mul_mul_mul_comm A.card,
      mul_mul_mul_comm (q₁.divisors.card ^ 3)]
    exact Nat.mul_le_mul h₁ h₂

theorem mask_lifts_form_H {a b q h c m : ℕ} (ha : 0 < a) (hb : 0 < b)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsReduced a b M) (hprim : IsPrimitiveForm M)
    (hq : 0 < q) (hh : h ∣ q) (hc : c.Coprime q) (δ : ℕ × ℕ)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ range q ×ˢ range q)
    (hm : ∀ i ∈ S, Nat.ModEq q (m * radForm M (liftResidue i)) c)
    (hr : ∀ i ∈ S, Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2) :
    S.card * h ≤ q.divisors.card ^ 3 * q := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  obtain ⟨hu, hv⟩ := unit_of_product hc (hm i hi)
  refine le_trans (Nat.mul_le_mul_right h (card_le_card ?_))
    (conic_lifts_form_H ha hb hM hprim hq hh hv δ)
  intro j hj
  exact mem_filter.mpr ⟨hs hj, Nat.ModEq.cancel_left_of_coprime hu.symm
    ((hm j hj).trans (hm i hi).symm), hr j hj⟩

-- GroupedSheets for a fixed quadruple Q

def joined (h : ℕ) (s t : ℝ × ℝ) : Prop := whole (h * (s.1 - t.1)) ∧ whole (h * (s.2 - t.2))

def Friends (q h : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, joined h (point q i) (point q j)

def groupDFT (q : ℕ) (S : Finset (ℕ × ℕ)) : (ℕ × ℕ → ℂ) → ℕ × ℕ → ℂ :=
  gridDFT S (fun j => -point q j)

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
  have he (j : ℕ × ℕ) (hj : j ∈ S) :
      gridWave i (-point q j) = wave t * gridWave δ (-point q j) := by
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

def groupCountQ (Q : FormQuad) (q h c : ℕ) (W : Finset (ℤ × ℤ)) (δ : ℕ × ℕ) : ℕ :=
  ∑ i ∈ grid q with residue h i = δ, (W.filter fun w => admissibleQ Q q c w i).card

lemma group_count_Q {a b q h c : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hq : 0 < q) (hh : h ∣ q) (hc : c.Coprime q)
    (W : Finset (ℤ × ℤ)) (δ : ℕ × ℕ) (hδ : δ ∈ grid h) :
    groupCountQ Q q h c W δ * h ≤
      (W.filter fun w => admissibleQ Q h c w δ).card * (q.divisors.card ^ 3 * q) := by
  let F := (grid q).filter fun i => residue h i = δ
  have hf (i : ℕ × ℕ) (hi : i ∈ F) : Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2 := by
    have he := (mem_filter.mp hi).2
    exact ⟨(congrArg Prod.fst he).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hδ).1)).symm,
      (congrArg Prod.snd he).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_product.mp hδ).2)).symm⟩
  let G := fun w => F.filter fun i => admissibleQ Q q c w i
  have had (w : ℤ × ℤ) {i : ℕ × ℕ} (hi : i ∈ G w) : admissibleQ Q h c w δ := by
    obtain ⟨hi, h_adm⟩ := mem_filter.mp hi
    have he : Nat.ModEq h (radForm Q.1 (liftResidue i)) (radForm Q.1 (liftResidue δ)) := by
      rw [← Int.natCast_modEq_iff, radForm_int hA, radForm_int hA]
      exact quadForm_modEq_int_H hA
        (Int.natCast_modEq_iff.mpr (hf i hi).1) (Int.natCast_modEq_iff.mpr (hf i hi).2)
    exact (he.symm.mul_left (radForm Q.2.1 w)).trans (h_adm.of_dvd hh)
  have heq : groupCountQ Q q h c W δ = ∑ w ∈ W, (G w).card := by
    unfold groupCountQ G F
    simpa using (sum_comm (s := (grid q).filter fun i => residue h i = δ) (t := W)
      (f := fun i w => if admissibleQ Q q c w i then (1 : ℕ) else 0))
  rw [heq, sum_mul, ← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun w _ => ?_
  split
  · exact mask_lifts_form_H ha hb hA hprimA hq hh hc δ
      (filter_subset _ _ |>.trans (filter_subset _ _))
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => hf i (mem_filter.mp hi).1)
  next hn =>
    have he : G w = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hi => hn (had w hi)
    simp [he]

def groupCostQ (Q : FormQuad) (q c : ℕ) (W : Finset (ℤ × ℤ)) (S : Finset (ℕ × ℕ))
    (A : ℕ × ℕ → ℂ) : ℝ :=
  ∑ i ∈ grid q, ((W.filter fun w => admissibleQ Q q c w i).card : ℝ) * ‖groupDFT q S A i‖ ^ 2

theorem group_weight_Q {a b q h c : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hq : 0 < q) (hh : h ∣ q) (hc : c.Coprime q)
    {W : Finset (ℤ × ℤ)} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid q) (hg : Friends q h S)
    (A : ℕ × ℕ → ℂ) {U : ℝ}
    (hu : ∀ δ ∈ grid h, ((W.filter fun w => admissibleQ Q h c w δ).card : ℝ) ≤ U) :
    groupCostQ Q q c W S A ≤ U * tau q ^ 3 * q * h * ∑ j ∈ S, ‖A j‖ ^ 2 := by
  have hp := Nat.pos_of_dvd_of_pos hh hq
  have hm (i : ℕ × ℕ) (_ : i ∈ grid q) : residue h i ∈ grid h :=
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), mem_range.mpr (Nat.mod_lt _ hp)⟩
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < h)).mp
  rw [show U * tau q ^ 3 * q * h * (∑ j ∈ S, ‖A j‖ ^ 2) * h =
    U * (tau q ^ 3 * q) * ((h : ℝ) ^ 2 * (∑ j ∈ S, ‖A j‖ ^ 2)) by ring,
    ← group_parseval hq hs hg, groupCostQ, ← sum_fiberwise_of_maps_to hm, sum_mul, mul_sum]
  refine sum_le_sum fun δ hδ => ?_
  let F := (grid q).filter fun i => residue h i = δ
  let C := fun i => ((W.filter fun w => admissibleQ Q q c w i).card : ℝ)
  have he : ∑ i ∈ F, C i * ‖groupDFT q S A i‖ ^ 2 =
      (groupCountQ Q q h c W δ : ℝ) * ‖groupDFT q S A δ‖ ^ 2 := by
    rw [groupCountQ, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_filter.mp hi).2
    have he' : Nat.ModEq h i.1 δ.1 ∧ Nat.ModEq h i.2 δ.2 := by
      rw [← hi']; simp [residue, Nat.ModEq]
    rw [group_periodic hg A he']
  rw [he, mul_right_comm]
  have ht : 0 ≤ tau q ^ 3 * q := by unfold tau; positivity
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu δ hδ) ht)
  unfold tau; exact_mod_cast group_count_Q ha hb hA hprimA hq hh hc W δ hδ

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
