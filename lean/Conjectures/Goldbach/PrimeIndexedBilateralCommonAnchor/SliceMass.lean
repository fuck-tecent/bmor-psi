import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.GridCost
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumArithmetic

namespace BilateralAnchor.Cost

/-- Truncated powers with the value zero at the left endpoint, even in degree zero. -/
noncomputable def sliceRamp (m : ℕ) (x : ℝ) : ℝ := if 0 < x then x^m else 0

noncomputable def sliceDiff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | n+1, f, x => sliceDiff n f x - sliceDiff n f (x-1)

/-- The density for the sum of j unit intervals, multiplied by (j-1)!. -/
noncomputable def sliceB (j : ℕ) : ℝ → ℝ := sliceDiff j (sliceRamp (j-1))

theorem sliceB_one (x : ℝ) : sliceB 1 x = if 0 < x ∧ x ≤ 1 then 1 else 0 := by
  simp only [sliceB, sliceDiff, Nat.sub_self, sliceRamp, pow_zero]
  split_ifs <;> grind

private theorem sliceDiff_mul (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    sliceDiff (n+1) (fun u => u * f u) x =
      x * sliceDiff (n+1) f x + ((n:ℝ)+1) * sliceDiff n f (x-1) := by
  induction n generalizing x with
  | zero => simp [sliceDiff]; ring
  | succ n ih =>
    rw [sliceDiff, ih, ih]
    simp only [sliceDiff, Nat.cast_succ]
    ring

theorem sliceB_rec {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    sliceB (j+1) x = x * sliceB j x + ((j:ℝ)+1-x) * sliceB j (x-1) := by
  have he : sliceRamp j = fun u => u * sliceRamp (j-1) u := by
    funext u
    simp only [sliceRamp]
    split
    · rw [← pow_succ', Nat.sub_add_cancel hj]
    · rw [mul_zero]
  simp only [sliceB, Nat.add_sub_cancel, he]
  rw [sliceDiff_mul, sliceDiff]
  ring

theorem sliceB_left (j : ℕ) {x : ℝ} (hx : x ≤ 0) : sliceB j x = 0 := by
  have h (n : ℕ) : ∀ y : ℝ, y ≤ 0 → sliceDiff n (sliceRamp (j-1)) y = 0 := by
    induction n with
    | zero => intro y hy; simp [sliceDiff, sliceRamp, not_lt.mpr hy]
    | succ n ih =>
      intro y hy
      rw [sliceDiff, ih _ hy, ih _ (by linarith), sub_zero]
  exact h j x hx

theorem sliceB_right {j : ℕ} (hj : 2 ≤ j) {x : ℝ} (hx : (j:ℝ) ≤ x) :
    sliceB j x = 0 := by
  induction j, hj using Nat.le_induction generalizing x with
  | base =>
    rw [sliceB_rec (by decide : 1 ≤ 1), sliceB_one, sliceB_one]
    norm_num at hx ⊢
    split_ifs <;> linarith
  | succ j hj ih =>
    push_cast at hx
    rw [sliceB_rec (by omega), ih (by linarith), ih (by linarith)]
    ring

theorem sliceB_nonneg {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : 0 ≤ sliceB j x := by
  induction j, hj using Nat.le_induction generalizing x with
  | base => rw [sliceB_one]; split <;> simp
  | succ j hj ih =>
    rcases le_total x 0 with h | h
    · rw [sliceB_left _ h]
    rcases le_total x ((j:ℝ)+1) with h' | h'
    · rw [sliceB_rec hj]
      exact add_nonneg (mul_nonneg h (ih _)) (mul_nonneg (sub_nonneg.mpr h') (ih _))
    · rw [sliceB_right (by omega) (by push_cast; exact h')]

theorem sliceB_euler (n r : ℕ) :
    sliceB (n+2) ((r:ℝ)+1) = (euler (n+1) r : ℝ) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero =>
      rw [sliceB_rec (by decide : 1 ≤ 1), sliceB_one, sliceB_one]
      norm_num [euler]
    | succ r =>
      rw [sliceB_right (by decide : 2 ≤ 2) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r])]
      simp [euler]
  | succ n ih =>
    rw [sliceB_rec (j:=n+2) (by omega), ih, euler]
    cases r with
    | zero => simp [sliceB_left _ (le_refl (0:ℝ))]
    | succ r =>
      rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, add_sub_cancel_right,
        Nat.cast_succ r, ih]
      by_cases hr : r+1 ≤ n+2
      · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one, Nat.cast_ofNat]
        ring
      · have hh : (euler (n+1) r : ℝ) = 0 := by
          rw [← ih]
          exact sliceB_right (by omega) (by exact_mod_cast le_of_not_ge hr)
        push_cast
        rw [hh]
        ring

end BilateralAnchor.Cost

open MeasureTheory

namespace BilateralAnchor.Cost

private theorem sliceRamp_int (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (sliceRamp m) volume a b := by
  have h : IntervalIntegrable (fun x : ℝ => x^m) volume a b :=
    (continuous_id.pow m).intervalIntegrable _ _
  have he : sliceRamp m = (Set.Ioi (0 : ℝ)).indicator (fun x => x^m) := by
    ext x
    simp only [sliceRamp, Set.indicator_apply, Set.mem_Ioi]
  rw [he, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp h).indicator measurableSet_Ioi

private theorem sliceDiff_int (m n : ℕ) (a b : ℝ) :
    IntervalIntegrable (sliceDiff n (sliceRamp m)) volume a b := by
  induction n generalizing a b with
  | zero => exact sliceRamp_int m a b
  | succ n ih =>
    have hs := (ih (a-1) (b-1)).comp_sub_right 1
    rw [sub_add_cancel, sub_add_cancel] at hs
    exact (ih a b).sub hs

theorem sliceB_int (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (sliceB j) volume a b :=
  sliceDiff_int _ _ a b

theorem sliceB_int_sub (j : ℕ) (a b c : ℝ) :
    IntervalIntegrable (fun u => sliceB j (c-u)) volume a b := by
  simpa only [sub_sub_cancel] using (sliceB_int j (c-a) (c-b)).comp_sub_left c

private theorem sliceRamp_integral (m : ℕ) (x : ℝ) :
    ((m:ℝ)+1) * (∫ y in (0:ℝ)..x, sliceRamp m y) = sliceRamp (m+1) x := by
  by_cases hx : 0 < x
  · have he : (∫ y in (0:ℝ)..x, sliceRamp m y) = ∫ y in (0:ℝ)..x, y^m :=
      intervalIntegral.integral_congr_Ioo_of_le hx.le fun y hy => by
        simp only [sliceRamp, ite_eq_left hy.1]
    rw [he, integral_pow, sliceRamp, ite_eq_left hx, zero_pow (Nat.succ_ne_zero _), sub_zero,
      mul_div_cancel₀ _ (by positivity)]
  · have he : (∫ y in x..(0:ℝ), sliceRamp m y) = ∫ _y in x..(0:ℝ), (0:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (le_of_not_gt hx) fun y hy => by
        simp only [sliceRamp, ite_eq_right hy.2.not_gt]
    rw [intervalIntegral.integral_symm, he, sliceRamp, ite_eq_right hx]
    simp

private theorem sliceDiff_integral (m n : ℕ) (a b : ℝ) :
    ((m:ℝ)+1) * (∫ y in a..b, sliceDiff n (sliceRamp m) y) =
      sliceDiff n (sliceRamp (m+1)) b - sliceDiff n (sliceRamp (m+1)) a := by
  induction n generalizing a b with
  | zero =>
    simp only [sliceDiff]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (sliceRamp_int m a 0) (sliceRamp_int m 0 b),
      intervalIntegral.integral_symm 0 a, mul_add, mul_neg,
      sliceRamp_integral, sliceRamp_integral]
    ring
  | succ n ih =>
    have hs := (sliceDiff_int m n (a-1) (b-1)).comp_sub_right 1
    rw [sub_add_cancel, sub_add_cancel] at hs
    simp only [sliceDiff]
    rw [intervalIntegral.integral_sub (sliceDiff_int m n a b) hs,
      intervalIntegral.integral_comp_sub_right, mul_sub, ih, ih]
    ring

/-- Integration against a single unit cell adds one uniform summand. -/
theorem sliceB_integral {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    (j:ℝ) * (∫ y in (x-1)..x, sliceB j y) = sliceB (j+1) x := by
  have h := sliceDiff_integral (j-1) j (x-1) x
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj] at h
  simpa only [sliceB, Nat.add_sub_cancel, sliceDiff] using h

theorem sliceB_unit {j : ℕ} (hj : 1 ≤ j) (x d : ℝ) :
    (j:ℝ) * (∫ u in d..(d+1), sliceB j (x-u)) = sliceB (j+1) (x-d) := by
  rw [intervalIntegral.integral_comp_sub_left, ← sub_sub, sliceB_integral hj]

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

variable {ι : Type*}

def sliceBands (lo hi : ι → ℕ) : Prop :=
  ∀ i, 1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 2000

/-- Iterated one-dimensional convolution in the coordinate 1000 log n / log N.
For a single coordinate the interval is open on the left and closed on the right. -/
noncomputable def sliceConv (lo hi : ι → ℕ) : List ι → ℝ → ℝ
  | [], _ => 0
  | [i], x => if (lo i : ℝ) < x ∧ x ≤ (hi i : ℝ) then 1/x else 0
  | i::j::L, x =>
    ∫ u in (lo i : ℝ)..(hi i : ℝ), sliceConv lo hi (j::L) (x-u) / u

variable {lo hi : ι → ℕ}

theorem sliceConv_nonneg (h : sliceBands lo hi) (L : List ι) (x : ℝ) :
    0 ≤ sliceConv lo hi L x := by
  induction L generalizing x with
  | nil => simp [sliceConv]
  | cons i L ih =>
    cases L with
    | nil =>
      rw [sliceConv]
      split
      · rename_i hx
        exact div_nonneg zero_le_one ((Nat.cast_nonneg _).trans hx.1.le)
      · exact le_rfl
    | cons j L =>
      rw [sliceConv]
      exact intervalIntegral.integral_nonneg (Nat.cast_le.mpr (h i).2.1)
        fun u hu => div_nonneg (ih _) ((Nat.cast_nonneg _).trans hu.1)

theorem sliceConv_measurable (h : sliceBands lo hi) (L : List ι) :
    Measurable (sliceConv lo hi L) := by
  induction L with
  | nil => exact measurable_const
  | cons i L ih =>
    cases L with
    | nil =>
      change Measurable (fun x : ℝ => if (lo i : ℝ) < x ∧ x ≤ (hi i : ℝ) then 1/x else 0)
      exact Measurable.ite measurableSet_Ioc (measurable_const.div measurable_id) measurable_const
    | cons j L =>
      have hm : Measurable (fun z : ℝ × ℝ => sliceConv lo hi (j::L) (z.1-z.2) / z.2) :=
        (ih.comp (measurable_fst.sub measurable_snd)).div measurable_snd
      have h' : (lo i : ℝ) ≤ hi i := Nat.cast_le.mpr (h i).2.1
      change Measurable (fun x : ℝ =>
        ∫ u in (lo i : ℝ)..(hi i : ℝ), sliceConv lo hi (j::L) (x-u) / u)
      simp only [intervalIntegral.integral_of_le h']
      exact (hm.stronglyMeasurable.integral_prod_right').measurable

theorem sliceConv_bound (h : sliceBands lo hi) (L : List ι) (x : ℝ) :
    ‖sliceConv lo hi L x‖ ≤ (2000:ℝ)^L.length := by
  induction L generalizing x with
  | nil => simp [sliceConv]
  | cons i L ih =>
    have hlo : (1:ℝ) ≤ lo i := by exact_mod_cast (h i).1
    cases L with
    | nil =>
      simp only [sliceConv, List.length_singleton, pow_one]
      split
      · rename_i hx
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one
          (zero_le_one.trans (hlo.trans hx.1.le)))]
        exact (div_le_self zero_le_one (hlo.trans hx.1.le)).trans (by norm_num)
      · norm_num
    | cons j L =>
      have hle : (lo i : ℝ) ≤ hi i := Nat.cast_le.mpr (h i).2.1
      have hhi : (hi i : ℝ) ≤ 2000 := by exact_mod_cast (h i).2.2
      rw [sliceConv, List.length_cons, pow_succ]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C:=(2000:ℝ)^(j::L).length) ?_).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · intro u hu
        rw [Set.uIoc_of_le hle] at hu
        have hu' := hlo.trans hu.1.le
        rw [norm_div, Real.norm_eq_abs u, abs_of_nonneg (zero_le_one.trans hu')]
        exact (div_le_self (norm_nonneg _) hu').trans (ih _)
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith

theorem sliceConv_int (h : sliceBands lo hi) (L : List ι) (x a b : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => sliceConv lo hi L (x-u) / u) volume a b := by
  have hm := ((sliceConv_measurable h L).comp
    (measurable_const (a:=x) |>.sub (measurable_id (α:=ℝ)))).div measurable_id
  refine IntervalIntegrable.mono_fun' (g:=fun _ => (2000:ℝ)^L.length)
    intervalIntegrable_const hm.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu' := ha.trans hu.1.le
  rw [norm_div, Real.norm_eq_abs u, abs_of_nonneg (zero_le_one.trans hu')]
  exact (div_le_self (norm_nonneg _) hu').trans (sliceConv_bound h L _)

theorem sliceConv_split (h : sliceBands lo hi) (i j : ι) (L : List ι) (x : ℝ) :
    sliceConv lo hi (i::j::L) x =
      ∑ d ∈ Ico (lo i) (hi i),
        ∫ u in (d:ℝ)..((d:ℝ)+1), sliceConv lo hi (j::L) (x-u) / u := by
  rw [sliceConv]
  have hi' (d : ℕ) (hd : d ∈ Set.Ico (lo i) (hi i)) :
      IntervalIntegrable (fun u => sliceConv lo hi (j::L) (x-u) / u)
        volume (d:ℝ) ((d+1:ℕ):ℝ) :=
    sliceConv_int h _ _ _ _ (by exact_mod_cast (h i).1.trans hd.1)
      (by exact_mod_cast Nat.le_succ d)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun d => (d:ℝ))
      (h i).2.1 hi').symm

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

variable {ι : Type*} [DecidableEq ι]

noncomputable def slicePref (j : ℕ) : ℝ := (scale:ℝ)^j * fac (j-1)

noncomputable def sliceGrid (T : Finset ι) (t : ι → ℕ) (x : ℝ) : ℝ :=
  (∏ i ∈ T, (cell (t i) : ℝ)) * sliceB T.card (x - (∑ i ∈ T, t i : ℕ))

theorem slicePref_nonneg (j : ℕ) : 0 ≤ slicePref j := by
  unfold slicePref
  positivity

theorem slicePref_succ {j : ℕ} (hj : 1 ≤ j) :
    slicePref (j+1) = (j:ℝ) * scale * slicePref j := by
  have hf : fac j = j * fac (j-1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [fac, Nat.succ_sub_one]
  rw [slicePref, slicePref, Nat.add_sub_cancel, hf, pow_succ, Nat.cast_mul]
  ring

omit [DecidableEq ι] in
theorem sliceGrid_nonneg {T : Finset ι} (ht : T.Nonempty) (t : ι → ℕ) (x : ℝ) :
    0 ≤ sliceGrid T t x := by
  exact mul_nonneg (prod_nonneg fun i _ => Nat.cast_nonneg _)
    (sliceB_nonneg (card_pos.mpr ht) _)

theorem slice_cell_le {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : (d:ℝ) ≤ u) :
    (scale:ℝ) / u ≤ cell d := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hp : 0 < u := lt_of_lt_of_le (Nat.cast_pos.mpr hd) hu
  have hh := cell_bound hd (x:=u/1000) (by gcongr)
  rw [div_le_div_iff₀ (by positivity) hs] at hh
  rw [div_le_iff₀ hp]
  linarith

omit [DecidableEq ι] in
theorem sliceGrid_int (T : Finset ι) (t : ι → ℕ) (x a b w : ℝ) :
    IntervalIntegrable (fun u => w * sliceGrid T t (x-u)) volume a b := by
  simp only [sliceGrid, sub_right_comm x _ ((∑ i ∈ T, t i : ℕ):ℝ)]
  exact ((sliceB_int_sub _ _ _ _).const_mul _).const_mul _

theorem sliceGrid_integral {T : Finset ι} (ht : T.Nonempty) {i : ι} (hi : i ∉ T)
    (t : ι → ℕ) (x : ℝ) {d : ℕ} (hd : t i = d) :
    (∫ u in (d:ℝ)..((d:ℝ)+1),
        ((T.card:ℝ) * cell d) * sliceGrid T t (x-u)) = sliceGrid (insert i T) t x := by
  have h := sliceB_unit (card_pos.mpr ht) (x - (∑ i ∈ T, t i : ℕ)) (d:ℝ)
  simp only [sliceGrid, prod_insert hi, card_insert_of_notMem hi, sum_insert hi, hd,
    Nat.cast_add, sub_right_comm x _ ((∑ i ∈ T, t i : ℕ):ℝ),
    intervalIntegral.integral_const_mul]
  rw [show x - ((d:ℝ) + (∑ i ∈ T, t i : ℕ)) =
      x - (∑ i ∈ T, t i : ℕ) - (d:ℝ) by ring, ← h]
  ring

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

variable {ι : Type*} [DecidableEq ι] {lo hi : ι → ℕ}

/-- Every assignment to the indicated coordinates extends to a full tuple
in U. The other coordinates may have been fixed at previous stages. -/
def sliceCover (lo hi : ι → ℕ) (T : Finset ι) (U : Finset (ι → ℕ)) : Prop :=
  (∀ t ∈ U, ∀ i, t i ∈ Ico (lo i) (hi i)) ∧
  ∀ v : ι → ℕ, (∀ i ∈ T, v i ∈ Ico (lo i) (hi i)) →
    ∃ t ∈ U, ∀ i ∈ T, t i = v i

theorem sliceCover.fix {i : ι} {T : Finset ι} {U : Finset (ι → ℕ)}
    (h : sliceCover lo hi (insert i T) U) (hiT : i ∉ T)
    {d : ℕ} (hd : d ∈ Ico (lo i) (hi i)) :
    sliceCover lo hi T (U.filter fun t => t i = d) := by
  refine ⟨fun t ht => h.1 t (mem_filter.mp ht).1, ?_⟩
  intro v hv
  have hne (j : ι) (hj : j ∈ T) : j ≠ i := fun he => hiT (he ▸ hj)
  have hu : ∀ j ∈ insert i T, Function.update v i d j ∈ Ico (lo j) (hi j) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa using hd
    · rw [Function.update_of_ne (hne j hj)]
      exact hv j hj
  obtain ⟨t,ht,he⟩ := h.2 _ hu
  refine ⟨t, mem_filter.mpr ⟨ht, by simpa using he i (mem_insert_self ..)⟩, ?_⟩
  intro j hj
  rw [he j (mem_insert_of_mem hj), Function.update_of_ne (hne j hj)]

omit [DecidableEq ι] in
private theorem sliceGrid_single (h : sliceBands lo hi) (i : ι) (U : Finset (ι → ℕ))
    (hu : sliceCover lo hi {i} U) (x : ℝ) :
    slicePref 1 * sliceConv lo hi [i] x ≤ ∑ t ∈ U, sliceGrid {i} t x := by
  have hn (t : ι → ℕ) (_ : t ∈ U) : 0 ≤ sliceGrid {i} t x :=
    sliceGrid_nonneg (singleton_nonempty i) _ _
  rw [sliceConv]
  split
  · rename_i hx
    have hl := Nat.lt_ceil.mpr hx.1
    have hh := Nat.ceil_le.mpr hx.2
    let d := ⌈x⌉₊ - 1
    have hd : d ∈ Ico (lo i) (hi i) := mem_Ico.mpr (by unfold d; omega)
    have hx' : (d:ℝ) < x := Nat.lt_ceil.mp (by unfold d; omega)
    have hx'' : x ≤ (d:ℝ)+1 := by
      rw [← Nat.cast_succ]
      exact Nat.ceil_le.mp (by unfold d; omega)
    obtain ⟨t,ht,he⟩ := hu.2 (fun _ => d) (by simpa using hd)
    refine le_trans ?_ (single_le_sum hn ht)
    have hunit : 0 < x - (d:ℝ) ∧ x - (d:ℝ) ≤ 1 := by constructor <;> linarith
    simp only [slicePref, pow_one, Nat.sub_self, fac, Nat.cast_one, mul_one,
      sliceGrid, prod_singleton, sum_singleton, card_singleton, he i (mem_singleton_self _),
      sliceB_one, ite_eq_left hunit]
    rw [← mul_div_assoc, mul_one]
    exact slice_cell_le ((h i).1.trans (mem_Ico.mp hd).1) hx'.le
  · rw [mul_zero]
    exact sum_nonneg hn

private theorem sliceGrid_step {i : ι} {T : Finset ι} (ht : T.Nonempty) (hiT : i ∉ T)
    (U : Finset (ι → ℕ)) {d : ℕ} (hd : 1 ≤ d) (hu : ∀ t ∈ U, t i = d)
    (F : ℝ → ℝ) (hn : ∀ x, 0 ≤ F x) (x : ℝ)
    (hf : IntervalIntegrable (fun u => F (x-u) / u) volume (d:ℝ) ((d:ℝ)+1))
    (hb : ∀ y, slicePref T.card * F y ≤ ∑ t ∈ U, sliceGrid T t y) :
    slicePref (T.card+1) * (∫ u in (d:ℝ)..((d:ℝ)+1), F (x-u) / u) ≤
      ∑ t ∈ U, sliceGrid (insert i T) t x := by
  let w := (T.card:ℝ) * cell d
  have hint (t : ι → ℕ) (_ : t ∈ U) :
      IntervalIntegrable (fun u => w * sliceGrid T t (x-u)) volume (d:ℝ) ((d:ℝ)+1) :=
    sliceGrid_int _ _ _ _ _ _
  calc
    _ = ∫ u in (d:ℝ)..((d:ℝ)+1), slicePref (T.card+1) * (F (x-u) / u) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ u in (d:ℝ)..((d:ℝ)+1), ∑ t ∈ U, w * sliceGrid T t (x-u) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hf.const_mul _)
        (by
          convert IntervalIntegrable.sum U hint using 1
          funext u
          rw [Finset.sum_apply]) ?_
      intro u h
      rw [← mul_sum]
      have hs : (T.card:ℝ) * ((scale:ℝ)/u) ≤ w :=
        mul_le_mul_of_nonneg_left (slice_cell_le hd h.1) (Nat.cast_nonneg _)
      calc
        _ = ((T.card:ℝ) * ((scale:ℝ)/u)) * (slicePref T.card * F (x-u)) := by
          rw [slicePref_succ (card_pos.mpr ht)]
          ring
        _ ≤ _ := mul_le_mul hs (hb _) (mul_nonneg (slicePref_nonneg _) (hn _))
          (by unfold w; positivity)
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hint]
      exact sum_congr rfl fun t h => sliceGrid_integral ht hiT t x (hu t h)

theorem sliceGrid_bound (h : sliceBands lo hi) (L : List ι) (hl : L.Nodup)
    (U : Finset (ι → ℕ)) (hu : sliceCover lo hi L.toFinset U) (x : ℝ) :
    slicePref L.toFinset.card * sliceConv lo hi L x ≤
      ∑ t ∈ U, sliceGrid L.toFinset t x := by
  induction L generalizing U x with
  | nil =>
    simp only [sliceConv, mul_zero, List.toFinset_nil]
    refine sum_nonneg fun t _ => ?_
    simp only [sliceGrid, prod_empty, card_empty, sliceB, sliceDiff, sliceRamp]
    split <;> simp
  | cons i L ih =>
    cases L with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, card_singleton] at hu ⊢
      exact sliceGrid_single h i U hu x
    | cons j L =>
      let T := (j::L).toFinset
      have ht : T.Nonempty := ⟨j, by simp [T]⟩
      have hiT : i ∉ T := by simpa only [T, List.mem_toFinset] using (List.nodup_cons.mp hl).1
      rw [List.toFinset_cons] at hu ⊢
      rw [card_insert_of_notMem hiT, sliceConv_split h, mul_sum]
      rw [← sum_fiberwise_of_maps_to (g:=fun t => t i) (fun t h' => hu.1 t h' i)
        (fun t => sliceGrid (insert i T) t x)]
      refine sum_le_sum fun d hd => ?_
      have hd' := (h i).1.trans (mem_Ico.mp hd).1
      exact sliceGrid_step ht hiT _ hd' (fun t h' => (mem_filter.mp h').2)
        _ (sliceConv_nonneg h _) _
        (sliceConv_int h _ _ _ _ (by exact_mod_cast hd') (by linarith))
        (ih (List.nodup_cons.mp hl).2 _ (hu.fix hiT hd))

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {a b c : ℕ}

def sliceLo : Slots a b c → ℕ :=
  Sum.elim (fun _ => 99) (Sum.elim (fun _ => 137) (fun _ => 274))

def sliceHi : Slots a b c → ℕ :=
  Sum.elim (fun _ => 137) (Sum.elim (fun _ => 274) (fun _ => 1000))

theorem sliceBands_slots (a b c : ℕ) :
    sliceBands (sliceLo : Slots a b c → ℕ) sliceHi := by
  rintro (i | (i | i)) <;> simp [sliceLo, sliceHi]

theorem slice_slot_card (a b c : ℕ) : Fintype.card (Slots a b c) = a+b+c := by
  simp [Slots, Nat.add_assoc]

theorem slice_mem_boxes (i : Slots a b c) :
    boxes a b c i = Ico (sliceLo i) (sliceHi i) := by
  rcases i with i | i | i <;> rfl

/-- The ordered logarithmic density in units of one thousandth. -/
noncomputable def sliceAt (a b c : ℕ) : ℝ → ℝ :=
  sliceConv sliceLo sliceHi (univ : Finset (Slots a b c)).toList

/-- The density at product N, with the normalization for unordered tuples. -/
noncomputable def sliceLambda (a b c : ℕ) : ℝ :=
  1000 * sliceAt a b c 1000 / ((fac a:ℝ) * fac b * fac c)

theorem sliceAt_nonneg (a b c : ℕ) (x : ℝ) : 0 ≤ sliceAt a b c x :=
  sliceConv_nonneg (sliceBands_slots a b c) _ _

theorem sliceLambda_nonneg (a b c : ℕ) : 0 ≤ sliceLambda a b c :=
  div_nonneg (mul_nonneg (by norm_num) (sliceAt_nonneg _ _ _ _)) (by positivity)

theorem sliceAt_grid (a b c : ℕ) (x : ℝ) :
    slicePref (a+b+c) * sliceAt a b c x ≤
    ∑ t ∈ Fintype.piFinset (boxes a b c), sliceGrid univ t x := by
  have h : sliceCover sliceLo sliceHi univ (Fintype.piFinset (boxes a b c)) := by
    constructor
    · intro t ht i
      rw [← slice_mem_boxes]
      exact Fintype.mem_piFinset.mp ht i
    · intro v hv
      refine ⟨v, Fintype.mem_piFinset.mpr ?_, fun _ _ => rfl⟩
      intro i
      rw [slice_mem_boxes]
      exact hv i (mem_univ i)
  have hg := sliceGrid_bound (sliceBands_slots a b c) univ.toList
    (nodup_toList _) _ (by simpa only [toList_toFinset] using h) x
  simpa only [sliceAt, toList_toFinset, card_univ, slice_slot_card] using hg

theorem sliceB_digit {j : ℕ} (hj : 2 ≤ j) (h10 : j ≤ 10) (s : ℕ) :
    sliceB j (1000 - (s:ℝ)) =
      ∑ r ∈ range (j-1), if s = 999-r then (euler (j-1) r : ℝ) else 0 := by
  by_cases hs : s < 1000 ∧ 1000 < s+j
  · let r := 999 - s
    have hr : r ∈ range (j-1) := mem_range.mpr (by unfold r; omega)
    have he : s = 999-r := by unfold r; omega
    rw [sum_eq_single_of_mem r hr, ite_eq_left he]
    · have hsr : (s:ℝ)+r = 999 := by
        exact_mod_cast (show s+r = 999 by unfold r; omega)
      rw [show 1000 - (s:ℝ) = (r:ℝ)+1 by linarith]
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hj
      rw [hn, Nat.add_comm 2 n, show n+2-1=n+1 by omega]
      exact sliceB_euler n r
    · intro r' hr' hne
      rw [mem_range] at hr'
      exact ite_eq_right (by omega)
  · rw [sum_eq_zero (fun r hr => ite_eq_right (by rw [mem_range] at hr; omega))]
    rcases le_or_gt 1000 s with h | h
    · exact sliceB_left _ (sub_nonpos.mpr (by exact_mod_cast h))
    · apply sliceB_right hj
      rw [le_sub_iff_add_le]
      exact_mod_cast (show j+s ≤ 1000 by omega)

theorem sliceGrid_pack (hj : 2 ≤ a+b+c) (h10 : a+b+c ≤ 10) :
    (∑ t ∈ Fintype.piFinset (boxes a b c), sliceGrid univ t 1000) =
      (sliceSum (polynomial a b c) (a+b+c) (a+b+c-1) : ℝ) := by
  rw [slice_expansion h10]
  simp only [sliceGrid, card_univ, slice_slot_card, sliceB_digit hj h10]
  simp only [mul_sum, sum_filter, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod, apply_ite Nat.cast,
    Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  split <;> ring

theorem sliceGrid_outside (hj : 2 ≤ a+b+c)
    (ho : 1000 ≤ 99*a + 137*b + 274*c ∨ 137*a + 274*b + 1000*c ≤ 1000) :
    (∑ t ∈ Fintype.piFinset (boxes a b c), sliceGrid univ t 1000) = 0 := by
  refine sum_eq_zero fun t ht => ?_
  have hv (i : Slots a b c) : sliceLo i ≤ t i ∧ t i < sliceHi i := by
    simpa only [slice_mem_boxes, mem_Ico] using Fintype.mem_piFinset.mp ht i
  rw [sliceGrid, card_univ, slice_slot_card]
  refine mul_eq_zero_of_right _ ?_
  rcases ho with ho | ho
  · have he : (∑ i : Slots a b c, sliceLo i) = 99*a + 137*b + 274*c := by
      simp [Slots, sliceLo, Fintype.sum_sum_type, Nat.mul_comm, Nat.add_assoc]
    apply sliceB_left
    rw [sub_nonpos]
    rw [← he] at ho
    exact_mod_cast ho.trans (sum_le_sum fun i _ => (hv i).1)
  · have he : (∑ i : Slots a b c, sliceHi i) = 137*a + 274*b + 1000*c := by
      simp [Slots, sliceHi, Fintype.sum_sum_type, Nat.mul_comm, Nat.add_assoc]
    have h : (∑ i, (1 + t i)) ≤ 1000 := by
      rw [← he] at ho
      exact (sum_le_sum fun i _ => by rw [Nat.add_comm]; exact (hv i).2).trans ho
    rw [sum_add_distrib, sum_const, card_univ, slice_slot_card, smul_eq_mul, mul_one] at h
    apply sliceB_right hj
    rw [le_sub_iff_add_le]
    exact_mod_cast h

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor.Cost

variable {a b c : ℕ}

private theorem sliceSlots_singleton (h : a+b+c = 1) (i : Slots a b c) :
    (univ : Finset (Slots a b c)).toList = [i] := by
  have he : ({i} : Finset (Slots a b c)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_singleton, card_univ, slice_slot_card, h])
  rw [← he, toList_singleton]

/-- The closed endpoint at 1000 belongs to the third interval. -/
theorem sliceLambda_single (h : a+b+c = 1) : sliceLambda a b c = c := by
  have ht : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1) := by omega
  rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rw [sliceLambda, sliceAt, sliceSlots_singleton h (Sum.inl 0), sliceConv]
    norm_num [sliceLo, sliceHi, fac]
  · rw [sliceLambda, sliceAt, sliceSlots_singleton h (Sum.inr (Sum.inl 0)), sliceConv]
    norm_num [sliceLo, sliceHi, fac]
  · rw [sliceLambda, sliceAt, sliceSlots_singleton h (Sum.inr (Sum.inr 0)), sliceConv]
    norm_num [sliceLo, sliceHi, fac]

private theorem slice_fac_pos (n : ℕ) : 0 < (fac n : ℝ) := by
  induction n with
  | zero => norm_num [fac]
  | succ n ih =>
    rw [fac, Nat.cast_mul]
    positivity

theorem sliceLambda_le (hj : 1 ≤ a+b+c) (h10 : a+b+c ≤ 10) :
    sliceLambda a b c ≤ boxBound a b c := by
  unfold boxBound
  dsimp only
  by_cases h : a+b+c = 1
  · rw [ite_eq_left h, sliceLambda_single h]
  rw [ite_eq_right h]
  have hj' : 2 ≤ a+b+c := by omega
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hf := slice_fac_pos (a+b+c-1)
  have ha := slice_fac_pos a
  have hb := slice_fac_pos b
  have hc := slice_fac_pos c
  have hp : 0 < slicePref (a+b+c) := by unfold slicePref; positivity
  have hg := sliceAt_grid a b c 1000
  split
  · rename_i ho
    rw [sliceGrid_outside hj' ho] at hg
    have hz : sliceAt a b c 1000 ≤ 0 := nonpos_of_mul_nonpos_right hg hp
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hz)
      (by positivity)
  · rw [sliceGrid_pack hj' h10] at hg
    rw [sliceLambda, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hg
      (show 0 ≤ 1000 * ((fac a:ℝ) * fac b * fac c) by positivity)
    unfold slicePref at hh
    convert hh using 1 <;> ring

theorem sliceLambda_boxes : specBoxes sliceLambda := by
  intro a b c hj
  exact ⟨sliceLambda_nonneg a b c, sliceLambda_le (mem_Icc.mp hj).1 (mem_Icc.mp hj).2⟩

end BilateralAnchor.Cost
