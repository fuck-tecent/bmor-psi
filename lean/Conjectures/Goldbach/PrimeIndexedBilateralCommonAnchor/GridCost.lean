import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LocalBilinear

namespace BilateralAnchor.Cost

def scale : ℕ := 100000
def radix : ℕ := 2^224

def cell (i : ℕ) := (scale + i - 1) / i

def block (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => block a n + cell (a+n) * radix^n

def band (a b : ℕ) := block a (b-a) * radix^a

def polynomial (a b c : ℕ) : ℕ :=
  band 99 137 ^ a * band 137 274 ^ b * band 274 1000 ^ c

def digit (x n : ℕ) := x / radix^n % radix

def euler : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, k => if k = 0 then 1 else 0
  | r+2, k => (k+1) * euler (r+1) k +
    (if k = 0 then 0 else (r+2-k) * euler (r+1) (k-1))

def sliceSum (x j : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => sliceSum x j q + (euler (j-1) q) * digit x (999-q)

def fac : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fac n

def price (a b : ℕ) : ℕ :=
  let d := 3 + a * (a-1)
  let e := 2*a + b
  (d - e) + 3*(e - d)

/-- Upward rounding in units of one millionth. -/
def part (a b c : ℕ) : ℕ :=
  let j := a+b+c
  if j = 1 then c * 1000000
  else if 1000 ≤ 99*a + 137*b + 274*c ∨ 137*a + 274*b + 1000*c ≤ 1000 then 0
  else
    let num := 1000 * price a b * sliceSum (polynomial a b c) j (j-1)
    let den := 3 * scale^j * fac (j-1) * fac a * fac b * fac c
    (1000000*num + den-1) / den

def partB (j a : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => partB j a b + part a b (j-a-b)

def partA (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => partA j a + partB j a (j-a+1)

def row (j : ℕ) := partA j (j+1)

def tally : ℕ → ℕ
  | 0 => 0
  | n+1 => tally n + row (n+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem cost_exact : tally 10 = 3786327 := by decide +kernel

theorem cost_lt : (tally 10 : ℝ) / 1000000 < 39 / 10 := by
  rw [cost_exact]
  norm_num

end BilateralAnchor.Cost

open Finset

namespace BilateralAnchor

/-- Decoding a digit of a packed sum is exact when the total coefficient mass
is smaller than the radix. Exponents may repeat. -/
theorem packed_digit {α : Type*} (S : Finset α) (f d : α → ℕ) (B n : ℕ)
    (hB : 2 ≤ B) (hf : ∑ i ∈ S, f i < B) :
    ((∑ i ∈ S, f i * B ^ d i) / B ^ n) % B = ∑ i ∈ S with d i = n, f i := by
  have hpos : 0 < B := by omega
  have hpow : 0 < B ^ n := pow_pos hpos _
  let lo := fun i => if d i < n then f i * B ^ d i else 0
  let mid := fun i => if d i = n then f i else 0
  let hi := fun i => if n < d i then f i * B ^ (d i - (n + 1)) else 0
  have hsplit (i : α) : f i * B ^ d i = lo i + B ^ n * (mid i + B * hi i) := by
    rcases lt_trichotomy (d i) n with h | h | h
    · simp [lo, mid, hi, h, h.ne, h.not_gt]
    · simp [lo, mid, hi, h, Nat.mul_comm]
    · simp only [lo, mid, hi, ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_left h, zero_add]
      have hp : B ^ d i = B ^ n * B * B ^ (d i - (n + 1)) := by
        rw [← pow_succ, ← pow_add, Nat.add_sub_of_le h]
      rw [hp]
      ring
  have hlo : ∑ i ∈ S, lo i < B ^ n := by
    apply (mul_lt_mul_iff_left₀ hpos).mp
    calc
      _ = ∑ i ∈ S, lo i * B := sum_mul _ _ _
      _ ≤ ∑ i ∈ S, f i * B ^ n := by
        refine sum_le_sum fun i _ => ?_
        unfold lo
        split
        next h =>
          rw [mul_assoc, ← pow_succ]
          exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ hpos h)
        next => simp
      _ = (∑ i ∈ S, f i) * B ^ n := (sum_mul _ _ _).symm
      _ < B * B ^ n := mul_lt_mul_of_pos_right hf hpow
      _ = B ^ n * B := mul_comm _ _
  have hmid : ∑ i ∈ S, mid i < B := by
    unfold mid
    rw [← sum_filter]
    exact lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) hf
  have he : (∑ i ∈ S, f i * B ^ d i) =
      (∑ i ∈ S, lo i) + B ^ n * ((∑ i ∈ S, mid i) + B * ∑ i ∈ S, hi i) := by
    simp only [← mul_sum, sum_add_distrib, hsplit]
  rw [he, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid, sum_filter]

end BilateralAnchor

open Finset
namespace BilateralAnchor.Cost

abbrev Slots (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)

def boxes (a b c : ℕ) : Slots a b c → Finset ℕ :=
  Sum.elim (fun _ => Ico 99 137) (Sum.elim (fun _ => Ico 137 274) (fun _ => Ico 274 1000))

theorem band_eq {a b : ℕ} (h : a ≤ b) :
    band a b = ∑ i ∈ Ico a b, cell i * radix^i := by
  have he (n : ℕ) :
      block a n * radix^a = ∑ i ∈ Ico a (a+n), cell i * radix^i := by
    induction n with
    | zero => simp [block]
    | succ n ih =>
      rw [block, Nat.add_mul, ih, ← Nat.add_assoc, sum_Ico_succ_top (by omega)]
      rw [Nat.mul_assoc, ← pow_add, Nat.add_comm n a]
  simpa only [band, Nat.add_sub_of_le h] using he (b-a)

theorem grid_product (a b c : ℕ) :
    polynomial a b c =
      ∏ i, ∑ n ∈ boxes a b c i, cell n * radix^n := by
  rw [polynomial, band_eq (by decide : 99 ≤ 137), band_eq (by decide : 137 ≤ 274),
    band_eq (by decide : 274 ≤ 1000)]
  simp only [Fintype.prod_sum_type, boxes, Sum.elim_inl, Sum.elim_inr, prod_const,
    card_univ, Fintype.card_fin, mul_assoc]

theorem cell_sum_le (a b c : ℕ) (i : Slots a b c) :
    ∑ n ∈ boxes a b c i, cell n ≤ 1100000 := by
  have hs : boxes a b c i ⊆ Ico 99 1000 := by
    rcases i with i | i | i <;> intro n hn <;> simp [boxes] at hn ⊢ <;> omega
  have hcard : (boxes a b c i).card ≤ 901 :=
    (card_le_card hs).trans (by simp)
  have hle (n : ℕ) (hn : n ∈ boxes a b c i) : cell n ≤ 1100 := by
    have hl := (mem_Ico.mp (hs hn)).1
    rw [cell, scale, Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  apply (sum_le_sum hle).trans
  rw [sum_const, smul_eq_mul]
  omega

theorem grid_digit {a b c : ℕ} (h : a+b+c ≤ 10) (n : ℕ) :
    digit (polynomial a b c) n =
      ∑ t ∈ Fintype.piFinset (boxes a b c) with (∑ i, t i) = n, ∏ i, cell (t i) := by
  have hB : 2 ≤ radix := by decide
  have hm : (∑ t ∈ Fintype.piFinset (boxes a b c), ∏ i, cell (t i)) < radix := by
    rw [← prod_univ_sum (boxes a b c) (fun _ t => cell t)]
    refine (prod_le_prod (fun i _ => cell_sum_le a b c i)).trans_lt ?_
    rw [prod_const, card_univ]
    apply lt_of_le_of_lt _ (by decide : (1100000 : ℕ)^10 < radix)
    exact Nat.pow_le_pow_right (by decide) (by simpa [Slots, ← Nat.add_assoc] using h)
  rw [digit, grid_product, prod_univ_sum (boxes a b c) (fun _ t => cell t * radix^t)]
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum]
  exact packed_digit _ _ _ _ _ hB hm

end BilateralAnchor.Cost

open MeasureTheory

namespace BilateralAnchor

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f : α → ℝ} {m ℓ : ℝ}

/-- A bound on the height controls the integral by the measure of the
positive set. Integrability already gives null measurability of that set. -/
theorem integral_le_pos_support [IsFiniteMeasure μ] (hf : Integrable f μ)
    (hbound : ∀ᵐ x ∂μ, f x ≤ m) :
    (∫ x, f x ∂μ) ≤ μ.real {x | 0 < f x} * m := by
  let S := {x | 0 < f x}
  have hs : NullMeasurableSet S μ :=
    nullMeasurableSet_lt aemeasurable_const hf.aemeasurable
  calc
    _ ≤ ∫ x, S.indicator (fun _ => m) x ∂μ := by
      apply integral_mono_ae hf ((integrable_const m).indicator₀ hs)
      filter_upwards [hbound] with x hx
      by_cases h : x ∈ S
      · rw [Set.indicator_of_mem h]
        exact hx
      · rw [Set.indicator_of_notMem h]
        exact le_of_not_gt h
    _ = _ := by rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul]

variable [IsProbabilityMeasure μ]

theorem cost_support (hf : Integrable f μ) (hbound : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ m)
    (hmass : 1 - ℓ ≤ ∫ x, f x ∂μ) (hcost : m + 4 * ℓ < 4) :
    1 / 4 < μ.real {x | 0 < f x} := by
  obtain ⟨x, hx₀, hxm⟩ := hbound.exists
  have h := hmass.trans (integral_le_pos_support hf (hbound.mono fun _ hx => hx.2))
  by_contra! hs
  linarith only [h, hcost, mul_le_mul_of_nonneg_right hs (hx₀.trans hxm)]

/-- The numerical budget gives a margin of 1/160 above one quarter. -/
theorem cost_support_margin (hf : Integrable f μ) (hbound : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ m)
    (hmass : 1 - ℓ ≤ ∫ x, f x ∂μ) (hcost : m + 4 * ℓ ≤ 3.9) (hm : m ≤ 4) :
    41 / 160 ≤ μ.real {x | 0 < f x} := by
  have hs := cost_support hf hbound hmass (by linarith only [hcost])
  have h := hmass.trans (integral_le_pos_support hf (hbound.mono fun _ hx => hx.2))
  linarith only [h, hcost, mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hs.le)]

theorem cost_support_strong (hf : Integrable f μ) (hbound : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ m)
    (hmass : 1 - ℓ ≤ ∫ x, f x ∂μ) (hcost : m + 4 * ℓ ≤ 3.9) (hm : m ≤ 4) :
    0.256 < μ.real {x | 0 < f x} :=
  lt_of_lt_of_le (by norm_num : (0.256 : ℝ) < 41 / 160)
    (cost_support_margin hf hbound hmass hcost hm)

end BilateralAnchor

open Finset
namespace BilateralAnchor.Cost

noncomputable def table (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range 10, ∑ a ∈ range (k+2), ∑ b ∈ range (k+1-a+1), f a b (k+1-a-b)

theorem table_add (f g : ℕ → ℕ → ℕ → ℝ) (r : ℝ) :
    table f + r * table g = table (fun a b c => f a b c + r * g a b c) := by
  simp only [table,mul_sum,sum_add_distrib]

theorem table_le {f g : ℕ → ℕ → ℕ → ℝ}
    (hle : ∀ a b c, a+b+c ∈ Icc 1 10 → f a b c ≤ g a b c) : table f ≤ table g := by
  refine sum_le_sum fun k hk => sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  apply hle
  simp only [mem_range] at hk ha hb
  exact mem_Icc.mpr (by omega)

theorem table_tally :
    table (fun a b c => (part a b c : ℝ) / 1000000) = (tally 10 : ℝ) / 1000000 := by
  have hB (j a l : ℕ) :
      partB j a l = ∑ b ∈ range l, part a b (j-a-b) := by
    induction l with
    | zero => simp [partB]
    | succ l ih => rw [partB, ih, sum_range_succ]
  have hA (j l : ℕ) : partA j l = ∑ a ∈ range l, partB j a (j-a+1) := by
    induction l with
    | zero => simp [partA]
    | succ l ih => rw [partA, ih, sum_range_succ]
  have ht (l : ℕ) : tally l = ∑ k ∈ range l, row (k+1) := by
    induction l with
    | zero => simp [tally]
    | succ l ih => rw [tally, ih, sum_range_succ]
  rw [ht]
  simp only [row,hA,hB,Nat.cast_sum,table,sum_div]

noncomputable def signedWeight (a b : ℕ) : ℝ :=
  ((3 + (a : ℝ) * (a - 1)) - (2 * a + b)) / 3

theorem price_eq (a b : ℕ) :
    (price a b : ℝ) / 3 = signedWeight a b + 4 * max 0 (-signedWeight a b) := by
  let d := 3 + a * (a-1)
  let e := 2*a + b
  have he : signedWeight a b = ((d : ℝ) - e) / 3 := by
    by_cases ha : a = 0
    · simp [signedWeight,d,e,ha]
    · simp [signedWeight,d,e,Nat.cast_sub (by omega : 1 ≤ a)]
  rw [he]
  change (((d - e + 3*(e - d) : ℕ) : ℝ) / 3) = _
  rcases le_total d e with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_mul, Nat.cast_sub h, max_eq_right]
    · push_cast
      ring
    · linarith [Nat.cast_le (α := ℝ) |>.mpr h]
  · rw [Nat.sub_eq_zero_of_le h, mul_zero, add_zero, Nat.cast_sub h, max_eq_left]
    · ring
    · linarith [Nat.cast_le (α := ℝ) |>.mpr h]

end BilateralAnchor.Cost

namespace BilateralAnchor.Cost

noncomputable def boxBound (a b c : ℕ) : ℝ :=
  let j := a + b + c
  if j = 1 then c
  else if 1000 ≤ 99*a + 137*b + 274*c ∨ 137*a + 274*b + 1000*c ≤ 1000 then 0
  else 1000 * (sliceSum (polynomial a b c) j (j-1) : ℝ) /
    ((scale : ℝ)^j * (fac (j-1) : ℝ) * fac a * fac b * fac c)

private theorem box_fac_pos (n : ℕ) : 0 < fac n := by
  induction n with
  | zero => simp [fac]
  | succ n ih => rw [fac]; exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem box_ceil (num den : ℕ) (hd : 0 < den) :
    (num : ℝ) / den ≤ (((1000000 * num + den - 1) / den : ℕ) : ℝ) / 1000000 := by
  have h : 1000000 * num ≤ (1000000 * num + den - 1) / den * den := by
    have hq := Nat.div_add_mod (1000000 * num + den - 1) den
    have hr := Nat.mod_lt (1000000 * num + den - 1) hd
    rw [Nat.mul_comm _ den]
    omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm (num : ℝ)]
  exact_mod_cast h

theorem box_round (a b c : ℕ) (hj : 1 ≤ a + b + c) :
    boxBound a b c * (price a b : ℝ) / 3 ≤ (part a b c : ℝ) / 1000000 := by
  unfold boxBound part
  dsimp only
  rcases eq_or_lt_of_le hj with h | h
  · rw [ite_eq_left h.symm, ite_eq_left h.symm]
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 1 := by omega
      norm_num [price]
  · rw [ite_eq_right h.ne', ite_eq_right h.ne']
    split
    · simp
    · let j := a + b + c
      have hd : 0 < 3 * scale^j * fac (j-1) * fac a * fac b * fac c := by
        have hs : 0 < scale := by decide
        have hf := box_fac_pos (j - 1)
        have ha := box_fac_pos a
        have hb := box_fac_pos b
        have hc := box_fac_pos c
        positivity
      refine le_trans (le_of_eq ?_)
        (box_ceil (1000 * price a b * sliceSum (polynomial a b c) j (j-1)) _ hd)
      unfold j
      push_cast
      ring

end BilateralAnchor.Cost

open Finset MeasureTheory
namespace BilateralAnchor.Cost

noncomputable def signedMass (l : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  table fun a b c => l a b c * signedWeight a b

noncomputable def loss (l : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  table fun a b c => l a b c * max 0 (-signedWeight a b)

theorem upper_budget (l : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a+b+c ∈ Icc 1 10 → l a b c ≤ boxBound a b c) :
    signedMass l + 4 * loss l ≤ (3786327 : ℝ) / 1000000 := by
  unfold signedMass loss
  have ht : (tally 10 : ℝ) = 3786327 := by rw [cost_exact]; norm_num
  rw [table_add, ← ht, ← table_tally]
  refine table_le fun a b c hj => ?_
  refine le_trans ?_ (box_round a b c (mem_Icc.mp hj).1)
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h a b c hj) (by positivity))
  rw [price_eq]
  exact le_of_eq (by ring)

theorem grid_support {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (l : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ a b c, a+b+c ∈ Icc 1 10 → 0 ≤ l a b c ∧ l a b c ≤ boxBound a b c)
    (f : α → ℝ) (hf : Integrable f μ)
    (hbound : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ signedMass l)
    (hmass : 1 - loss l ≤ ∫ x, f x ∂μ) :
    0.263 < μ.real {x | 0 < f x} := by
  have hu := upper_budget l (fun a b c hj => (h a b c hj).2)
  have hl : 0 ≤ loss l := by
    have hh : table (fun _ _ _ => 0) ≤ loss l := table_le fun a b c hj =>
      mul_nonneg (h a b c hj).1 (le_max_left _ _)
    simpa only [table,sum_const_zero] using hh
  have hq := cost_support hf hbound hmass (by linarith only [hu])
  have hm := hmass.trans (integral_le_pos_support hf (hbound.mono fun _ hx => hx.2))
  have hpos : signedMass l ≤ 4 := by linarith only [hu,hl]
  linarith only [hu,hm,mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr hq.le)]

end BilateralAnchor.Cost

open Finset
namespace BilateralAnchor.Cost

theorem cell_bound {i : ℕ} (hi : 0 < i) {x : ℝ} (hx : (i : ℝ) / 1000 ≤ x) :
    1 / x ≤ 1000 * (cell i : ℝ) / scale := by
  have hp : 0 < (i : ℝ) := Nat.cast_pos.mpr hi
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs : 0 < (scale : ℝ) := by unfold scale; norm_num
  have h : scale ≤ i * cell i := by
    have hq := Nat.div_add_mod (scale+i-1) i
    have hr := Nat.mod_lt (scale+i-1) hi
    unfold cell
    omega
  have h' : (scale : ℝ) ≤ (i : ℝ) * cell i := by exact_mod_cast h
  rw [div_le_div_iff₀ hx' hs,one_mul]
  linarith only [h',mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (cell i) : (0 : ℝ) ≤ _)]

theorem slice_expansion {a b c j : ℕ} (h : a+b+c ≤ 10) (q : ℕ) :
    sliceSum (polynomial a b c) j q =
      ∑ r ∈ range q, euler (j-1) r *
        ∑ t ∈ Fintype.piFinset (boxes a b c) with (∑ i, t i) = 999-r, ∏ i, cell (t i) := by
  induction q with
  | zero => simp [sliceSum]
  | succ q ih => rw [sliceSum, ih, grid_digit h, sum_range_succ]

end BilateralAnchor.Cost
