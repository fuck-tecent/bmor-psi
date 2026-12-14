import Conjectures.Goldbach.Anon12Artin.IdealBound

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Filter

noncomputable section

def cutoff (X : ℕ) := Real.log X ^ 6

def lowerEdge (X : ℕ) := Real.sqrt X / cutoff X

def upperEdge (X : ℕ) := Real.sqrt X * Real.log X ^ 2

def band (low high : ℝ) := primes ⌊low⌋₊ ⌊high⌋₊

def faults (b : ℤ) (X : ℕ) (divisors : Finset ℕ) :=
  ∑ q ∈ divisors, count (block X) (offender b q)

lemma mem_band {low high : ℝ} (hl : 0 ≤ low) (hh : 0 ≤ high) {q : ℕ} :
    q ∈ band low high ↔ (low < q ∧ (q : ℝ) ≤ high) ∧ q.Prime := by
  rw [band, mem_primes, Nat.floor_lt hl, Nat.le_floor_iff hh]

lemma band_card {low high : ℝ} (hh : 0 ≤ high) : ((band low high).card : ℝ) ≤ high := by
  have hsub : band low high ⊆ Ioc ⌊low⌋₊ ⌊high⌋₊ := fun _ hq => (mem_select.mp hq).1
  have hc := card_le_card hsub
  rw [Nat.card_Ioc] at hc
  exact (Nat.cast_le.mpr (hc.trans (Nat.sub_le _ _))).trans (Nat.floor_le hh)

lemma prime_sum_sq {A B : ℕ} (ha : A ≠ 0) :
    (∑ q ∈ primes A B, ((q : ℝ)^2)⁻¹) ≤ (A : ℝ)⁻¹ := by
  have hsub : primes A B ⊆ Ioc A (max A B) := by
    intro q hq
    obtain ⟨⟨hlo,hhi⟩,_⟩ := mem_primes.mp hq
    exact mem_Ioc.mpr ⟨hlo,hhi.trans (le_max_right _ _)⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((sum_Ioc_inv_sq_le_sub ha (le_max_left A B)).trans (sub_le_self _ (by positivity)))

lemma band_sum_sq {low high : ℝ} (hl : 1 ≤ low) :
    (∑ q ∈ band low high, ((q : ℝ)^2)⁻¹) ≤ 2 / low := by
  have hpos : 0 < low := by linarith
  have hf := Nat.div_two_lt_floor hl
  have hfn : 0 < (⌊low⌋₊ : ℝ) := by linarith
  refine (prime_sum_sq (B := ⌊high⌋₊) (Nat.cast_pos.mp hfn).ne').trans ?_
  rw [← one_div, div_le_div_iff₀ hfn hpos]
  linarith

lemma log_eventual (bound : ℝ) : ∀ᶠ X : ℕ in atTop, bound ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop bound

lemma scale_nonneg (X : ℕ) : 0 ≤ scale X := by unfold scale; positivity

lemma middle {b : ℤ} (hb : 1 < b.natAbs) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, faults b X (band (cutoff X) (lowerEdge X)) ≤ ε * scale X := by
  obtain ⟨cost, hcost, hbound⟩ := offender_bound
  filter_upwards [eventually_ge_atTop 16, log_eventual 1, log_eventual b.natAbs,
    log_eventual ((4+cost)/ε)] with X hx hl hb' he'
  have hx' : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hcut : 1 ≤ cutoff X := one_le_pow₀ hl
  have hcut0 : 0 < cutoff X := by linarith
  have hlow : 0 ≤ lowerEdge X := by unfold lowerEdge; positivity
  have hle : lowerEdge X ≤ X := by
    refine (div_le_self (Real.sqrt_nonneg _) hcut).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
  have hbcut : (b.natAbs : ℝ) ≤ cutoff X :=
    hb'.trans (le_self_pow₀ hl (by decide : (6 : ℕ) ≠ 0))
  let window := band (cutoff X) (lowerEdge X)
  calc
    _ ≤ ∑ q ∈ window, (2 * X * ((q : ℝ)^2)⁻¹ + cost * Real.sqrt X * Real.log X ^ 2) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨⟨hlo, hhi⟩, hp⟩ := (mem_band hcut0.le hlow).mp hq
      exact hbound b hb X q hx hp (Nat.cast_lt.mp (hbcut.trans_lt hlo))
        (Nat.cast_le.mp (hhi.trans hle))
    _ ≤ 2 * X * (2 / cutoff X) + lowerEdge X * (cost * Real.sqrt X * Real.log X ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (band_sum_sq hcut) (by positivity))
        (mul_le_mul_of_nonneg_right (band_card hlow) (by positivity))
    _ = (4 + cost * Real.log X ^ 2) * X / Real.log X ^ 6 := by
      unfold lowerEdge cutoff
      field_simp
      nlinarith only [congrArg (fun arg : ℝ => arg * cost * Real.log X ^ 2) (Real.sq_sqrt hx0.le)]
    _ ≤ (ε * Real.log X ^ 4) * X / Real.log X ^ 6 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hx0.le
      have hc := (div_le_iff₀ he).mp he'
      calc
        _ ≤ (4 + cost) * Real.log X ^ 2 := by nlinarith [one_le_pow₀ hl (n := 2)]
        _ ≤ (Real.log X * ε) * Real.log X ^ 2 := by gcongr
        _ = ε * Real.log X ^ 3 := by ring
        _ ≤ _ := by gcongr; norm_num
    _ = _ := by unfold scale; field_simp

lemma huge {b : ℤ} (hb : 1 < |b|) {ε : ℝ} (he : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    count (block X) (tail b (upperEdge X)) ≤ ε * scale X := by
  obtain ⟨cost, hcost, hbound⟩ := QuadraticPrimes.FiSingleBaseArtinAssembly.2.1 b hb
  filter_upwards [eventually_ge_atTop 16, log_eventual 1, log_eventual (cost/ε)] with X hx hl hc
  refine le_trans ?_ ((hbound X hx).trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hmem, ht⟩ := mem_select.mp hp
    obtain ⟨hle, _, hrep⟩ := mem_block.mp hmem
    exact mem_select.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hrep.1, ht⟩
  · have hl0 : 0 < Real.log X := by linarith
    have hle : cost ≤ ε * Real.log X ^ 3 := by
      rw [mul_comm]
      exact ((div_le_iff₀ he).mp hc).trans (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hl (by decide : (3 : ℕ) ≠ 0)) he.le)
    calc
      _ ≤ ε * Real.log X ^ 3 * X / Real.log X ^ 5 := by gcongr
      _ = _ := by unfold scale; field_simp

end

end Conjectures.Goldbach.Anon12Artin_aux
