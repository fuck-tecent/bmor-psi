import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.BombieriVinogradov
import Conjectures.TwinPrimes.BothNeighborsTwelveAndSimpleHits.Basic

namespace TwinPrimesBothNeighborsMain

noncomputable section

open Finset Filter Topology
open scoped Classical
open LixiangAnalyticNumberTheory.PrimeDistribution
open TwinPrimesBothNeighborsAux

def Pset (X : ℕ) : Finset ℕ := (Finset.Ioc (X / 2) (X - 2)).filter Nat.Prime

def Rset (X m : ℕ) : Finset ℕ := m.primeFactors.filter (fun r => r ^ 24 ≤ X ∧ X ≤ r ^ 42)

def Iset (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun r => r.Prime ∧ r ^ 24 ≤ X ∧ X ≤ r ^ 42)

def Itrim (X : ℕ) (α : ℝ) : Finset ℕ :=
  (Iset X).filter (fun r => (r : ℝ) ^ α ≤ (X : ℝ))

def Istrip (X : ℕ) (α : ℝ) : Finset ℕ :=
  (Iset X).filter (fun r => (X : ℝ) < (r : ℝ) ^ α)

def Rtrim (X : ℕ) (α : ℝ) (m : ℕ) : Finset ℕ :=
  (Rset X m).filter (fun r => (r : ℝ) ^ α ≤ (X : ℝ))

def fullSum (X a b : ℕ) : ℝ :=
  ∑ p ∈ Pset X, Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose a : ℕ) : ℝ) *
    (((Rset X (p - 2)).card.choose b : ℕ) : ℝ)

def trimSum (X : ℕ) (α : ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ Pset X, Real.log (p : ℝ) * (((Rtrim X α (p + 2)).card.choose a : ℕ) : ℝ) *
    (((Rtrim X α (p - 2)).card.choose b : ℕ) : ℝ)

/-! ### 1. Basic set identities and cardinality bound `|Rset X m| ≤ 42` -/

private lemma Rset_eq_filter_Iset {X m : ℕ} (hm0 : 0 < m) (hmX : m ≤ X) :
    Rset X m = (Iset X).filter (fun r => r ∣ m) := by
  ext r
  simp only [Rset, Iset, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hrP, hrdvd, _⟩, h1, h2⟩
    exact ⟨⟨⟨hrP.one_le, (Nat.le_of_dvd hm0 hrdvd).trans hmX⟩, hrP, h1, h2⟩, hrdvd⟩
  · rintro ⟨⟨_, hrP, h1, h2⟩, hrdvd⟩
    exact ⟨⟨hrP, hrdvd, hm0.ne'⟩, h1, h2⟩

private lemma Rtrim_eq_filter_Itrim {X m : ℕ} {α : ℝ} (hm0 : 0 < m) (hmX : m ≤ X) :
    Rtrim X α m = (Itrim X α).filter (fun r => r ∣ m) := by
  ext r
  simp only [Rtrim, Itrim, Rset_eq_filter_Iset hm0 hmX, Finset.mem_filter]
  exact ⟨fun ⟨⟨hI, hd⟩, hα⟩ => ⟨⟨hI, hα⟩, hd⟩, fun ⟨⟨hI, hα⟩, hd⟩ => ⟨⟨hI, hd⟩, hα⟩⟩

private lemma card_Rset_le_42 {X m : ℕ} (hX : 2 ≤ X) (hm0 : 0 < m) (hmX : m ≤ X) :
    (Rset X m).card ≤ 42 := by
  have hprod_le : (∏ r ∈ Rset X m, r) ≤ X := by
    have hsub : Rset X m ⊆ m.primeFactors := Finset.filter_subset _ _
    have hdvd : (∏ r ∈ Rset X m, r) ∣ m :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)
    exact (Nat.le_of_dvd hm0 hdvd).trans hmX
  have hpow_le : X ^ (Rset X m).card ≤ X ^ 42 := by
    calc
      X ^ (Rset X m).card = ∏ _r ∈ Rset X m, X := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ Rset X m, r ^ 42 := Finset.prod_le_prod (fun r hr => (Finset.mem_filter.mp hr).2.2)
      _ = (∏ r ∈ Rset X m, r) ^ 42 := Finset.prod_pow _ _ _
      _ ≤ X ^ 42 := Nat.pow_le_pow_left hprod_le 42
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < X)).mp hpow_le

private lemma mem_Iset_ge_five {X r : ℕ} (hX : 4 ^ 42 < X) (hr : r ∈ Iset X) : 5 ≤ r := by
  have h42 : X ≤ r ^ 42 := (Finset.mem_filter.mp hr).2.2.2
  by_contra hlt
  have hle : r ≤ 4 := by omega
  have := Nat.pow_le_pow_left hle 42
  omega

private lemma not_dvd_both_shifts {X r p : ℕ} (hX : 4 ^ 42 < X) (hr : r ∈ Iset X)
    (hp2 : 2 ≤ p) (h1 : r ∣ p + 2) (h2 : r ∣ p - 2) : False := by
  have hr5 : 5 ≤ r := mem_Iset_ge_five hX hr
  have hsub : (p + 2) - (p - 2) = 4 := by omega
  have hdvd4 : r ∣ 4 := by
    rw [← hsub]
    exact Nat.dvd_sub h1 h2
  have hle4 : r ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  omega

/-! ### 2. Mertens interval estimates for `∑ 1 / (r - 1)` -/

private lemma sum_inv_primes_Icc_approx {X : ℕ} {u v : ℝ}
    (hu : 4 ≤ u) (huv : u ≤ v) (hvX : ⌊v⌋₊ ≤ X) :
    |(∑ r ∈ (Finset.Icc 1 X).filter (fun r : ℕ => r.Prime ∧ u ≤ (r : ℝ) ∧ (r : ℝ) ≤ v),
        (1 : ℝ) / ((r : ℝ) - 1)) -
      (Real.log (Real.log v) - Real.log (Real.log u))| ≤
      (4 * mertensOneBound) / Real.log u + 4 / (u - 2) := by
  let S := (Finset.Icc 1 X).filter (fun r : ℕ => r.Prime ∧ u ≤ (r : ℝ) ∧ (r : ℝ) ≤ v)
  let T := Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u⌋₊
  have hu0 : (0 : ℝ) < u := by linarith only [hu]
  have hv0 : (0 : ℝ) < v := by linarith only [hu, huv]
  have hlogu : 0 < Real.log u := Real.log_pos (by linarith only [hu])
  have hlogv : 0 < Real.log v := Real.log_pos (by linarith only [hu, huv])
  have hlog_mono : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hfl_u : 4 ≤ ⌊u⌋₊ := (Nat.le_floor_iff hu0.le).mpr hu
  have hfl_uv : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hsub_T : T ⊆ S := by
    intro r hr
    have ⟨hrv, hru⟩ := Finset.mem_sdiff.mp hr
    have hrP := Nat.prime_of_mem_primesLE hrv
    have hr_le_v : r ≤ ⌊v⌋₊ := (Nat.mem_primesLE.mp hrv).1
    have hr_gt_u : ⌊u⌋₊ < r := by
      by_contra hle
      exact hru (Nat.mem_primesLE.mpr ⟨by omega, hrP⟩)
    have hru_r : u ≤ (r : ℝ) := (Nat.lt_floor_add_one u).le.trans (by exact_mod_cast hr_gt_u)
    have hrv_r : (r : ℝ) ≤ v := (Nat.cast_le.mpr hr_le_v).trans (Nat.floor_le hv0.le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrP.one_le, hr_le_v.trans hvX⟩, hrP, hru_r, hrv_r⟩
  have hS_sub_ins : S ⊆ insert ⌊u⌋₊ T := by
    intro r hr
    have ⟨_, hrP, hru, hrv⟩ := Finset.mem_filter.mp hr
    have hr_le_v : r ≤ ⌊v⌋₊ := (Nat.le_floor_iff hv0.le).mpr hrv
    by_cases heq : r = ⌊u⌋₊
    · rw [heq]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hnot : r ∉ Nat.primesLE ⌊u⌋₊ := by
        intro hmem
        have hle : r ≤ ⌊u⌋₊ := (Nat.mem_primesLE.mp hmem).1
        have hge : ⌊u⌋₊ ≤ r := Nat.floor_le_of_le hru
        exact heq (le_antisymm hle hge)
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hr_le_v, hrP⟩, hnot⟩
  have hdiff_inv : |∑ r ∈ S, ((1 : ℝ) / ((r : ℝ) - 1) - (r : ℝ)⁻¹)| ≤ 2 / (u - 2) := by
    have hnonneg : ∀ r ∈ S, 0 ≤ (1 : ℝ) / ((r : ℝ) - 1) - (r : ℝ)⁻¹ := by
      intro r hr
      have hru : (4 : ℝ) ≤ (r : ℝ) := hu.trans (Finset.mem_filter.mp hr).2.2.1
      have h1 : (r : ℝ) - 1 ≤ (r : ℝ) := by linarith only [hru]
      have hpos : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hru]
      have := one_div_le_one_div_of_le hpos h1
      rw [one_div] at this
      linarith only [this]
    rw [abs_of_nonneg (Finset.sum_nonneg hnonneg)]
    have hpt : ∀ r ∈ S, (1 : ℝ) / ((r : ℝ) - 1) - (r : ℝ)⁻¹ ≤ 2 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
      intro r hr
      have hru : (4 : ℝ) ≤ (r : ℝ) := hu.trans (Finset.mem_filter.mp hr).2.2.1
      have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hru]
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hru]
      rw [← one_div, div_sub_div _ _ hr1.ne' hr0.ne']
      have hrew : 2 * ((1 : ℝ) / ((r : ℝ) ^ 2)) = 2 / ((r : ℝ) ^ 2) := by ring
      rw [hrew, div_le_div_iff₀ (mul_pos hr1 hr0) (sq_pos_of_pos hr0)]
      nlinarith only [hru]
    have hsub_Icc : S ⊆ Finset.Icc ⌊u⌋₊ X := by
      intro r hr
      have ⟨hI, _, hru, _⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le hru, (Finset.mem_Icc.mp hI).2⟩
    have hsum1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at hsum1
    have hsum2 : (∑ r ∈ S, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤
        ∑ r ∈ Finset.Icc ⌊u⌋₊ X, (1 : ℝ) / ((r : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity)
    have htail := sum_inv_sq_tail_le ⌊u⌋₊ X (by omega)
    have hfl_ge : u - 2 ≤ (⌊u⌋₊ : ℝ) - 1 := by
      have := Nat.lt_floor_add_one u
      linarith only [this]
    have hdiv : (1 : ℝ) / ((⌊u⌋₊ : ℝ) - 1) ≤ 1 / (u - 2) :=
      one_div_le_one_div_of_le (by linarith only [hu]) hfl_ge
    have h1 : (∑ r ∈ S, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤ 1 / (u - 2) := (hsum2.trans htail).trans hdiv
    have h2 : 2 * (1 / (u - 2)) = 2 / (u - 2) := by ring
    linarith only [hsum1, h1, h2]
  have hS_T : |(∑ r ∈ S, (r : ℝ)⁻¹) - (∑ r ∈ T, (r : ℝ)⁻¹)| ≤ 1 / (u - 2) := by
    have hge : (∑ r ∈ T, (r : ℝ)⁻¹) ≤ ∑ r ∈ S, (r : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_T (fun _ _ _ => by positivity)
    have hle : (∑ r ∈ S, (r : ℝ)⁻¹) ≤ (∑ r ∈ T, (r : ℝ)⁻¹) + (⌊u⌋₊ : ℝ)⁻¹ := by
      have h1 : (∑ r ∈ S, (r : ℝ)⁻¹) ≤ ∑ r ∈ insert ⌊u⌋₊ T, (r : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub_ins (fun _ _ _ => by positivity)
      have h2 : (∑ r ∈ insert ⌊u⌋₊ T, (r : ℝ)⁻¹) ≤ (⌊u⌋₊ : ℝ)⁻¹ + ∑ r ∈ T, (r : ℝ)⁻¹ := by
        by_cases hm : ⌊u⌋₊ ∈ T
        · rw [Finset.insert_eq_of_mem hm]
          have : (0 : ℝ) ≤ (⌊u⌋₊ : ℝ)⁻¹ := by positivity
          linarith only [this]
        · rw [Finset.sum_insert hm]
      linarith only [h1, h2]
    rw [abs_of_nonneg (by linarith only [hge])]
    have hfl_ge : u - 2 ≤ (⌊u⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one u
      linarith only [this]
    have hinv : (⌊u⌋₊ : ℝ)⁻¹ ≤ 1 / (u - 2) := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by linarith only [hu]) hfl_ge
    linarith only [hle, hinv]
  have hT_eq : (∑ r ∈ T, (r : ℝ)⁻¹) =
      (∑ r ∈ Nat.primesLE ⌊v⌋₊, (r : ℝ)⁻¹) - (∑ r ∈ Nat.primesLE ⌊u⌋₊, (r : ℝ)⁻¹) := by
    have hsub : Nat.primesLE ⌊u⌋₊ ⊆ Nat.primesLE ⌊v⌋₊ := by
      intro r hr
      exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hr).1.trans hfl_uv, Nat.prime_of_mem_primesLE hr⟩
    exact Finset.sum_sdiff_eq_sub hsub
  have hmert_v := abs_mertens_two_sub_le (x := v) (by linarith only [hu, huv])
  have hmert_u := abs_mertens_two_sub_le (x := u) (by linarith only [hu])
  have hT_mert : |(∑ r ∈ T, (r : ℝ)⁻¹) - (Real.log (Real.log v) - Real.log (Real.log u))| ≤
      (4 * mertensOneBound) / Real.log u := by
    rw [hT_eq]
    have hrew : (∑ r ∈ Nat.primesLE ⌊v⌋₊, (r : ℝ)⁻¹) - (∑ r ∈ Nat.primesLE ⌊u⌋₊, (r : ℝ)⁻¹) -
        (Real.log (Real.log v) - Real.log (Real.log u)) =
        ((∑ r ∈ Nat.primesLE ⌊v⌋₊, (r : ℝ)⁻¹) - (Real.log (Real.log v) + meisselMertensConstant)) -
        ((∑ r ∈ Nat.primesLE ⌊u⌋₊, (r : ℝ)⁻¹) - (Real.log (Real.log u) + meisselMertensConstant)) := by
      ring
    rw [hrew]
    have htri := abs_sub
      ((∑ r ∈ Nat.primesLE ⌊v⌋₊, (r : ℝ)⁻¹) - (Real.log (Real.log v) + meisselMertensConstant))
      ((∑ r ∈ Nat.primesLE ⌊u⌋₊, (r : ℝ)⁻¹) - (Real.log (Real.log u) + meisselMertensConstant))
    have hmert_b : 0 ≤ mertensOneBound := by
      have h0 : 0 ≤ |(∑ p ∈ Nat.primesLE ⌊u⌋₊, (p : ℝ)⁻¹) - (Real.log (Real.log u) + meisselMertensConstant)| :=
        abs_nonneg _
      have hle := h0.trans hmert_u
      have hmul := mul_nonneg hle hlogu.le
      rw [div_mul_cancel₀ _ hlogu.ne'] at hmul
      linarith only [hmul]
    have hdiv_v : (2 * mertensOneBound) / Real.log v ≤ (2 * mertensOneBound) / Real.log u :=
      div_le_div_of_nonneg_left (by linarith only [hmert_b]) hlogu hlog_mono
    have hadd_eq : (2 * mertensOneBound) / Real.log u + (2 * mertensOneBound) / Real.log u =
        (4 * mertensOneBound) / Real.log u := by ring
    linarith only [htri, hmert_v, hmert_u, hdiv_v, hadd_eq]
  have hsum_split : (∑ r ∈ S, (1 : ℝ) / ((r : ℝ) - 1)) -
      (Real.log (Real.log v) - Real.log (Real.log u)) =
      (∑ r ∈ S, ((1 : ℝ) / ((r : ℝ) - 1) - (r : ℝ)⁻¹)) +
      ((∑ r ∈ S, (r : ℝ)⁻¹) - (∑ r ∈ T, (r : ℝ)⁻¹)) +
      ((∑ r ∈ T, (r : ℝ)⁻¹) - (Real.log (Real.log v) - Real.log (Real.log u))) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsum_split]
  have h1 := abs_add_le
    ((∑ r ∈ S, ((1 : ℝ) / ((r : ℝ) - 1) - (r : ℝ)⁻¹)) +
      ((∑ r ∈ S, (r : ℝ)⁻¹) - (∑ r ∈ T, (r : ℝ)⁻¹)))
    ((∑ r ∈ T, (r : ℝ)⁻¹) - (Real.log (Real.log v) - Real.log (Real.log u)))
  have h2 := abs_add_le
    (∑ r ∈ S, ((1 : ℝ) / ((r : ℝ) - 1) - (r : ℝ)⁻¹))
    ((∑ r ∈ S, (r : ℝ)⁻¹) - (∑ r ∈ T, (r : ℝ)⁻¹))
  have hpos_u2 : 0 ≤ (1 : ℝ) / (u - 2) := div_nonneg zero_le_one (by linarith only [hu])
  have hadd_u2 : 2 / (u - 2) + 1 / (u - 2) + 1 / (u - 2) = 4 / (u - 2) := by ring
  linarith only [h1, h2, hdiff_inv, hS_T, hT_mert, hpos_u2, hadd_u2]

private lemma rpow_le_iff_le_rpow_inv {r X : ℕ} {α : ℝ} (_hr : 1 ≤ r) (_hX : 1 ≤ X) (hα : 0 < α) :
    (r : ℝ) ^ α ≤ (X : ℝ) ↔ (r : ℝ) ≤ (X : ℝ) ^ (1 / α) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  constructor
  · intro h
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hr0 α) h (by positivity : (0 : ℝ) ≤ 1 / α)
    rw [← Real.rpow_mul hr0, mul_one_div_cancel hα.ne', Real.rpow_one] at h1
    exact h1
  · intro h
    have h1 := Real.rpow_le_rpow hr0 h hα.le
    rw [← Real.rpow_mul hX0, one_div_mul_cancel hα.ne', Real.rpow_one] at h1
    exact h1

private lemma nat_pow_le_iff_le_rpow {r X k : ℕ} (hk : 0 < k) :
    r ^ k ≤ X ↔ (r : ℝ) ≤ (X : ℝ) ^ (1 / (k : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro h
    have hrk : (r : ℝ) ^ (k : ℝ) ≤ (X : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hr0 (k : ℝ)) hrk (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_mul hr0, mul_one_div_cancel hk0.ne', Real.rpow_one] at h1
    exact h1
  · intro h
    have h1 := Real.rpow_le_rpow hr0 h hk0.le
    rw [← Real.rpow_mul hX0, one_div_mul_cancel hk0.ne', Real.rpow_one, Real.rpow_natCast] at h1
    exact_mod_cast h1

private lemma le_nat_pow_iff_rpow_le {r X k : ℕ} (hk : 0 < k) :
    X ≤ r ^ k ↔ (X : ℝ) ^ (1 / (k : ℝ)) ≤ (r : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro h
    have hrk : (X : ℝ) ≤ (r : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h
    have h1 := Real.rpow_le_rpow hX0 hrk (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_mul hr0, mul_one_div_cancel hk0.ne', Real.rpow_one] at h1
    exact h1
  · intro h
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) h hk0.le
    rw [← Real.rpow_mul hX0, one_div_mul_cancel hk0.ne', Real.rpow_one, Real.rpow_natCast] at h1
    exact_mod_cast h1

private lemma Itrim_eq_filter_rpow {X : ℕ} {α : ℝ} (hX : 1 ≤ X) (hα24 : 24 < α) :
    Itrim X α = (Finset.Icc 1 X).filter
      (fun r : ℕ => r.Prime ∧ (X : ℝ) ^ (1 / (42 : ℝ)) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (X : ℝ) ^ (1 / α)) := by
  ext r
  simp only [Itrim, Iset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hr1, hrX⟩, hrP, _, h42⟩, hα⟩
    refine ⟨⟨hr1, hrX⟩, hrP, (le_nat_pow_iff_rpow_le (by decide : 0 < 42)).mp h42,
      (rpow_le_iff_le_rpow_inv hr1 hX (by linarith only [hα24])).mp hα⟩
  · rintro ⟨⟨hr1, hrX⟩, hrP, h42, hα⟩
    have hα_le : (r : ℝ) ^ α ≤ (X : ℝ) :=
      (rpow_le_iff_le_rpow_inv hr1 hX (by linarith only [hα24])).mpr hα
    have h24_le : (r : ℝ) ≤ (X : ℝ) ^ (1 / (24 : ℝ)) := by
      refine hα.trans ?_
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      exact Real.rpow_le_rpow_of_exponent_le hX1
        (one_div_le_one_div_of_le (by norm_num) hα24.le)
    refine ⟨⟨⟨hr1, hrX⟩, hrP,
      (nat_pow_le_iff_le_rpow (by decide : 0 < 24)).mpr h24_le,
      (le_nat_pow_iff_rpow_le (by decide : 0 < 42)).mpr h42⟩, hα_le⟩

private lemma Istrip_sub_filter_rpow {X : ℕ} {α : ℝ} (_hX : 1 ≤ X) (hα24 : 24 < α) :
    Istrip X α ⊆ (Finset.Icc 1 X).filter
      (fun r : ℕ => r.Prime ∧ (X : ℝ) ^ (1 / α) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (X : ℝ) ^ (1 / (24 : ℝ))) := by
  intro r hr
  have ⟨hI, hgt⟩ := Finset.mem_filter.mp hr
  have ⟨hI_icc, hrP, h24, _⟩ := Finset.mem_filter.mp hI
  have ⟨hr1, hrX⟩ := Finset.mem_Icc.mp hI_icc
  have hge : (X : ℝ) ^ (1 / α) ≤ (r : ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg X) hgt.le (by positivity : (0 : ℝ) ≤ 1 / α)
    rw [← Real.rpow_mul (Nat.cast_nonneg r), mul_one_div_cancel (by linarith only [hα24] : α ≠ 0),
      Real.rpow_one] at h1
    exact h1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrX⟩, hrP, hge,
    (nat_pow_le_iff_le_rpow (by decide : 0 < 24)).mp h24⟩

private lemma tendsto_sum_inv_totient_Itrim (α : ℝ) (hα24 : 24 < α) (hα42 : α < 42) :
    Tendsto (fun X : ℕ => ∑ r ∈ Itrim X α, (1 : ℝ) / ((r : ℝ) - 1)) atTop
      (𝓝 (Real.log (42 / α))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_rpow_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / (42 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev : ∀ᶠ X : ℕ in atTop,
      |(∑ r ∈ Itrim X α, (1 : ℝ) / ((r : ℝ) - 1)) - Real.log (42 / α)| < ε := by
    filter_upwards [eventually_ge_atTop (4 ^ 42 + 1),
      h_rpow_top.eventually_ge_atTop (max 4 (2 + 8 / ε)),
      hlog_top.eventually_ge_atTop (max 1 (42 * (4 * max mertensOneBound 0 + 1) * 2 / ε))]
      with X hXbig hu_big hlog_big
    have hX1 : 1 ≤ X := by omega
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    let u : ℝ := (X : ℝ) ^ (1 / (42 : ℝ))
    let v : ℝ := (X : ℝ) ^ (1 / α)
    have hu4 : 4 ≤ u := (le_max_left _ _).trans hu_big
    have huv : u ≤ v := Real.rpow_le_rpow_of_exponent_le hX1r
      (one_div_le_one_div_of_le (by linarith only [hα24]) hα42.le)
    have hv_le_X : v ≤ (X : ℝ) := by
      calc
        v ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1r
          (by rw [div_le_one (by linarith only [hα24])]; linarith only [hα24])
        _ = (X : ℝ) := Real.rpow_one _
    have hvX : ⌊v⌋₊ ≤ X := Nat.floor_le_of_le hv_le_X
    have hlog_eq : Real.log (Real.log v) - Real.log (Real.log u) = Real.log (42 / α) := by
      have hlogX : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        ((le_max_left _ _).trans hlog_big)
      have hlv : Real.log v = (1 / α) * Real.log (X : ℝ) := Real.log_rpow hXpos (1 / α)
      have hlu : Real.log u = (1 / (42 : ℝ)) * Real.log (X : ℝ) := Real.log_rpow hXpos (1 / 42)
      rw [hlv, hlu, ← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp [hlogX.ne', (show α ≠ 0 by linarith only [hα24])]
    have happrox := sum_inv_primes_Icc_approx hu4 huv hvX
    rw [← Itrim_eq_filter_rpow hX1 hα24, hlog_eq] at happrox
    have h1 : (4 * mertensOneBound) / Real.log u < ε / 2 := by
      have hlu : Real.log u = Real.log (X : ℝ) / 42 := by
        dsimp only [u]; rw [Real.log_rpow hXpos]; ring
      rw [hlu]
      have hlog_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num)
        ((le_max_left _ _).trans hlog_big)
      have hlog_ge : 42 * (4 * max mertensOneBound 0 + 1) * 2 / ε ≤ Real.log (X : ℝ) :=
        (le_max_right _ _).trans hlog_big
      have hmb : mertensOneBound ≤ max mertensOneBound 0 := le_max_left _ _
      have hmb0 : 0 ≤ max mertensOneBound 0 := le_max_right _ _
      have hdiv_pos : 0 < Real.log (X : ℝ) / 42 := by positivity
      rw [div_lt_iff₀ hdiv_pos]
      have hmul := (div_le_iff₀ hε).mp hlog_ge
      nlinarith only [hmul, hmb, hmb0, hε]
    have h2 : 4 / (u - 2) ≤ ε / 2 := by
      have hu2 : 2 + 8 / ε ≤ u := (le_max_right _ _).trans hu_big
      have hu2_pos : 0 < u - 2 := by linarith only [hu4]
      rw [div_le_iff₀ hu2_pos]
      have hmul : 8 ≤ (u - 2) * ε := by
        have := (div_le_iff₀ hε).mp (show 8 / ε ≤ u - 2 by linarith only [hu2])
        linarith only [this]
      linarith only [hmul]
    linarith only [happrox, h1, h2]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N₀, fun X hX => by simpa [Real.dist_eq] using hN₀ X hX⟩

private lemma eventually_sum_inv_totient_Istrip_le (α η : ℝ) (hα24 : 24 < α) (_hα42 : α < 42)
    (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      (∑ r ∈ Istrip X α, (1 : ℝ) / ((r : ℝ) - 1)) ≤ Real.log (α / 24) + η := by
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_rpow_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / α)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (4 ^ 42 + 1),
    h_rpow_top.eventually_ge_atTop (max 4 (2 + 8 / η)),
    hlog_top.eventually_ge_atTop (max 1 (α * (4 * max mertensOneBound 0 + 1) * 2 / η))]
    with X hXbig hu_big hlog_big
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  let u : ℝ := (X : ℝ) ^ (1 / α)
  let v : ℝ := (X : ℝ) ^ (1 / (24 : ℝ))
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu_big
  have huv : u ≤ v := Real.rpow_le_rpow_of_exponent_le hX1r
    (one_div_le_one_div_of_le (by norm_num) hα24.le)
  have hv_le_X : v ≤ (X : ℝ) := by
    calc
      v ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1r (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have hvX : ⌊v⌋₊ ≤ X := Nat.floor_le_of_le hv_le_X
  have hsub := Istrip_sub_filter_rpow hX1 hα24
  have hle_sum : (∑ r ∈ Istrip X α, (1 : ℝ) / ((r : ℝ) - 1)) ≤
      ∑ r ∈ (Finset.Icc 1 X).filter (fun r : ℕ => r.Prime ∧ u ≤ (r : ℝ) ∧ (r : ℝ) ≤ v),
        (1 : ℝ) / ((r : ℝ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => ?_)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2.1.two_le
    exact div_nonneg zero_le_one (by linarith only [hr2])
  have hlog_eq : Real.log (Real.log v) - Real.log (Real.log u) = Real.log (α / 24) := by
    have hlogX : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      ((le_max_left _ _).trans hlog_big)
    have hlv : Real.log v = (1 / (24 : ℝ)) * Real.log (X : ℝ) := Real.log_rpow hXpos (1 / 24)
    have hlu : Real.log u = (1 / α) * Real.log (X : ℝ) := Real.log_rpow hXpos (1 / α)
    rw [hlv, hlu, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [hlogX.ne', (show α ≠ 0 by linarith only [hα24])]
  have happrox := sum_inv_primes_Icc_approx hu4 huv hvX
  rw [hlog_eq] at happrox
  have h1 : (4 * mertensOneBound) / Real.log u ≤ η / 2 := by
    have hlu : Real.log u = Real.log (X : ℝ) / α := by
      dsimp only [u]; rw [Real.log_rpow hXpos]; ring
    rw [hlu]
    have hlog_ge : α * (4 * max mertensOneBound 0 + 1) * 2 / η ≤ Real.log (X : ℝ) :=
      (le_max_right _ _).trans hlog_big
    have hmb : mertensOneBound ≤ max mertensOneBound 0 := le_max_left _ _
    have hmb0 : 0 ≤ max mertensOneBound 0 := le_max_right _ _
    have hlog_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num)
      ((le_max_left _ _).trans hlog_big)
    have hdiv_pos : 0 < Real.log (X : ℝ) / α := div_pos hlog_pos (by linarith only [hα24])
    rw [div_le_iff₀ hdiv_pos]
    have hmul := (div_le_iff₀ hη).mp hlog_ge
    have hmul' : (4 * max mertensOneBound 0 + 1) * 2 ≤ η * (Real.log (X : ℝ) / α) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith only [hα24])]
      nlinarith only [hmul]
    nlinarith only [hmul', hmb, hmb0, hdiv_pos, hη]
  have h2 : 4 / (u - 2) ≤ η / 2 := by
    have hu2 : 2 + 8 / η ≤ u := (le_max_right _ _).trans hu_big
    have hu2_pos : 0 < u - 2 := by linarith only [hu4]
    rw [div_le_iff₀ hu2_pos]
    have hmul : 8 ≤ (u - 2) * η := by
      have := (div_le_iff₀ hη).mp (show 8 / η ≤ u - 2 by linarith only [hu2])
      linarith only [this]
    linarith only [hmul]
  have hle2 := (le_abs_self _).trans happrox
  linarith only [hle_sum, hle2, h1, h2]

/-! ### 3. Connecting `Pset X` to `thetaAP` and bounding Bombieri-Vinogradov errors -/

private lemma sum_Pset_modEq_eq_thetaAP_sub {X q c : ℕ} (hX : 4 ≤ X) :
    (∑ p ∈ (Pset X).filter (fun p => p ≡ c [MOD q]), Real.log (p : ℝ)) =
      thetaAP ((X - 2 : ℕ) : ℝ) q c - thetaAP ((X / 2 : ℕ) : ℝ) q c := by
  unfold thetaAP Pset
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsplit : Finset.Icc 1 (X - 2) = Finset.Icc 1 (X / 2) ∪ Finset.Ioc (X / 2) (X - 2) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (X / 2)) (Finset.Ioc (X / 2) (X - 2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_Icc.mp h1).2
    have := (Finset.mem_Ioc.mp h2).1
    omega
  have hfilt : ((Finset.Icc 1 (X - 2)).filter (fun p => p.Prime ∧ p ≡ c [MOD q])) =
      ((Finset.Icc 1 (X / 2)).filter (fun p => p.Prime ∧ p ≡ c [MOD q])) ∪
      ((Finset.Ioc (X / 2) (X - 2)).filter (fun p => p.Prime ∧ p ≡ c [MOD q])) := by
    rw [hsplit, Finset.filter_union]
  have hdisj_f : Disjoint
      ((Finset.Icc 1 (X / 2)).filter (fun p => p.Prime ∧ p ≡ c [MOD q]))
      ((Finset.Ioc (X / 2) (X - 2)).filter (fun p => p.Prime ∧ p ≡ c [MOD q])) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hEq : ((Finset.Ioc (X / 2) (X - 2)).filter Nat.Prime).filter (fun p => p ≡ c [MOD q]) =
      (Finset.Ioc (X / 2) (X - 2)).filter (fun p => p.Prime ∧ p ≡ c [MOD q]) := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  rw [hEq, hfilt, Finset.sum_union hdisj_f]
  ring

private lemma eventually_rpow_le_sqrt_div_log_pow {θ B : ℝ} (hθ : θ < 1 / 2) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ θ ≤ ((X / 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) ^ B ∧
      (X : ℝ) ^ θ ≤ ((X - 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / Real.log ((X - 2 : ℕ) : ℝ) ^ B := by
  let δ : ℝ := (1 / 2 - θ) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hθ]
  let B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right B 0
  have hBB' : B ≤ B' := le_max_left B 0
  have h_o := (isLittleO_log_rpow_rpow_atTop B' hδ).bound (by norm_num : (0 : ℝ) < 1 / 4)
  have h_o' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o
  have hlog_top : Tendsto (fun X : ℕ => Real.log ((X / 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    refine tendsto_atTop_atTop.mpr fun b => ⟨2 * (⌈max b 0⌉₊ + 1), fun X hX => ?_⟩
    have h1 : ⌈max b 0⌉₊ + 1 ≤ X / 2 := by omega
    have h2 : (⌈max b 0⌉₊ : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈max b 0⌉₊ ≤ X / 2)
    exact (le_max_left b 0).trans ((Nat.le_ceil _).trans h2)
  have hXδ_top : Tendsto (fun X : ℕ => (X : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_o', hlog_top.eventually_ge_atTop (1 : ℝ),
    hXδ_top.eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (100 : ℕ)]
    with X hXo hlog_half hXδ hX100
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hhalf_ge : (X : ℝ) / 4 ≤ ((X / 2 : ℕ) : ℝ) := by
    have : X ≤ 4 * (X / 2) := by omega
    have h1 : (X : ℝ) ≤ 4 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith only [h1]
  have hhalf_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (Nat.div_le_self X 2)
  have hsub_ge : (X : ℝ) / 4 ≤ ((X - 2 : ℕ) : ℝ) := by
    have : X ≤ 4 * (X - 2) := by omega
    have h1 : (X : ℝ) ≤ 4 * ((X - 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith only [h1]
  have hsub_le : ((X - 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.sub_le X 2)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) :=
    hlog_half.trans (Real.log_le_log (by linarith only [hhalf_ge, hXpos]) hhalf_le)
  have hlogB : Real.log (X : ℝ) ^ B' ≤ (1 / 4 : ℝ) * (X : ℝ) ^ δ := by
    have h1 : |Real.log (X : ℝ) ^ B'| ≤ (1 / 4 : ℝ) * |(X : ℝ) ^ δ| := by
      simpa only [Real.norm_eq_abs] using hXo
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith only [hlogX_ge1]) _),
      abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h1
    exact h1
  have hbound : ∀ y : ℝ, (X : ℝ) / 4 ≤ y → y ≤ (X : ℝ) → 1 ≤ Real.log y →
      (X : ℝ) ^ θ ≤ y ^ (1 / 2 : ℝ) / Real.log y ^ B := by
    intro y hy_ge hy_le hlogy
    have hy_pos : 0 < y := by linarith only [hy_ge, hXpos]
    have hlog_pow : Real.log y ^ B ≤ Real.log (X : ℝ) ^ B' := by
      calc
        Real.log y ^ B ≤ Real.log y ^ B' := Real.rpow_le_rpow_of_exponent_le hlogy hBB'
        _ ≤ Real.log (X : ℝ) ^ B' := Real.rpow_le_rpow (by linarith only [hlogy])
            (Real.log_le_log hy_pos hy_le) hB'
    have hden_pos : 0 < Real.log y ^ B := Real.rpow_pos_of_pos (by linarith only [hlogy]) B
    rw [le_div_iff₀ hden_pos]
    have hy_sqrt : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ) := by
      have h4 : ((X : ℝ) / 4) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.div_rpow hXpos.le (by norm_num)]
        have h4s : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow]
          norm_num
        rw [h4s]
        ring
      rw [← h4]
      exact Real.rpow_le_rpow (by positivity) hy_ge (by norm_num)
    have hmul1 : (X : ℝ) ^ θ * Real.log y ^ B ≤ (X : ℝ) ^ θ * ((1 / 4 : ℝ) * (X : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left (hlog_pow.trans hlogB) (Real.rpow_nonneg hXpos.le _)
    have hmul2 : (X : ℝ) ^ θ * ((1 / 4 : ℝ) * (X : ℝ) ^ δ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hpow_sum : (X : ℝ) ^ θ * (X : ℝ) ^ δ * (X : ℝ) ^ δ = (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        congr 1
        dsimp only [δ]
        ring
      have hpos_td : 0 ≤ (X : ℝ) ^ θ * (X : ℝ) ^ δ := by positivity
      have hstep := mul_le_mul_of_nonneg_left hXδ hpos_td
      have h1 : (X : ℝ) ^ θ * (X : ℝ) ^ δ * 4 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hstep.trans_eq hpow_sum
      linarith only [h1, hpos_td]
    exact (hmul1.trans hmul2).trans hy_sqrt
  have hlog_sub : (1 : ℝ) ≤ Real.log ((X - 2 : ℕ) : ℝ) :=
    hlog_half.trans (Real.log_le_log (by linarith only [hhalf_ge, hXpos])
      (by exact_mod_cast (by omega : X / 2 ≤ X - 2)))
  exact ⟨hbound _ hhalf_ge hhalf_le hlog_half, hbound _ hsub_ge hsub_le hlog_sub⟩

/-! ### 4. Trimmed moments via CRT + Bombieri-Vinogradov -/

private lemma trimmed_moment_asymptotic (α : ℝ) (hα24 : 24 < α) (hα42 : α < 42)
    (a b : ℕ) (hab : a + b ≤ 12) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      |trimSum X α a b - (X : ℝ) * (Real.log (42 / α)) ^ (a + b) / (2 * a.factorial * b.factorial)| ≤
        η * (X : ℝ) := by
  obtain ⟨B_bv, C_bv, hC_bv, hBV⟩ := bombieriVinogradov_theta 1
  have hθ_lt : (12 : ℝ) / α < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith only [hα24]) (by norm_num)]
    linarith only [hα24]
  have hQ_ev := eventually_rpow_le_sqrt_div_log_pow (θ := (12 : ℝ) / α) (B := B_bv) hθ_lt
  have hS1_tendsto := tendsto_sum_inv_totient_Itrim α hα24 hα42
  have hpow_tendsto : Tendsto
      (fun X : ℕ => (∑ r ∈ Itrim X α, (1 : ℝ) / ((r : ℝ) - 1)) ^ (a + b)) atTop
      (𝓝 ((Real.log (42 / α)) ^ (a + b))) :=
    hS1_tendsto.pow (a + b)
  let fac : ℝ := (a.factorial : ℝ) * (b.factorial : ℝ)
  have hfac_pos : 0 < fac := by
    dsimp only [fac]
    have ha := Nat.factorial_pos a
    have hb := Nat.factorial_pos b
    positivity
  have hpow_close : ∀ᶠ X : ℕ in atTop,
      |(∑ r ∈ Itrim X α, (1 : ℝ) / ((r : ℝ) - 1)) ^ (a + b) - (Real.log (42 / α)) ^ (a + b)| ≤
        (η / 4) * fac := by
    have := (Metric.tendsto_atTop.mp hpow_tendsto) ((η / 4) * fac) (by positivity)
    obtain ⟨N₁, hN₁⟩ := this
    exact eventually_atTop.mpr ⟨N₁, fun X hX => (by simpa [Real.dist_eq] using (hN₁ X hX).le)⟩
  have hS1_bdd : ∀ᶠ X : ℕ in atTop, (∑ r ∈ Itrim X α, (1 : ℝ) / ((r : ℝ) - 1)) ≤ 2 := by
    have hlog_lt : Real.log (42 / α) < 1 := by
      have hlt : 42 / α < Real.exp 1 := by
        have h1 : 42 / α < 42 / 24 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hα24
        linarith [Real.exp_one_gt_d9]
      have h2 := Real.log_lt_log (by positivity) hlt
      rwa [Real.log_exp] at h2
    have := (Metric.tendsto_atTop.mp hS1_tendsto) (1 - Real.log (42 / α)) (by linarith only [hlog_lt])
    obtain ⟨N₁, hN₁⟩ := this
    refine eventually_atTop.mpr ⟨N₁, fun X hX => ?_⟩
    have hdist := hN₁ X hX
    rw [Real.dist_eq] at hdist
    have := (le_abs_self _).trans hdist.le
    linarith only [this, hlog_lt]
  have h_rpow_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / (42 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp tendsto_natCast_atTop_atTop
  have hlog_half_top : Tendsto (fun X : ℕ => Real.log ((X / 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    refine tendsto_atTop_atTop.mpr fun b => ⟨2 * (⌈max b 0⌉₊ + 1), fun X hX => ?_⟩
    have h2 : (⌈max b 0⌉₊ : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈max b 0⌉₊ ≤ X / 2)
    exact (le_max_left b 0).trans ((Nat.le_ceil _).trans h2)
  filter_upwards [hQ_ev, hpow_close, hS1_bdd,
    h_rpow_top.eventually_ge_atTop (max 5 (2 + 4 * ((a + b : ℕ) : ℝ) ^ 2 * 2 ^ (a + b) / ((η / 4) * fac) + 1)),
    hlog_half_top.eventually_ge_atTop (max 1 (4096 * 2 * C_bv / (η / 4))),
    eventually_ge_atTop (max (4 ^ 42 + 100) (⌈3 * 2 ^ (a + b) / (η / 4)⌉₊ + 10))]
    with X hQX hpowC hS1B hrpowB hlogHB hXbig
  have hX42 : 4 ^ 42 < X := by
    have := (le_max_left (4 ^ 42 + 100) _).trans hXbig
    omega
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX100 : 100 ≤ X := by
    have := (le_max_left (4 ^ 42 + 100) _).trans hXbig
    omega
  let U := Itrim X α
  let Pairs := ((U.powersetCard a) ×ˢ (U.powersetCard b)).filter (fun z => Disjoint z.1 z.2)
  -- Step A: Rewrite trimSum as a sum over disjoint pairs (A, B) ∈ Pairs
  have hswap : trimSum X α a b =
      ∑ z ∈ Pairs,
        ∑ p ∈ (Pset X).filter (fun p => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2)),
          Real.log (p : ℝ) := by
    unfold trimSum
    have hinner : ∀ p ∈ Pset X,
        Real.log (p : ℝ) * (((Rtrim X α (p + 2)).card.choose a : ℕ) : ℝ) *
          (((Rtrim X α (p - 2)).card.choose b : ℕ) : ℝ) =
        ∑ z ∈ Pairs, if (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2) then Real.log (p : ℝ) else 0 := by
      intro p hp
      have hpI := (Finset.mem_filter.mp hp).1
      have hpP := (Finset.mem_filter.mp hp).2
      have hp_lo : X / 2 < p := (Finset.mem_Ioc.mp hpI).1
      have hp_hi : p ≤ X - 2 := (Finset.mem_Ioc.mp hpI).2
      have hp2 : 2 ≤ p := hpP.two_le
      have hp_sub_pos : 0 < p - 2 := by omega
      have hRt1 : Rtrim X α (p + 2) = U.filter (fun r => r ∣ p + 2) :=
        Rtrim_eq_filter_Itrim (by omega) (by omega)
      have hRt2 : Rtrim X α (p - 2) = U.filter (fun r => r ∣ p - 2) :=
        Rtrim_eq_filter_Itrim hp_sub_pos (by omega)
      have hsum_f : (∑ z ∈ Pairs, if (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2)
          then Real.log (p : ℝ) else 0) =
          ∑ _z ∈ Pairs.filter (fun z => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2)),
            Real.log (p : ℝ) := by
        convert (Finset.sum_filter (s := Pairs)
          (p := fun z => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2))
          (f := fun _ => Real.log (p : ℝ))).symm
      rw [hsum_f, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (Pairs.filter (fun z => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2))).card =
          (Rtrim X α (p + 2)).card.choose a * (Rtrim X α (p - 2)).card.choose b := by
        rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
        congr 1
        ext ⟨A, B⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, hRt1, hRt2]
        constructor
        · rintro ⟨⟨⟨⟨hAU, hAc⟩, ⟨hBU, hBc⟩⟩, _⟩, hAd, hBd⟩
          exact ⟨⟨fun r hr => Finset.mem_filter.mpr ⟨hAU hr, hAd r hr⟩, hAc⟩,
                 ⟨fun s hs => Finset.mem_filter.mpr ⟨hBU hs, hBd s hs⟩, hBc⟩⟩
        · rintro ⟨⟨hAsub, hAc⟩, ⟨hBsub, hBc⟩⟩
          have hAU : A ⊆ U := fun r hr => (Finset.mem_filter.mp (hAsub hr)).1
          have hBU : B ⊆ U := fun s hs => (Finset.mem_filter.mp (hBsub hs)).1
          have hAd : ∀ r ∈ A, r ∣ p + 2 := fun r hr => (Finset.mem_filter.mp (hAsub hr)).2
          have hBd : ∀ s ∈ B, s ∣ p - 2 := fun s hs => (Finset.mem_filter.mp (hBsub hs)).2
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro r hrA hrB
            exact not_dvd_both_shifts hX42 ((Finset.mem_filter.mp (hAU hrA)).1) hp2
              (hAd r hrA) (hBd r hrB)
          exact ⟨⟨⟨⟨hAU, hAc⟩, ⟨hBU, hBc⟩⟩, hdisj⟩, hAd, hBd⟩
      rw [hcard_eq, Nat.cast_mul]
      ring
    calc
      (∑ p ∈ Pset X, Real.log (p : ℝ) * (((Rtrim X α (p + 2)).card.choose a : ℕ) : ℝ) *
          (((Rtrim X α (p - 2)).card.choose b : ℕ) : ℝ))
          = ∑ p ∈ Pset X, ∑ z ∈ Pairs,
              if (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2) then Real.log (p : ℝ) else 0 :=
            Finset.sum_congr rfl hinner
      _ = ∑ z ∈ Pairs, ∑ p ∈ Pset X,
            if (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2) then Real.log (p : ℝ) else 0 :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun z _ => ?_
            exact (Finset.sum_filter (s := Pset X)
              (p := fun p => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2))
              (f := fun p => Real.log (p : ℝ))).symm
  -- Step B: For each z ∈ Pairs, approximate inner sum by (((X-2) - (X/2)) / q.totient)
  let qOf : Finset ℕ × Finset ℕ → ℕ := fun z => (∏ r ∈ z.1, r) * (∏ s ∈ z.2, s)
  let spanX : ℝ := ((X - 2 : ℕ) : ℝ) - ((X / 2 : ℕ) : ℝ)
  have hz_props : ∀ z ∈ Pairs,
      1 ≤ qOf z ∧ (qOf z : ℝ) ≤ (X : ℝ) ^ ((12 : ℝ) / α) ∧
      (qOf z).totient = (∏ r ∈ z.1, (r - 1)) * (∏ s ∈ z.2, (s - 1)) ∧
      |(∑ p ∈ (Pset X).filter (fun p => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2)),
          Real.log (p : ℝ)) - spanX / ((qOf z).totient : ℝ)| ≤
        maxThetaAPError ((X - 2 : ℕ) : ℝ) (qOf z) + maxThetaAPError ((X / 2 : ℕ) : ℝ) (qOf z) := by
    intro z hz
    have ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hz
    have ⟨hz1, hz2⟩ := Finset.mem_product.mp hprod
    have ⟨h1sub, h1card⟩ := Finset.mem_powersetCard.mp hz1
    have ⟨h2sub, h2card⟩ := Finset.mem_powersetCard.mp hz2
    have hA_pr : ∀ r ∈ z.1, r.Prime ∧ 5 ≤ r := fun r hr =>
      let hI := (Finset.mem_filter.mp (h1sub hr)).1
      ⟨(Finset.mem_filter.mp hI).2.1, mem_Iset_ge_five hX42 hI⟩
    have hB_pr : ∀ s ∈ z.2, s.Prime ∧ 5 ≤ s := fun s hs =>
      let hI := (Finset.mem_filter.mp (h2sub hs)).1
      ⟨(Finset.mem_filter.mp hI).2.1, mem_Iset_ge_five hX42 hI⟩
    obtain ⟨hq1, htot, c, hcop, hcrt⟩ := exists_crt_coprime_residue hA_pr hB_pr hdisj
    have hq_le : (qOf z : ℝ) ≤ (X : ℝ) ^ ((12 : ℝ) / α) := by
      have h1 : ∀ r ∈ z.1, (r : ℝ) ≤ (X : ℝ) ^ (1 / α) := fun r hr =>
        (rpow_le_iff_le_rpow_inv (hA_pr r hr).1.one_le hX1 (by linarith only [hα24])).mp
          (Finset.mem_filter.mp (h1sub hr)).2
      have h2 : ∀ s ∈ z.2, (s : ℝ) ≤ (X : ℝ) ^ (1 / α) := fun s hs =>
        (rpow_le_iff_le_rpow_inv (hB_pr s hs).1.one_le hX1 (by linarith only [hα24])).mp
          (Finset.mem_filter.mp (h2sub hs)).2
      have hp1 : ((∏ r ∈ z.1, r : ℕ) : ℝ) ≤ ((X : ℝ) ^ (1 / α)) ^ a := by
        rw [Nat.cast_prod, ← h1card, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun r _ => Nat.cast_nonneg r) h1
      have hp2 : ((∏ s ∈ z.2, s : ℕ) : ℝ) ≤ ((X : ℝ) ^ (1 / α)) ^ b := by
        rw [Nat.cast_prod, ← h2card, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun s _ => Nat.cast_nonneg s) h2
      have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
      calc
        (qOf z : ℝ) = ((∏ r ∈ z.1, r : ℕ) : ℝ) * ((∏ s ∈ z.2, s : ℕ) : ℝ) := by
          dsimp only [qOf]; rw [Nat.cast_mul]
        _ ≤ ((X : ℝ) ^ (1 / α)) ^ a * ((X : ℝ) ^ (1 / α)) ^ b :=
          mul_le_mul hp1 hp2 (by positivity) (by positivity)
        _ = ((X : ℝ) ^ (1 / α)) ^ (a + b) := (pow_add _ a b).symm
        _ = (X : ℝ) ^ (((a + b : ℕ) : ℝ) / α) := by
          rw [← Real.rpow_mul_natCast hXpos.le, one_div_mul_eq_div]
        _ ≤ (X : ℝ) ^ ((12 : ℝ) / α) := by
          refine Real.rpow_le_rpow_of_exponent_le hX1r ?_
          exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by linarith only [hα24])
    have hfilt_eq : (Pset X).filter (fun p => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2)) =
        (Pset X).filter (fun p => p ≡ c [MOD qOf z]) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, h⟩ => ⟨hp, (hcrt p (Finset.mem_filter.mp hp).2.two_le).mp h⟩,
             fun ⟨hp, h⟩ => ⟨hp, (hcrt p (Finset.mem_filter.mp hp).2.two_le).mpr h⟩⟩
    rw [hfilt_eq, sum_Pset_modEq_eq_thetaAP_sub (by omega : 4 ≤ X)]
    have herr1 := abs_thetaAP_sub_le_maxThetaAPError ((X - 2 : ℕ) : ℝ) hq1 hcop
    have herr2 := abs_thetaAP_sub_le_maxThetaAPError ((X / 2 : ℕ) : ℝ) hq1 hcop
    have hrew : thetaAP ((X - 2 : ℕ) : ℝ) (qOf z) c - thetaAP ((X / 2 : ℕ) : ℝ) (qOf z) c -
        spanX / ((qOf z).totient : ℝ) =
        (thetaAP ((X - 2 : ℕ) : ℝ) (qOf z) c - ((X - 2 : ℕ) : ℝ) / ((qOf z).totient : ℝ)) -
        (thetaAP ((X / 2 : ℕ) : ℝ) (qOf z) c - ((X / 2 : ℕ) : ℝ) / ((qOf z).totient : ℝ)) := by
      dsimp only [spanX]; ring
    rw [hrew]
    refine ⟨hq1, hq_le, htot, ?_⟩
    exact (abs_sub _ _).trans (add_le_add herr1 herr2)
  -- Step C: Bound total BV error across all z ∈ Pairs via fiber cardinality ≤ 4096
  let Q : ℝ := (X : ℝ) ^ ((12 : ℝ) / α)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by exact_mod_cast hX1) (by positivity)
  have hbv_sum : |trimSum X α a b - ∑ z ∈ Pairs, spanX / ((qOf z).totient : ℝ)| ≤ (η / 4) * (X : ℝ) := by
    rw [hswap, ← Finset.sum_sub_distrib]
    have h1 : |∑ z ∈ Pairs, ((∑ p ∈ (Pset X).filter
          (fun p => (∀ r ∈ z.1, r ∣ p + 2) ∧ (∀ s ∈ z.2, s ∣ p - 2)), Real.log (p : ℝ)) -
          spanX / ((qOf z).totient : ℝ))| ≤
        ∑ z ∈ Pairs, (maxThetaAPError ((X - 2 : ℕ) : ℝ) (qOf z) +
          maxThetaAPError ((X / 2 : ℕ) : ℝ) (qOf z)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun z hz => (hz_props z hz).2.2.2
    have hmaps : ∀ z ∈ Pairs, qOf z ∈ Finset.Icc 1 ⌊Q⌋₊ := by
      intro z hz
      exact Finset.mem_Icc.mpr ⟨(hz_props z hz).1, Nat.le_floor (hz_props z hz).2.1⟩
    have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := Pairs) (t := Finset.Icc 1 ⌊Q⌋₊)
      (g := qOf) (f := fun z => maxThetaAPError ((X - 2 : ℕ) : ℝ) (qOf z) +
        maxThetaAPError ((X / 2 : ℕ) : ℝ) (qOf z)) hmaps
    have hfib_card : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, (Pairs.filter (fun z => qOf z = q)).card ≤ 4096 := by
      intro q _
      let F := Pairs.filter (fun z => qOf z = q)
      have himg : F.image Prod.fst ⊆ q.primeFactors.powerset := by
        intro A hA
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
        have ⟨hzP, hzq⟩ := Finset.mem_filter.mp hz
        have ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hzP
        have ⟨h1sub, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).1
        refine Finset.mem_powerset.mpr fun r hr => ?_
        have hrP : r.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp (h1sub hr)).1).2.1
        have hqpos : q ≠ 0 := by rw [← hzq]; exact ((hz_props z hzP).1.trans_lt' (by omega)).ne'
        have hrdvd : r ∣ q := by
          rw [← hzq]; exact (Finset.dvd_prod_of_mem _ hr).trans (dvd_mul_right _ _)
        exact Nat.mem_primeFactors.mpr ⟨hrP, hrdvd, hqpos⟩
      have hinj : Set.InjOn Prod.fst (F : Set (Finset ℕ × Finset ℕ)) := by
        intro z₁ hz₁ z₂ hz₂ heq
        have ⟨hz₁P, hzq₁⟩ := Finset.mem_filter.mp hz₁
        have ⟨hz₂P, hzq₂⟩ := Finset.mem_filter.mp hz₂
        have hpf : ∀ z ∈ Pairs, qOf z = q → q.primeFactors = z.1 ∪ z.2 := by
          intro z hzP hzq
          have ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hzP
          have h1sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).1).1
          have h2sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).2).1
          have hU_pr : ∀ r ∈ z.1 ∪ z.2, r.Prime := by
            intro r hr
            rcases Finset.mem_union.mp hr with h1 | h2
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (h1sub h1)).1).2.1
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (h2sub h2)).1).2.1
          have hprod_eq : ∏ r ∈ z.1 ∪ z.2, r = q := by
            rw [Finset.prod_union hdisj]; exact hzq
          rw [← hprod_eq]
          exact Nat.primeFactors_prod hU_pr
        have hp1 := hpf z₁ hz₁P hzq₁
        have hp2 := hpf z₂ hz₂P hzq₂
        have hd1 := (Finset.mem_filter.mp hz₁P).2
        have hd2 := (Finset.mem_filter.mp hz₂P).2
        have h2eq : z₁.2 = z₂.2 := by
          have e1 : q.primeFactors \ z₁.1 = z₁.2 := by rw [hp1, Finset.union_sdiff_cancel_left hd1]
          have e2 : q.primeFactors \ z₂.1 = z₂.2 := by rw [hp2, Finset.union_sdiff_cancel_left hd2]
          rw [← e1, ← e2, heq]
        exact Prod.ext heq h2eq
      by_cases hne : F.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have ⟨hz₀P, hzq₀⟩ := Finset.mem_filter.mp hz₀
        have ⟨hprod₀, hdisj₀⟩ := Finset.mem_filter.mp hz₀P
        have ⟨h1sub₀, h1c₀⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod₀).1
        have ⟨h2sub₀, h2c₀⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod₀).2
        have hU_pr : ∀ r ∈ z₀.1 ∪ z₀.2, r.Prime := by
          intro r hr
          rcases Finset.mem_union.mp hr with h1 | h2
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (h1sub₀ h1)).1).2.1
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (h2sub₀ h2)).1).2.1
        have hpf_eq : q.primeFactors = z₀.1 ∪ z₀.2 := by
          have : ∏ r ∈ z₀.1 ∪ z₀.2, r = q := by rw [Finset.prod_union hdisj₀]; exact hzq₀
          rw [← this]; exact Nat.primeFactors_prod hU_pr
        have hcard_pf : q.primeFactors.card = a + b := by
          rw [hpf_eq, Finset.card_union_of_disjoint hdisj₀, h1c₀, h2c₀]
        calc
          F.card = (F.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ q.primeFactors.powerset.card := Finset.card_le_card himg
          _ = 2 ^ q.primeFactors.card := Finset.card_powerset _
          _ = 2 ^ (a + b) := by rw [hcard_pf]
          _ ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hab
          _ = 4096 := by decide
      · change F.card ≤ 4096
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have h2 : (∑ z ∈ Pairs, (maxThetaAPError ((X - 2 : ℕ) : ℝ) (qOf z) +
          maxThetaAPError ((X / 2 : ℕ) : ℝ) (qOf z))) ≤
        4096 * ((∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaAPError ((X - 2 : ℕ) : ℝ) q) +
          (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaAPError ((X / 2 : ℕ) : ℝ) q)) := by
      rw [← hfib_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hconst : (∑ z ∈ Pairs.filter (fun z => qOf z = q),
          (maxThetaAPError ((X - 2 : ℕ) : ℝ) (qOf z) +
            maxThetaAPError ((X / 2 : ℕ) : ℝ) (qOf z))) =
          ((Pairs.filter (fun z => qOf z = q)).card : ℝ) *
            (maxThetaAPError ((X - 2 : ℕ) : ℝ) q + maxThetaAPError ((X / 2 : ℕ) : ℝ) q) := by
        have hEq : ∀ z ∈ Pairs.filter (fun z => qOf z = q),
            maxThetaAPError ((X - 2 : ℕ) : ℝ) (qOf z) + maxThetaAPError ((X / 2 : ℕ) : ℝ) (qOf z) =
            maxThetaAPError ((X - 2 : ℕ) : ℝ) q + maxThetaAPError ((X / 2 : ℕ) : ℝ) q := by
          intro z hz; rw [(Finset.mem_filter.mp hz).2]
        rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card q hq) ?_
      exact add_nonneg (maxThetaAPError_nonneg _ _) (maxThetaAPError_nonneg _ _)
    have hbv1 := hBV (x := ((X - 2 : ℕ) : ℝ)) (Q := Q) (by exact_mod_cast (by omega : 2 ≤ X - 2)) hQ1 hQX.2
    have hbv2 := hBV (x := ((X / 2 : ℕ) : ℝ)) (Q := Q) (by exact_mod_cast (by omega : 2 ≤ X / 2)) hQ1 hQX.1
    rw [Real.rpow_one] at hbv1 hbv2
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((X / 2 : ℕ) : ℝ) := (le_max_left _ _).trans hlogHB
    have hlog_ge2 : Real.log ((X / 2 : ℕ) : ℝ) ≤ Real.log ((X - 2 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < X / 2))
        (by exact_mod_cast (by omega : X / 2 ≤ X - 2))
    have hbv1' : C_bv * ((X - 2 : ℕ) : ℝ) / Real.log ((X - 2 : ℕ) : ℝ) ≤
        C_bv * (X : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) := by
      calc
        C_bv * ((X - 2 : ℕ) : ℝ) / Real.log ((X - 2 : ℕ) : ℝ)
            ≤ C_bv * (X : ℝ) / Real.log ((X - 2 : ℕ) : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith only [hlog_ge1, hlog_ge2])
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le X 2) hC_bv.le
        _ ≤ C_bv * (X : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith only [hlog_ge1]) hlog_ge2
    have hbv2' : C_bv * ((X / 2 : ℕ) : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) ≤
        C_bv * (X : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith only [hlog_ge1])
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_self X 2) hC_bv.le
    have hlog_big : 4096 * 2 * C_bv / (η / 4) ≤ Real.log ((X / 2 : ℕ) : ℝ) :=
      (le_max_right _ _).trans hlogHB
    have hsmall : 4096 * (C_bv * (X : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) +
        C_bv * (X : ℝ) / Real.log ((X / 2 : ℕ) : ℝ)) ≤ (η / 4) * (X : ℝ) := by
      have hrew : 4096 * (C_bv * (X : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) +
          C_bv * (X : ℝ) / Real.log ((X / 2 : ℕ) : ℝ)) =
          (4096 * 2 * C_bv / Real.log ((X / 2 : ℕ) : ℝ)) * (X : ℝ) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ hXpos.le
      rw [div_le_iff₀ (by linarith only [hlog_ge1])]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < η / 4)).mp hlog_big
      linarith only [hmul]
    have h3 : 4096 * ((∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaAPError ((X - 2 : ℕ) : ℝ) q) +
        (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaAPError ((X / 2 : ℕ) : ℝ) q)) ≤ (η / 4) * (X : ℝ) := by
      have hadd := add_le_add (hbv1.trans hbv1') (hbv2.trans hbv2')
      have hmul := mul_le_mul_of_nonneg_left hadd (by norm_num : (0 : ℝ) ≤ 4096)
      exact hmul.trans hsmall
    exact (h1.trans h2).trans h3
  -- Step D: Evaluate the main sum ∑ z ∈ Pairs, spanX / (qOf z).totient
  let w : ℕ → ℝ := fun r => (1 : ℝ) / ((r : ℝ) - 1)
  have hw_nonneg : ∀ r ∈ U, 0 ≤ w r := fun r hr => by
    have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast mem_Iset_ge_five hX42 (Finset.mem_filter.mp hr).1
    exact div_nonneg zero_le_one (by linarith only [hr5])
  have hmain_eq : (∑ z ∈ Pairs, spanX / ((qOf z).totient : ℝ)) =
      spanX * (((a + b).choose a : ℝ) * elemSym (a + b) U w) := by
    rw [← disjoint_pairs_sum_eq U a b w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have htot := (hz_props z hz).2.2.1
    rw [htot, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    have hA_sub : ∀ r ∈ z.1, ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := fun r hr => by
      have hr5 : 5 ≤ r := mem_Iset_ge_five hX42
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1).1 hr)).1
      exact Nat.cast_sub (by omega)
    have hB_sub : ∀ s ∈ z.2, ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := fun s hs => by
      have hs5 : 5 ≤ s := mem_Iset_ge_five hX42
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2).1 hs)).1
      exact Nat.cast_sub (by omega)
    rw [Finset.prod_congr rfl hA_sub, Finset.prod_congr rfl hB_sub]
    dsimp only [w]
    simp only [one_div, Finset.prod_inv_distrib]
    ring
  have hchoose_fac : ((a + b).choose a : ℝ) * elemSym (a + b) U w =
      (((a + b).factorial : ℝ) * elemSym (a + b) U w) / fac := by
    have hnat : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at this
      linarith only [this]
    have hcast : ((a + b).choose a : ℝ) * fac = ((a + b).factorial : ℝ) := by
      dsimp only [fac]
      exact_mod_cast hnat
    rw [eq_div_iff hfac_pos.ne']
    calc
      ((a + b).choose a : ℝ) * elemSym (a + b) U w * fac
          = (((a + b).choose a : ℝ) * fac) * elemSym (a + b) U w := by ring
      _ = ((a + b).factorial : ℝ) * elemSym (a + b) U w := by rw [hcast]
  -- Bound difference between ((a+b)! * elemSym) and S1^(a+b)
  let S1 := ∑ r ∈ U, w r
  let S2 := ∑ r ∈ U, w r ^ 2
  have hS2_le : S2 ≤ 4 / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2) := by
    have hu_ge : (5 : ℝ) ≤ (X : ℝ) ^ (1 / (42 : ℝ)) := (le_max_left _ _).trans hrpowB
    have hfl_ge : 4 ≤ ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ := by
      apply (Nat.le_floor_iff (by linarith only [hu_ge])).mpr
      linarith only [hu_ge]
    have hU_sub : U ⊆ Finset.Icc ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ X := by
      intro r hr
      have hI := (Finset.mem_filter.mp hr).1
      have h42 := (le_nat_pow_iff_rpow_le (by decide : 0 < 42)).mp (Finset.mem_filter.mp hI).2.2.2
      exact Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le h42, (Finset.mem_Icc.mp (Finset.mem_filter.mp hI).1).2⟩
    have hpt : ∀ r ∈ U, w r ^ 2 ≤ 4 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
      intro r hr
      have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast mem_Iset_ge_five hX42 (Finset.mem_filter.mp hr).1
      dsimp only [w]
      rw [div_pow, one_pow, show 4 * ((1 : ℝ) / (r : ℝ) ^ 2) = 4 / (r : ℝ) ^ 2 by ring,
        div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hr5])) (sq_pos_of_pos (by linarith only [hr5]))]
      nlinarith only [hr5]
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum] at h1
    have h2 : (∑ r ∈ U, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤
        ∑ r ∈ Finset.Icc ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ X, (1 : ℝ) / ((r : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun (r : ℕ) _ _ => div_nonneg zero_le_one (sq_nonneg (r : ℝ)))
    have h3 := sum_inv_sq_tail_le ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ X (by omega)
    have h4 : (1 : ℝ) / ((⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ : ℝ) - 1) ≤
        1 / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2) :=
      one_div_le_one_div_of_le (by linarith only [hu_ge])
        (by have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / (42 : ℝ))); linarith only [this])
    have htot := (h2.trans h3).trans h4
    have h4eq : 4 * (1 / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2)) = 4 / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2) := by ring
    dsimp only [S2]
    linarith only [h1, htot, h4eq]
  have helem_diff : |((a + b).choose a : ℝ) * elemSym (a + b) U w - S1 ^ (a + b) / fac| ≤ η / 4 := by
    rw [hchoose_fac, ← sub_div, abs_div, abs_of_pos hfac_pos, div_le_iff₀ hfac_pos]
    have hle1 := elemSym_fact_le_pow (a + b) U w hw_nonneg
    have hle2 := pow_sub_elemSym_fact_le (a + b) U w hw_nonneg
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle1])]
    have hM : max S1 1 ≤ 2 := max_le hS1B (by norm_num)
    have hMpow : (max S1 1) ^ (a + b) ≤ 2 ^ (a + b) :=
      pow_le_pow_left₀ (by positivity) hM (a + b)
    have hu_big : 2 + 4 * ((a + b : ℕ) : ℝ) ^ 2 * 2 ^ (a + b) / ((η / 4) * fac) + 1 ≤
        (X : ℝ) ^ (1 / (42 : ℝ)) := (le_max_right _ _).trans hrpowB
    have hu_ge5 : (5 : ℝ) ≤ (X : ℝ) ^ (1 / (42 : ℝ)) := (le_max_left _ _).trans hrpowB
    have hu_sub_pos : 0 < (X : ℝ) ^ (1 / (42 : ℝ)) - 2 := by linarith only [hu_ge5]
    have hstep1 : ((a + b : ℕ) : ℝ) ^ 2 * S2 * (max S1 1) ^ (a + b) ≤
        ((a + b : ℕ) : ℝ) ^ 2 * (4 / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2)) * 2 ^ (a + b) := by
      have := mul_le_mul hS2_le hMpow (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left this (sq_nonneg ((a + b : ℕ) : ℝ))
      linarith only [this]
    have hstep2 : ((a + b : ℕ) : ℝ) ^ 2 * (4 / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2)) * 2 ^ (a + b) ≤
        (η / 4) * fac := by
      have hrew : ((a + b : ℕ) : ℝ) ^ 2 * (4 / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2)) * 2 ^ (a + b) =
          (4 * ((a + b : ℕ) : ℝ) ^ 2 * 2 ^ (a + b)) / ((X : ℝ) ^ (1 / (42 : ℝ)) - 2) := by ring
      rw [hrew, div_le_iff₀ hu_sub_pos]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (η / 4) * fac)).mp
        (show 4 * ((a + b : ℕ) : ℝ) ^ 2 * 2 ^ (a + b) / ((η / 4) * fac) ≤
          (X : ℝ) ^ (1 / (42 : ℝ)) - 2 by linarith only [hu_big])
      linarith only [hmul]
    exact hle2.trans (hstep1.trans hstep2)
  -- Compare spanX * M with (X / 2) * (log(42/α)^(a+b) / fac)
  have hspan_diff : |spanX - (X : ℝ) / 2| ≤ 3 := by
    dsimp only [spanX]
    have hsub : ((X - 2 : ℕ) : ℝ) = (X : ℝ) - 2 := Nat.cast_sub (by omega)
    have hdiv1 : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
    have hdiv2 : X ≤ 2 * (X / 2) + 1 := by omega
    have hd1 : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hdiv1
    have hd2 : (X : ℝ) ≤ 2 * ((X / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv2
    rw [hsub, abs_le]
    constructor <;> linarith only [hd1, hd2]
  have hspan_le : |spanX| ≤ (X : ℝ) := by
    have h1 : 0 ≤ spanX := by
      dsimp only [spanX]
      have : X / 2 ≤ X - 2 := by omega
      have : ((X / 2 : ℕ) : ℝ) ≤ ((X - 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith only [this]
    rw [abs_of_nonneg h1]
    dsimp only [spanX]
    have : ((X - 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 2
    have : (0 : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [‹((X - 2 : ℕ) : ℝ) ≤ (X : ℝ)›, ‹(0 : ℝ) ≤ ((X / 2 : ℕ) : ℝ)›]
  have hM_le : |((a + b).choose a : ℝ) * elemSym (a + b) U w| ≤ 2 ^ (a + b) := by
    have hnonneg : 0 ≤ ((a + b).choose a : ℝ) * elemSym (a + b) U w :=
      mul_nonneg (Nat.cast_nonneg _) (elemSym_nonneg _ _ _ hw_nonneg)
    rw [abs_of_nonneg hnonneg, hchoose_fac]
    have h1 : ((a + b).factorial : ℝ) * elemSym (a + b) U w ≤ S1 ^ (a + b) :=
      elemSym_fact_le_pow (a + b) U w hw_nonneg
    have h2 : S1 ^ (a + b) ≤ 2 ^ (a + b) := pow_le_pow_left₀ (Finset.sum_nonneg hw_nonneg) hS1B _
    have hfac1 : (1 : ℝ) ≤ fac := by
      dsimp only [fac]
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b)
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (elemSym_nonneg _ _ _ hw_nonneg)) hfac1).trans
      (h1.trans h2)
  have hpow_div : |S1 ^ (a + b) / fac - (Real.log (42 / α)) ^ (a + b) / fac| ≤ η / 4 := by
    rw [← sub_div, abs_div, abs_of_pos hfac_pos, div_le_iff₀ hfac_pos]
    exact hpowC
  have hM_diff : |((a + b).choose a : ℝ) * elemSym (a + b) U w - (Real.log (42 / α)) ^ (a + b) / fac| ≤
      η / 2 := by
    have hrew : ((a + b).choose a : ℝ) * elemSym (a + b) U w - (Real.log (42 / α)) ^ (a + b) / fac =
        (((a + b).choose a : ℝ) * elemSym (a + b) U w - S1 ^ (a + b) / fac) +
        (S1 ^ (a + b) / fac - (Real.log (42 / α)) ^ (a + b) / fac) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (by linarith only [helem_diff, hpow_div])
  have hspan_err : 3 * (2 : ℝ) ^ (a + b) ≤ (η / 4) * (X : ℝ) := by
    have hXge : (⌈3 * (2 : ℝ) ^ (a + b) / (η / 4)⌉₊ : ℝ) ≤ (X : ℝ) := by
      have := (le_max_right (4 ^ 42 + 100) _).trans hXbig
      exact_mod_cast (by omega : ⌈3 * (2 : ℝ) ^ (a + b) / (η / 4)⌉₊ ≤ X)
    have h1 := (Nat.le_ceil _).trans hXge
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < η / 4)).mp h1
    linarith only [h2]
  have htarget_eq : (X : ℝ) * (Real.log (42 / α)) ^ (a + b) / (2 * (a.factorial : ℝ) * (b.factorial : ℝ)) =
      ((X : ℝ) / 2) * ((Real.log (42 / α)) ^ (a + b) / fac) := by
    dsimp only [fac]; ring
  rw [htarget_eq]
  have hdecomp : trimSum X α a b - ((X : ℝ) / 2) * ((Real.log (42 / α)) ^ (a + b) / fac) =
      (trimSum X α a b - ∑ z ∈ Pairs, spanX / ((qOf z).totient : ℝ)) +
      (spanX - (X : ℝ) / 2) * (((a + b).choose a : ℝ) * elemSym (a + b) U w) +
      ((X : ℝ) / 2) * (((a + b).choose a : ℝ) * elemSym (a + b) U w -
        (Real.log (42 / α)) ^ (a + b) / fac) := by
    rw [hmain_eq]; ring
  rw [hdecomp]
  have t1 := abs_add_le
    ((trimSum X α a b - ∑ z ∈ Pairs, spanX / ((qOf z).totient : ℝ)) +
      (spanX - (X : ℝ) / 2) * (((a + b).choose a : ℝ) * elemSym (a + b) U w))
    (((X : ℝ) / 2) * (((a + b).choose a : ℝ) * elemSym (a + b) U w -
      (Real.log (42 / α)) ^ (a + b) / fac))
  have t2 := abs_add_le
    (trimSum X α a b - ∑ z ∈ Pairs, spanX / ((qOf z).totient : ℝ))
    ((spanX - (X : ℝ) / 2) * (((a + b).choose a : ℝ) * elemSym (a + b) U w))
  have t3 : |(spanX - (X : ℝ) / 2) * (((a + b).choose a : ℝ) * elemSym (a + b) U w)| ≤
      (η / 4) * (X : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hspan_diff hM_le (abs_nonneg _) (by norm_num)).trans hspan_err
  have t4 : |((X : ℝ) / 2) * (((a + b).choose a : ℝ) * elemSym (a + b) U w -
      (Real.log (42 / α)) ^ (a + b) / fac)| ≤ (η / 4) * (X : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (X : ℝ) / 2)]
    have := mul_le_mul_of_nonneg_left hM_diff (by positivity : (0 : ℝ) ≤ (X : ℝ) / 2)
    linarith only [this]
  have hηX : 0 ≤ η * (X : ℝ) := mul_nonneg hη.le hXpos.le
  linarith only [t1, t2, hbv_sum, t3, t4, hηX]

/-! ### 5. Thin-strip error bound via Bombieri-Vinogradov at modulus `r ≤ X^(1/24)` -/

private lemma strip_contribution_bound (α : ℝ) (hα24 : 24 < α) (hα42 : α < 42)
    (a b : ℕ) (hab : a + b ≤ 12) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      |fullSum X a b - trimSum X α a b| ≤
        ((42 : ℝ) ^ 12) * (2 * Real.log (α / 24) + η) * (X : ℝ) := by
  obtain ⟨B_bv, C_bv, hC_bv, hBV⟩ := bombieriVinogradov_theta 1
  have hQ_ev := eventually_rpow_le_sqrt_div_log_pow (θ := (1 : ℝ) / 24) (B := B_bv) (by norm_num)
  have hstrip_mert := eventually_sum_inv_totient_Istrip_le α (η / 4) hα24 hα42 (by positivity)
  have hlog_sub_top : Tendsto (fun X : ℕ => Real.log ((X - 2 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    refine tendsto_atTop_atTop.mpr fun b => ⟨⌈max b 0⌉₊ + 3, fun X hX => ?_⟩
    have h2 : (⌈max b 0⌉₊ : ℝ) ≤ ((X - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈max b 0⌉₊ ≤ X - 2)
    exact (le_max_left b 0).trans ((Nat.le_ceil _).trans h2)
  filter_upwards [hQ_ev, hstrip_mert,
    hlog_sub_top.eventually_ge_atTop (max 1 (4 * C_bv / (η / 2))),
    eventually_ge_atTop (4 ^ 42 + 100)] with X hQX hsmert hlogSB hXbig
  have hX42 : 4 ^ 42 < X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hdiff_nonneg : 0 ≤ fullSum X a b - trimSum X α a b := by
    unfold fullSum trimSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun p hp => ?_
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    have hc1 : (Rtrim X α (p + 2)).card.choose a ≤ (Rset X (p + 2)).card.choose a :=
      Nat.choose_le_choose a (Finset.card_le_card (Finset.filter_subset _ _))
    have hc2 : (Rtrim X α (p - 2)).card.choose b ≤ (Rset X (p - 2)).card.choose b :=
      Nat.choose_le_choose b (Finset.card_le_card (Finset.filter_subset _ _))
    have hmul : (((Rtrim X α (p + 2)).card.choose a : ℕ) : ℝ) *
        (((Rtrim X α (p - 2)).card.choose b : ℕ) : ℝ) ≤
        (((Rset X (p + 2)).card.choose a : ℕ) : ℝ) *
        (((Rset X (p - 2)).card.choose b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hc1 hc2
    have hmul2 := mul_le_mul_of_nonneg_left hmul hlogp
    linarith only [hmul2]
  rw [abs_of_nonneg hdiff_nonneg]
  have hpt_le : ∀ p ∈ Pset X,
      Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose a : ℕ) : ℝ) *
        (((Rset X (p - 2)).card.choose b : ℕ) : ℝ) -
      Real.log (p : ℝ) * (((Rtrim X α (p + 2)).card.choose a : ℕ) : ℝ) *
        (((Rtrim X α (p - 2)).card.choose b : ℕ) : ℝ) ≤
      ((42 : ℝ) ^ 12) * Real.log (p : ℝ) *
        ((((Istrip X α).filter (fun r => r ∣ p + 2)).card : ℝ) +
         (((Istrip X α).filter (fun r => r ∣ p - 2)).card : ℝ)) := by
    intro p hp
    have hpI := (Finset.mem_filter.mp hp).1
    have hpP := (Finset.mem_filter.mp hp).2
    have hp_lo : X / 2 < p := (Finset.mem_Ioc.mp hpI).1
    have hp_hi : p ≤ X - 2 := (Finset.mem_Ioc.mp hpI).2
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    by_cases hhit : ((Istrip X α).filter (fun r => r ∣ p + 2)).Nonempty ∨
        ((Istrip X α).filter (fun r => r ∣ p - 2)).Nonempty
    · have hge1 : (1 : ℝ) ≤ (((Istrip X α).filter (fun r => r ∣ p + 2)).card : ℝ) +
          (((Istrip X α).filter (fun r => r ∣ p - 2)).card : ℝ) := by
        rcases hhit with h1 | h2
        · have : 1 ≤ ((Istrip X α).filter (fun r => r ∣ p + 2)).card := Finset.Nonempty.card_pos h1
          have : (1 : ℝ) ≤ (((Istrip X α).filter (fun r => r ∣ p + 2)).card : ℝ) := by exact_mod_cast this
          have : (0 : ℝ) ≤ (((Istrip X α).filter (fun r => r ∣ p - 2)).card : ℝ) := Nat.cast_nonneg _
          linarith only [‹(1 : ℝ) ≤ _›, ‹(0 : ℝ) ≤ _›]
        · have : 1 ≤ ((Istrip X α).filter (fun r => r ∣ p - 2)).card := Finset.Nonempty.card_pos h2
          have : (1 : ℝ) ≤ (((Istrip X α).filter (fun r => r ∣ p - 2)).card : ℝ) := by exact_mod_cast this
          have : (0 : ℝ) ≤ (((Istrip X α).filter (fun r => r ∣ p + 2)).card : ℝ) := Nat.cast_nonneg _
          linarith only [‹(1 : ℝ) ≤ _›, ‹(0 : ℝ) ≤ _›]
      have hcard1 : (Rset X (p + 2)).card ≤ 42 := card_Rset_le_42 (by omega) (by omega) (by omega)
      have hcard2 : (Rset X (p - 2)).card ≤ 42 := card_Rset_le_42 (by omega) (by omega) (by omega)
      have h42_pow : ∀ k : ℕ, k ≤ 12 → (42 : ℕ).choose k ≤ 42 ^ k := by
        intro k hk
        interval_cases k <;> decide
      have hch1 : (Rset X (p + 2)).card.choose a ≤ 42 ^ a :=
        (Nat.choose_le_choose a hcard1).trans (h42_pow a (by omega))
      have hch2 : (Rset X (p - 2)).card.choose b ≤ 42 ^ b :=
        (Nat.choose_le_choose b hcard2).trans (h42_pow b (by omega))
      have hprod_ch : ((Rset X (p + 2)).card.choose a : ℝ) * ((Rset X (p - 2)).card.choose b : ℝ) ≤
          (42 : ℝ) ^ 12 := by
        have hnat : (Rset X (p + 2)).card.choose a * (Rset X (p - 2)).card.choose b ≤ 42 ^ 12 := by
          calc
            _ ≤ 42 ^ a * 42 ^ b := Nat.mul_le_mul hch1 hch2
            _ = 42 ^ (a + b) := (pow_add 42 a b).symm
            _ ≤ 42 ^ 12 := Nat.pow_le_pow_right (by decide) hab
        exact_mod_cast hnat
      have htrim_nn : 0 ≤ Real.log (p : ℝ) * (((Rtrim X α (p + 2)).card.choose a : ℕ) : ℝ) *
          (((Rtrim X α (p - 2)).card.choose b : ℕ) : ℝ) := by positivity
      have h1 : Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose a : ℕ) : ℝ) *
          (((Rset X (p - 2)).card.choose b : ℕ) : ℝ) ≤ ((42 : ℝ) ^ 12) * Real.log (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left hprod_ch hlogp
        linarith only [this]
      have h2 : ((42 : ℝ) ^ 12) * Real.log (p : ℝ) ≤
          ((42 : ℝ) ^ 12) * Real.log (p : ℝ) *
            ((((Istrip X α).filter (fun r => r ∣ p + 2)).card : ℝ) +
             (((Istrip X α).filter (fun r => r ∣ p - 2)).card : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hge1 (show 0 ≤ ((42 : ℝ) ^ 12) * Real.log (p : ℝ) by positivity)
        linarith only [this]
      linarith only [h1, h2, htrim_nn]
    · push Not at hhit
      have hEq1 : Rset X (p + 2) = Rtrim X α (p + 2) := by
        rw [Rset_eq_filter_Iset (by omega) (by omega), Rtrim_eq_filter_Itrim (by omega) (by omega)]
        ext r
        simp only [Itrim, Finset.mem_filter]
        constructor
        · rintro ⟨hI, hd⟩
          refine ⟨⟨hI, ?_⟩, hd⟩
          by_contra hgt
          have hmem : r ∈ (Istrip X α).filter (fun r => r ∣ p + 2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hI, lt_of_not_ge hgt⟩, hd⟩
          exact Finset.notMem_empty r (hhit.1 ▸ hmem)
        · rintro ⟨⟨hI, _⟩, hd⟩
          exact ⟨hI, hd⟩
      have hEq2 : Rset X (p - 2) = Rtrim X α (p - 2) := by
        rw [Rset_eq_filter_Iset (by omega) (by omega), Rtrim_eq_filter_Itrim (by omega) (by omega)]
        ext r
        simp only [Itrim, Finset.mem_filter]
        constructor
        · rintro ⟨hI, hd⟩
          refine ⟨⟨hI, ?_⟩, hd⟩
          by_contra hgt
          have hmem : r ∈ (Istrip X α).filter (fun r => r ∣ p - 2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hI, lt_of_not_ge hgt⟩, hd⟩
          exact Finset.notMem_empty r (hhit.2 ▸ hmem)
        · rintro ⟨⟨hI, _⟩, hd⟩
          exact ⟨hI, hd⟩
      rw [hEq1, hEq2, sub_self]
      positivity
  have hsum_step : fullSum X a b - trimSum X α a b ≤
      ((42 : ℝ) ^ 12) * ∑ r ∈ Istrip X α,
        (thetaAP ((X - 2 : ℕ) : ℝ) r (r - 2) + thetaAP ((X - 2 : ℕ) : ℝ) r 2) := by
    unfold fullSum trimSum
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum hpt_le).trans ?_
    have hswap1 : (∑ p ∈ Pset X, ((42 : ℝ) ^ 12) * Real.log (p : ℝ) *
        ((((Istrip X α).filter (fun r => r ∣ p + 2)).card : ℝ) +
         (((Istrip X α).filter (fun r => r ∣ p - 2)).card : ℝ))) =
        ((42 : ℝ) ^ 12) * ∑ r ∈ Istrip X α,
          ((∑ p ∈ (Pset X).filter (fun p => r ∣ p + 2), Real.log (p : ℝ)) +
           (∑ p ∈ (Pset X).filter (fun p => r ∣ p - 2), Real.log (p : ℝ))) := by
      have h1 : ∀ p ∈ Pset X,
          ((42 : ℝ) ^ 12) * Real.log (p : ℝ) *
            ((((Istrip X α).filter (fun r => r ∣ p + 2)).card : ℝ) +
             (((Istrip X α).filter (fun r => r ∣ p - 2)).card : ℝ)) =
          ((42 : ℝ) ^ 12) * ∑ r ∈ Istrip X α,
            ((if r ∣ p + 2 then Real.log (p : ℝ) else 0) +
             (if r ∣ p - 2 then Real.log (p : ℝ) else 0)) := by
        intro p _
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hswap1]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
    have hrI := (Finset.mem_filter.mp hr).1
    have hr5 : 5 ≤ r := mem_Iset_ge_five hX42 hrI
    have hle1 : (∑ p ∈ (Pset X).filter (fun p => r ∣ p + 2), Real.log (p : ℝ)) ≤
        thetaAP ((X - 2 : ℕ) : ℝ) r (r - 2) := by
      unfold thetaAP Pset
      rw [Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le))
      have ⟨hpPset, hd⟩ := Finset.mem_filter.mp hp
      have ⟨hpI, hpP⟩ := Finset.mem_filter.mp hpPset
      have hmod : p ≡ r - 2 [MOD r] := by
        have h1 : p + 2 ≡ (r - 2) + 2 [MOD r] := by
          rw [Nat.sub_add_cancel (by omega : 2 ≤ r), Nat.ModEq,
            Nat.dvd_iff_mod_eq_zero.mp hd, Nat.mod_self]
        exact Nat.ModEq.add_right_cancel' 2 h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, (Finset.mem_Ioc.mp hpI).2⟩, hpP, hmod⟩
    have hle2 : (∑ p ∈ (Pset X).filter (fun p => r ∣ p - 2), Real.log (p : ℝ)) ≤
        thetaAP ((X - 2 : ℕ) : ℝ) r 2 := by
      unfold thetaAP Pset
      rw [Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le))
      have ⟨hpPset, hd⟩ := Finset.mem_filter.mp hp
      have ⟨hpI, hpP⟩ := Finset.mem_filter.mp hpPset
      have hmod : p ≡ 2 [MOD r] := by
        have h1 : p - 2 ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr hd
        have h2 := h1.add_right 2
        rwa [Nat.sub_add_cancel hpP.two_le, zero_add] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, (Finset.mem_Ioc.mp hpI).2⟩, hpP, hmod⟩
    exact add_le_add hle1 hle2
  let Q : ℝ := (X : ℝ) ^ ((1 : ℝ) / 24)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  have hstrip_sub : Istrip X α ⊆ Finset.Icc 1 ⌊Q⌋₊ := by
    intro r hr
    have hI := (Finset.mem_filter.mp hr).1
    have hrP := (Finset.mem_filter.mp hI).2.1
    have hr24 := (nat_pow_le_iff_le_rpow (by decide : 0 < 24)).mp (Finset.mem_filter.mp hI).2.2.1
    exact Finset.mem_Icc.mpr ⟨hrP.one_le, Nat.le_floor hr24⟩
  have hbv := hBV (x := ((X - 2 : ℕ) : ℝ)) (Q := Q) (by exact_mod_cast (by omega : 2 ≤ X - 2)) hQ1 hQX.2
  rw [Real.rpow_one] at hbv
  have htheta_sum : (∑ r ∈ Istrip X α,
      (thetaAP ((X - 2 : ℕ) : ℝ) r (r - 2) + thetaAP ((X - 2 : ℕ) : ℝ) r 2)) ≤
      (2 * Real.log (α / 24) + η) * (X : ℝ) := by
    have hpt : ∀ r ∈ Istrip X α,
        thetaAP ((X - 2 : ℕ) : ℝ) r (r - 2) + thetaAP ((X - 2 : ℕ) : ℝ) r 2 ≤
          2 * (X : ℝ) * ((1 : ℝ) / ((r : ℝ) - 1)) + 2 * maxThetaAPError ((X - 2 : ℕ) : ℝ) r := by
      intro r hr
      have hI := (Finset.mem_filter.mp hr).1
      have hrP := (Finset.mem_filter.mp hI).2.1
      have hr5 : 5 ≤ r := mem_Iset_ge_five hX42 hI
      have hcop2 : Nat.Coprime 2 r :=
        Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by
          have hodd := hrP.odd_of_ne_two (by omega)
          obtain ⟨k, hk⟩ := hodd; omega)
      have hcop_sub : (r - 2).Coprime r := by
        rw [Nat.Coprime]
        have hsub : (r - 2) + 2 = r := Nat.sub_add_cancel (by omega)
        have hd1 : Nat.gcd (r - 2) r ∣ r - 2 := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd (r - 2) r ∣ (r - 2) + 2 := by rw [hsub]; exact Nat.gcd_dvd_right _ _
        have hd : Nat.gcd (r - 2) r ∣ 2 := (Nat.dvd_add_right hd1).mp hd2
        exact Nat.eq_one_of_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.gcd_dvd_right _ _))
      have he1 := abs_thetaAP_sub_le_maxThetaAPError ((X - 2 : ℕ) : ℝ) hrP.one_le hcop_sub
      have he2 := abs_thetaAP_sub_le_maxThetaAPError ((X - 2 : ℕ) : ℝ) hrP.one_le hcop2
      have htot : (r.totient : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.totient_prime hrP, Nat.cast_sub hrP.one_le, Nat.cast_one]
      have hr5r : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
      have hle_X : ((X - 2 : ℕ) : ℝ) / (r.totient : ℝ) ≤ (X : ℝ) * ((1 : ℝ) / ((r : ℝ) - 1)) := by
        rw [htot, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le X 2) (by linarith only [hr5r])
      have h1 := (le_abs_self _).trans he1
      have h2 := (le_abs_self _).trans he2
      linarith only [h1, h2, hle_X]
    have hsum1 : (∑ r ∈ Istrip X α, (thetaAP ((X - 2 : ℕ) : ℝ) r (r - 2) +
          thetaAP ((X - 2 : ℕ) : ℝ) r 2)) ≤
        2 * (X : ℝ) * (∑ r ∈ Istrip X α, (1 : ℝ) / ((r : ℝ) - 1)) +
        2 * (∑ r ∈ Istrip X α, maxThetaAPError ((X - 2 : ℕ) : ℝ) r) := by
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hbv_sub : (∑ r ∈ Istrip X α, maxThetaAPError ((X - 2 : ℕ) : ℝ) r) ≤
        C_bv * (X : ℝ) / Real.log ((X - 2 : ℕ) : ℝ) := by
      have h1 : (∑ r ∈ Istrip X α, maxThetaAPError ((X - 2 : ℕ) : ℝ) r) ≤
          ∑ r ∈ Finset.Icc 1 ⌊Q⌋₊, maxThetaAPError ((X - 2 : ℕ) : ℝ) r :=
        Finset.sum_le_sum_of_subset_of_nonneg hstrip_sub (fun r _ _ => maxThetaAPError_nonneg _ r)
      have h2 : C_bv * ((X - 2 : ℕ) : ℝ) / Real.log ((X - 2 : ℕ) : ℝ) ≤
          C_bv * (X : ℝ) / Real.log ((X - 2 : ℕ) : ℝ) := by
        have hlg1 : (1 : ℝ) ≤ Real.log ((X - 2 : ℕ) : ℝ) := (le_max_left _ _).trans hlogSB
        refine div_le_div_of_nonneg_right ?_ (by linarith only [hlg1])
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le X 2) hC_bv.le
      exact (h1.trans hbv).trans h2
    have hbv_small : 2 * (C_bv * (X : ℝ) / Real.log ((X - 2 : ℕ) : ℝ)) ≤ (η / 2) * (X : ℝ) := by
      have hlg1 : (1 : ℝ) ≤ Real.log ((X - 2 : ℕ) : ℝ) := (le_max_left _ _).trans hlogSB
      have hlg2 : 4 * C_bv / (η / 2) ≤ Real.log ((X - 2 : ℕ) : ℝ) := (le_max_right _ _).trans hlogSB
      have hrew : 2 * (C_bv * (X : ℝ) / Real.log ((X - 2 : ℕ) : ℝ)) =
          (2 * C_bv / Real.log ((X - 2 : ℕ) : ℝ)) * (X : ℝ) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ hXpos.le
      rw [div_le_iff₀ (by linarith only [hlg1])]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < η / 2)).mp hlg2
      linarith only [hmul, hC_bv]
    have hmain_mert : 2 * (X : ℝ) * (∑ r ∈ Istrip X α, (1 : ℝ) / ((r : ℝ) - 1)) ≤
        (2 * Real.log (α / 24) + η / 2) * (X : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsmert (by positivity : (0 : ℝ) ≤ 2 * (X : ℝ))
      linarith only [this]
    have hbv2 : 2 * (∑ r ∈ Istrip X α, maxThetaAPError ((X - 2 : ℕ) : ℝ) r) ≤ (η / 2) * (X : ℝ) :=
      (mul_le_mul_of_nonneg_left hbv_sub (by norm_num)).trans hbv_small
    linarith only [hsum1, hmain_mert, hbv2]
  exact hsum_step.trans (mul_le_mul_of_nonneg_left htheta_sum (by positivity) |>.trans_eq (by ring))

/-! ### 6. Part 1 assembly: all 91 moments simultaneously -/

private lemma single_moment_asymptotic (a b : ℕ) (hab : a + b ≤ 12) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      |fullSum X a b - (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (a + b) / (2 * a.factorial * b.factorial)| ≤
        ε * (X : ℝ) := by
  let fac : ℝ := 2 * (a.factorial : ℝ) * (b.factorial : ℝ)
  have hfac_pos : 0 < fac := by
    dsimp only [fac]
    have ha := Nat.factorial_pos a
    have hb := Nat.factorial_pos b
    positivity
  -- Pick α ∈ (24, 42) close to 24 by continuity at 24
  have hcont1 : ContinuousAt (fun t : ℝ => Real.log (t / 24)) 24 :=
    (Real.continuousAt_log (by norm_num)).comp (continuousAt_id.div_const 24)
  have hcont2 : ContinuousAt (fun t : ℝ => (Real.log (42 / t)) ^ (a + b) / fac) 24 := by
    refine ContinuousAt.div_const ?_ fac
    refine ContinuousAt.pow ?_ (a + b)
    exact (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.div continuousAt_id (by norm_num))
  have hval1 : Real.log ((24 : ℝ) / 24) = 0 := by norm_num
  have hval2 : (Real.log (42 / (24 : ℝ))) ^ (a + b) / fac = (Real.log (7 / 4 : ℝ)) ^ (a + b) / fac := by
    congr 2; norm_num
  obtain ⟨δ₁, hδ₁, hclose1⟩ := Metric.continuousAt_iff.mp hcont1 (ε / (8 * (42 : ℝ) ^ 12)) (by positivity)
  obtain ⟨δ₂, hδ₂, hclose2⟩ := Metric.continuousAt_iff.mp hcont2 (ε / 3) (by positivity)
  let α : ℝ := 24 + min (min δ₁ δ₂ / 2) 1
  have hα24 : 24 < α := by
    dsimp only [α]
    have : 0 < min (min δ₁ δ₂ / 2) 1 := lt_min (by positivity) (by norm_num)
    linarith only [this]
  have hα42 : α < 42 := by
    dsimp only [α]
    have : min (min δ₁ δ₂ / 2) 1 ≤ 1 := min_le_right _ _
    linarith only [this]
  have hdist_α : dist α 24 < min δ₁ δ₂ := by
    rw [Real.dist_eq, abs_of_pos (by linarith only [hα24])]
    dsimp only [α]
    have h1 : min (min δ₁ δ₂ / 2) 1 ≤ min δ₁ δ₂ / 2 := min_le_left _ _
    have h2 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    linarith only [h1, h2]
  have hlog_strip : Real.log (α / 24) < ε / (8 * (42 : ℝ) ^ 12) := by
    have h := hclose1 (lt_of_lt_of_le hdist_α (min_le_left _ _))
    rw [Real.dist_eq, hval1, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hlog_main : |(Real.log (42 / α)) ^ (a + b) / fac - (Real.log (7 / 4 : ℝ)) ^ (a + b) / fac| <
      ε / 3 := by
    have h := hclose2 (lt_of_lt_of_le hdist_α (min_le_right _ _))
    rwa [Real.dist_eq, hval2] at h
  have htrim := trimmed_moment_asymptotic α hα24 hα42 a b hab (ε / 3) (by positivity)
  have hstrip := strip_contribution_bound α hα24 hα42 a b hab (ε / (12 * (42 : ℝ) ^ 12)) (by positivity)
  filter_upwards [htrim, hstrip] with X hXt hXs
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hstrip_le : |fullSum X a b - trimSum X α a b| ≤ (ε / 3) * (X : ℝ) := by
    have h1 : ((42 : ℝ) ^ 12) * (2 * Real.log (α / 24) + ε / (12 * (42 : ℝ) ^ 12)) ≤ ε / 3 := by
      have hmul : ((42 : ℝ) ^ 12) * (2 * Real.log (α / 24)) <
          ((42 : ℝ) ^ 12) * (2 * (ε / (8 * (42 : ℝ) ^ 12))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlog_strip (by norm_num)) (by positivity)
      have hsimp : ((42 : ℝ) ^ 12) * (2 * (ε / (8 * (42 : ℝ) ^ 12))) +
          ((42 : ℝ) ^ 12) * (ε / (12 * (42 : ℝ) ^ 12)) = ε / 3 := by
        field_simp
        ring
      nlinarith only [hmul, hsimp]
    exact hXs.trans (mul_le_mul_of_nonneg_right h1 hXnn)
  have hmain_diff : |(X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac -
      (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (a + b) / fac| ≤ (ε / 3) * (X : ℝ) := by
    have hrew : (X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac -
        (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (a + b) / fac =
        (X : ℝ) * ((Real.log (42 / α)) ^ (a + b) / fac - (Real.log (7 / 4 : ℝ)) ^ (a + b) / fac) := by
      ring
    rw [hrew, abs_mul, abs_of_nonneg hXnn]
    have := mul_le_mul_of_nonneg_left hlog_main.le hXnn
    linarith only [this]
  have hdecomp : fullSum X a b - (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (a + b) / (2 * a.factorial * b.factorial) =
      (fullSum X a b - trimSum X α a b) +
      (trimSum X α a b - (X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac) +
      ((X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac -
        (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (a + b) / fac) := by
    dsimp only [fac]; ring
  rw [hdecomp]
  have t1 := abs_add_le
    ((fullSum X a b - trimSum X α a b) +
      (trimSum X α a b - (X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac))
    ((X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac -
      (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (a + b) / fac)
  have t2 := abs_add_le
    (fullSum X a b - trimSum X α a b)
    (trimSum X α a b - (X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac)
  have hXt' : |trimSum X α a b - (X : ℝ) * (Real.log (42 / α)) ^ (a + b) / fac| ≤ (ε / 3) * (X : ℝ) := by
    dsimp only [fac]; exact hXt
  linarith only [t1, t2, hstrip_le, hXt', hmain_diff]

private lemma moments_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ a b : ℕ, a + b ≤ 12 →
      |fullSum X a b - (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (a + b) / (2 * a.factorial * b.factorial)| ≤
        ε * (X : ℝ) := by
  intro ε hε
  let IndexSet := ((Finset.range 13) ×ˢ (Finset.range 13)).filter (fun z => z.1 + z.2 ≤ 12)
  have hall : ∀ z ∈ IndexSet, ∀ᶠ X : ℕ in atTop,
      |fullSum X z.1 z.2 - (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (z.1 + z.2) /
        (2 * z.1.factorial * z.2.factorial)| ≤ ε * (X : ℝ) :=
    fun z hz => single_moment_asymptotic z.1 z.2 (Finset.mem_filter.mp hz).2 ε hε
  have hev : ∀ᶠ X : ℕ in atTop, ∀ z ∈ IndexSet,
      |fullSum X z.1 z.2 - (X : ℝ) * (Real.log (7 / 4 : ℝ)) ^ (z.1 + z.2) /
        (2 * z.1.factorial * z.2.factorial)| ≤ ε * (X : ℝ) := by
    generalize hS : IndexSet = S at hall ⊢
    clear hS
    revert hall
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact Eventually.of_forall (fun _ _ hz => absurd hz (Finset.notMem_empty _))
    | insert z T hz ih =>
      intro hall
      have h1 := hall z (Finset.mem_insert_self z T)
      have h2 := ih (fun w hw => hall w (Finset.mem_insert_of_mem hw))
      filter_upwards [h1, h2] with X hX1 hX2 w hw
      rcases Finset.mem_insert.mp hw with rfl | hwT
      · exact hX1
      · exact hX2 w hwT
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₀, fun X hX a b hab => ?_⟩
  have hmem : (a, b) ∈ IndexSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, hab⟩
  exact hX₀ X hX (a, b) hmem

/-! ### 7. Part 2: Removing square-divisible hits and third-order inclusion-exclusion -/

private lemma square_divisible_weight_o_X (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ (Pset X).filter (fun p => ∃ r ∈ Iset X, r ^ 2 ∣ p + 2 ∨ r ^ 2 ∣ p - 2),
        Real.log (p : ℝ)) ≤ η * (X : ℝ) := by
  have h_o := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 42)).bound
    (by positivity : (0 : ℝ) < η / 8)
  have h_o' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o
  have h_rpow_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / (42 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_o', h_rpow_top.eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (100 : ℕ)]
    with X hXo hrpow4 hX100
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let Bad := (Pset X).filter (fun p => ∃ r ∈ Iset X, r ^ 2 ∣ p + 2 ∨ r ^ 2 ∣ p - 2)
  have hlog_le : (∑ p ∈ Bad, Real.log (p : ℝ)) ≤ (Bad.card : ℝ) * Real.log (X : ℝ) := by
    have hpt : ∀ p ∈ Bad, Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
      intro p hp
      have hpPset := (Finset.mem_filter.mp hp).1
      have hpI := (Finset.mem_filter.mp hpPset).1
      have hpP := (Finset.mem_filter.mp hpPset).2
      exact Real.log_le_log (by exact_mod_cast hpP.pos)
        (by exact_mod_cast ((Finset.mem_Ioc.mp hpI).2.trans (Nat.sub_le X 2)))
    calc
      (∑ p ∈ Bad, Real.log (p : ℝ)) ≤ ∑ _p ∈ Bad, Real.log (X : ℝ) := Finset.sum_le_sum hpt
      _ = (Bad.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBad_sub : Bad ⊆ (Iset X).biUnion (fun r =>
      ((Pset X).filter (fun p => r ^ 2 ∣ p + 2)) ∪ ((Pset X).filter (fun p => r ^ 2 ∣ p - 2))) := by
    intro p hp
    have ⟨hpP, r, hr, hdiv⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
    rcases hdiv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, h2⟩)
  have hcard_one : ∀ r ∈ Iset X,
      ((Pset X).filter (fun p => r ^ 2 ∣ p + 2)).card ≤ X / r ^ 2 ∧
      ((Pset X).filter (fun p => r ^ 2 ∣ p - 2)).card ≤ X / r ^ 2 := by
    intro r hr
    have hrP := (Finset.mem_filter.mp hr).2.1
    have hr2_pos : 0 < r ^ 2 := pow_pos hrP.pos 2
    constructor
    · let F := (Pset X).filter (fun p => r ^ 2 ∣ p + 2)
      have himg : F.image (fun p => (p + 2) / r ^ 2) ⊆ Finset.Icc 1 (X / r ^ 2) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
        have hp_hi : p ≤ X - 2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).2
        have hpos : 0 < (p + 2) / r ^ 2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr2_pos
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (by omega)⟩
      have hinj : Set.InjOn (fun p => (p + 2) / r ^ 2) (F : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hd₁ := (Finset.mem_filter.mp hp₁).2
        have hd₂ := (Finset.mem_filter.mp hp₂).2
        have h1 : r ^ 2 * ((p₁ + 2) / r ^ 2) = p₁ + 2 := Nat.mul_div_cancel' hd₁
        have h2 : r ^ 2 * ((p₂ + 2) / r ^ 2) = p₂ + 2 := Nat.mul_div_cancel' hd₂
        dsimp only at heq
        rw [heq] at h1
        omega
      calc
        F.card = (F.image (fun p => (p + 2) / r ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (X / r ^ 2)).card := Finset.card_le_card himg
        _ = X / r ^ 2 := by simp
    · let F := (Pset X).filter (fun p => r ^ 2 ∣ p - 2)
      have himg : F.image (fun p => (p - 2) / r ^ 2) ⊆ Finset.Icc 1 (X / r ^ 2) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
        have hpI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1)
        have hpos : 0 < (p - 2) / r ^ 2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr2_pos
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (by omega)⟩
      have hinj : Set.InjOn (fun p => (p - 2) / r ^ 2) (F : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have ⟨hp₁P, hd₁⟩ := Finset.mem_filter.mp hp₁
        have ⟨hp₂P, hd₂⟩ := Finset.mem_filter.mp hp₂
        have hp₁2 : 2 ≤ p₁ := (Finset.mem_filter.mp hp₁P).2.two_le
        have hp₂2 : 2 ≤ p₂ := (Finset.mem_filter.mp hp₂P).2.two_le
        have h1 : r ^ 2 * ((p₁ - 2) / r ^ 2) = p₁ - 2 := Nat.mul_div_cancel' hd₁
        have h2 : r ^ 2 * ((p₂ - 2) / r ^ 2) = p₂ - 2 := Nat.mul_div_cancel' hd₂
        dsimp only at heq
        rw [heq] at h1
        omega
      calc
        F.card = (F.image (fun p => (p - 2) / r ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (X / r ^ 2)).card := Finset.card_le_card himg
        _ = X / r ^ 2 := by simp
  have hBad_card : (Bad.card : ℝ) ≤ 2 * (X : ℝ) * ∑ r ∈ Iset X, (1 : ℝ) / ((r : ℝ) ^ 2) := by
    have hnat : Bad.card ≤ ∑ r ∈ Iset X, (X / r ^ 2 + X / r ^ 2) := by
      calc
        Bad.card ≤ ((Iset X).biUnion (fun r =>
            ((Pset X).filter (fun p => r ^ 2 ∣ p + 2)) ∪
            ((Pset X).filter (fun p => r ^ 2 ∣ p - 2)))).card := Finset.card_le_card hBad_sub
        _ ≤ ∑ r ∈ Iset X, (((Pset X).filter (fun p => r ^ 2 ∣ p + 2)) ∪
            ((Pset X).filter (fun p => r ^ 2 ∣ p - 2))).card := Finset.card_biUnion_le
        _ ≤ ∑ r ∈ Iset X, (X / r ^ 2 + X / r ^ 2) := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard_one r hr).1 (hcard_one r hr).2)
    have hcast : (Bad.card : ℝ) ≤ ∑ r ∈ Iset X, (2 * ((X / r ^ 2 : ℕ) : ℝ)) := by
      have : (Bad.card : ℝ) ≤ ∑ r ∈ Iset X, (((X / r ^ 2 : ℕ) : ℝ) + ((X / r ^ 2 : ℕ) : ℝ)) := by
        exact_mod_cast hnat
      refine this.trans_eq (Finset.sum_congr rfl fun r _ => by ring)
    refine hcast.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrP := (Finset.mem_filter.mp hr).2.1
    have hr2_pos : (0 : ℝ) < ((r ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hrP.pos 2
    have hdiv : ((X / r ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (r : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by exact_mod_cast pow_pos hrP.pos 2)]
      exact_mod_cast Nat.div_mul_le_self X (r ^ 2)
    have hrew : 2 * (X : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) = 2 * ((X : ℝ) / (r : ℝ) ^ 2) := by ring
    linarith only [hdiv, hrew]
  have hfl_ge : 4 ≤ ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ :=
    (Nat.le_floor_iff (by linarith only [hrpow4])).mpr hrpow4
  have hI_sub : Iset X ⊆ Finset.Icc ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ X := by
    intro r hr
    have h42 := (le_nat_pow_iff_rpow_le (by decide : 0 < 42)).mp (Finset.mem_filter.mp hr).2.2.2
    exact Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le h42, (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2⟩
  have htail : (∑ r ∈ Iset X, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤ 2 / ((X : ℝ) ^ (1 / (42 : ℝ))) := by
    have h1 : (∑ r ∈ Iset X, (1 : ℝ) / ((r : ℝ) ^ 2)) ≤
        ∑ r ∈ Finset.Icc ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ X, (1 : ℝ) / ((r : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun (r : ℕ) _ _ => div_nonneg zero_le_one (sq_nonneg (r : ℝ)))
    have h2 := sum_inv_sq_tail_le ⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ X (by omega)
    have h3 : (X : ℝ) ^ (1 / (42 : ℝ)) / 2 ≤ (⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ : ℝ) - 1 := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / (42 : ℝ)))
      linarith only [this, hrpow4]
    have h4 : 1 / ((⌊(X : ℝ) ^ (1 / (42 : ℝ))⌋₊ : ℝ) - 1) ≤ 1 / ((X : ℝ) ^ (1 / (42 : ℝ)) / 2) :=
      one_div_le_one_div_of_le (by linarith only [hrpow4]) h3
    have h5 : 1 / ((X : ℝ) ^ (1 / (42 : ℝ)) / 2) = 2 / ((X : ℝ) ^ (1 / (42 : ℝ))) := by ring
    exact (h1.trans h2).trans (h4.trans_eq h5)
  have hlog_small : Real.log (X : ℝ) ≤ (η / 8) * (X : ℝ) ^ (1 / (42 : ℝ)) := by
    have h1 : |Real.log (X : ℝ) ^ (1 : ℝ)| ≤ (η / 8) * |(X : ℝ) ^ (1 / (42 : ℝ))| := by
      simpa only [Real.norm_eq_abs] using hXo
    rw [Real.rpow_one, abs_of_pos hlogX_pos, abs_of_pos (by linarith only [hrpow4])] at h1
    exact h1
  calc
    (∑ p ∈ Bad, Real.log (p : ℝ)) ≤ (Bad.card : ℝ) * Real.log (X : ℝ) := hlog_le
    _ ≤ (2 * (X : ℝ) * (2 / ((X : ℝ) ^ (1 / (42 : ℝ))))) * Real.log (X : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hlogX_pos.le
      exact hBad_card.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = 4 * (X : ℝ) * (Real.log (X : ℝ) / ((X : ℝ) ^ (1 / (42 : ℝ)))) := by ring
    _ ≤ 4 * (X : ℝ) * (η / 8) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ (by linarith only [hrpow4])]
      exact hlog_small
    _ ≤ η * (X : ℝ) := by nlinarith only [hη, hXpos]

private lemma simple_hits_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ≤
        ∑ p ∈ (Pset X).filter (fun p =>
          (∃ r : ℕ, Rset X (p + 2) = {r} ∧ ¬ r ^ 2 ∣ p + 2) ∧
          (∃ r : ℕ, Rset X (p - 2) = {r} ∧ ¬ r ^ 2 ∣ p - 2)), Real.log (p : ℝ) := by
  obtain ⟨X₁, hX₁⟩ := moments_asymptotic (1 / 10000) (by norm_num)
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp (square_divisible_weight_o_X (1 / 100) (by norm_num))
  refine ⟨1 / 100, by norm_num, max (max X₁ X₂) 100, ?_⟩
  intro X hX
  have hX_1 : X₁ ≤ X := (le_max_left X₁ X₂).trans ((le_max_left _ 100).trans hX)
  have hX_2 : X₂ ≤ X := (le_max_right X₁ X₂).trans ((le_max_left _ 100).trans hX)
  have hX100 : 100 ≤ X := (le_max_right _ 100).trans hX
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  let BothOne := (Pset X).filter (fun p => (Rset X (p + 2)).card = 1 ∧ (Rset X (p - 2)).card = 1)
  let Bad := (Pset X).filter (fun p => ∃ r ∈ Iset X, r ^ 2 ∣ p + 2 ∨ r ^ 2 ∣ p - 2)
  let Good := (Pset X).filter (fun p =>
    (∃ r : ℕ, Rset X (p + 2) = {r} ∧ ¬ r ^ 2 ∣ p + 2) ∧
    (∃ r : ℕ, Rset X (p - 2) = {r} ∧ ¬ r ^ 2 ∣ p - 2))
  -- Step 1: Lower bound ∑_{p ∈ BothOne} log p using incExcl3 and Part 1
  have hIE_le : (∑ p ∈ Pset X, Real.log (p : ℝ) *
      incExcl3 (Rset X (p + 2)).card (Rset X (p - 2)).card) ≤
      ∑ p ∈ BothOne, Real.log (p : ℝ) := by
    have hpt : ∀ p ∈ Pset X,
        Real.log (p : ℝ) * incExcl3 (Rset X (p + 2)).card (Rset X (p - 2)).card ≤
          if (Rset X (p + 2)).card = 1 ∧ (Rset X (p - 2)).card = 1 then Real.log (p : ℝ) else 0 := by
      intro p hp
      have hlogp : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      have h := mul_le_mul_of_nonneg_left
        (incExcl3_le_ind (Rset X (p + 2)).card (Rset X (p - 2)).card) hlogp
      split_ifs at h ⊢ <;> linarith only [h]
    calc
      (∑ p ∈ Pset X, Real.log (p : ℝ) * incExcl3 (Rset X (p + 2)).card (Rset X (p - 2)).card)
          ≤ ∑ p ∈ Pset X, if (Rset X (p + 2)).card = 1 ∧ (Rset X (p - 2)).card = 1
              then Real.log (p : ℝ) else 0 := Finset.sum_le_sum hpt
      _ = ∑ p ∈ BothOne, Real.log (p : ℝ) := by rw [← Finset.sum_filter]
  have hIE_expand : (∑ p ∈ Pset X, Real.log (p : ℝ) *
      incExcl3 (Rset X (p + 2)).card (Rset X (p - 2)).card) =
      fullSum X 1 1 - 2 * fullSum X 2 1 - 2 * fullSum X 1 2
      + 3 * fullSum X 3 1 + 4 * fullSum X 2 2 + 3 * fullSum X 1 3
      - 4 * fullSum X 4 1 - 6 * fullSum X 3 2 - 6 * fullSum X 2 3 - 4 * fullSum X 1 4 := by
    have hpt : ∀ p ∈ Pset X,
        Real.log (p : ℝ) * incExcl3 (Rset X (p + 2)).card (Rset X (p - 2)).card =
        Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 1 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 1 : ℕ) : ℝ)
        - 2 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 2 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 1 : ℕ) : ℝ))
        - 2 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 1 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 2 : ℕ) : ℝ))
        + 3 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 3 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 1 : ℕ) : ℝ))
        + 4 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 2 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 2 : ℕ) : ℝ))
        + 3 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 1 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 3 : ℕ) : ℝ))
        - 4 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 4 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 1 : ℕ) : ℝ))
        - 6 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 3 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 2 : ℕ) : ℝ))
        - 6 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 2 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 3 : ℕ) : ℝ))
        - 4 * (Real.log (p : ℝ) * (((Rset X (p + 2)).card.choose 1 : ℕ) : ℝ) * (((Rset X (p - 2)).card.choose 4 : ℕ) : ℝ)) := by
      intro p _; unfold incExcl3; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have h11 := (abs_le.mp (hX₁ X hX_1 1 1 (by decide)))
  have h21 := (abs_le.mp (hX₁ X hX_1 2 1 (by decide)))
  have h12 := (abs_le.mp (hX₁ X hX_1 1 2 (by decide)))
  have h31 := (abs_le.mp (hX₁ X hX_1 3 1 (by decide)))
  have h22 := (abs_le.mp (hX₁ X hX_1 2 2 (by decide)))
  have h13 := (abs_le.mp (hX₁ X hX_1 1 3 (by decide)))
  have h41 := (abs_le.mp (hX₁ X hX_1 4 1 (by decide)))
  have h32 := (abs_le.mp (hX₁ X hX_1 3 2 (by decide)))
  have h23 := (abs_le.mp (hX₁ X hX_1 2 3 (by decide)))
  have h14 := (abs_le.mp (hX₁ X hX_1 1 4 (by decide)))
  norm_num [Nat.factorial] at h11 h21 h12 h31 h22 h13 h41 h32 h23 h14
  have hpois := incExcl3_poisson_lower
  have hpoisX := mul_le_mul_of_nonneg_right hpois hXnn
  have hBothOne_ge : (1 / 50 : ℝ) * (X : ℝ) ≤ ∑ p ∈ BothOne, Real.log (p : ℝ) := by
    linarith only [hIE_le, hIE_expand, h11.1, h21.2, h12.2, h31.1, h22.1, h13.1,
      h41.2, h32.2, h23.2, h14.2, hpoisX, hXnn]
  -- Step 2: BothOne ⊆ Good ∪ Bad
  have hsub_union : BothOne ⊆ Good ∪ Bad := by
    intro p hp
    have ⟨hpPset, hc1, hc2⟩ := Finset.mem_filter.mp hp
    have hpI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpPset).1)
    obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨r₂, hr₂⟩ := Finset.card_eq_one.mp hc2
    have hr₁_mem : r₁ ∈ Rset X (p + 2) := by rw [hr₁]; exact Finset.mem_singleton_self r₁
    have hr₂_mem : r₂ ∈ Rset X (p - 2) := by rw [hr₂]; exact Finset.mem_singleton_self r₂
    have hr₁I : r₁ ∈ Iset X := by
      rw [Rset_eq_filter_Iset (by omega) (by omega)] at hr₁_mem
      exact (Finset.mem_filter.mp hr₁_mem).1
    have hr₂I : r₂ ∈ Iset X := by
      rw [Rset_eq_filter_Iset (by omega) (by omega)] at hr₂_mem
      exact (Finset.mem_filter.mp hr₂_mem).1
    by_cases hsq : r₁ ^ 2 ∣ p + 2 ∨ r₂ ^ 2 ∣ p - 2
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hpPset, ?_⟩
      rcases hsq with h1 | h2
      · exact ⟨r₁, hr₁I, Or.inl h1⟩
      · exact ⟨r₂, hr₂I, Or.inr h2⟩
    · push Not at hsq
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hpPset, ⟨r₁, hr₁, hsq.1⟩, ⟨r₂, hr₂, hsq.2⟩⟩
  have hsum_union : (∑ p ∈ BothOne, Real.log (p : ℝ)) ≤
      (∑ p ∈ Good, Real.log (p : ℝ)) + (∑ p ∈ Bad, Real.log (p : ℝ)) := by
    have hnn : ∀ p ∈ Good ∪ Bad, 0 ≤ Real.log (p : ℝ) := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.one_le)
      · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.one_le)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun p hp _ => hnn p hp)
    have h2 : (∑ p ∈ Good ∪ Bad, Real.log (p : ℝ)) ≤
        (∑ p ∈ Good, Real.log (p : ℝ)) + (∑ p ∈ Bad, Real.log (p : ℝ)) := by
      have hui := Finset.sum_union_inter (s₁ := Good) (s₂ := Bad) (f := fun p : ℕ => Real.log (p : ℝ))
      have hinter : 0 ≤ ∑ p ∈ Good ∩ Bad, Real.log (p : ℝ) :=
        Finset.sum_nonneg (fun p hp => hnn p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1))
      linarith only [hui, hinter]
    exact h1.trans h2
  have hBad_le := hX₂ X hX_2
  linarith only [hBothOne_ge, hsum_union, hBad_le]

theorem main_theorem :
    let P := fun X : ℕ => (Finset.Ioc (X / 2) (X - 2)).filter Nat.Prime
    let R := fun X m : ℕ => m.primeFactors.filter fun r => r ^ 24 ≤ X ∧ X ≤ r ^ 42
    let one := fun X m : ℕ => ∃ r : ℕ, R X m = {r} ∧ ¬ r ^ 2 ∣ m
    let μ := Real.log (7 / 4)
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ a b : ℕ, a + b ≤ 12 →
      |(∑ p ∈ P X, Real.log p * (((R X (p + 2)).card.choose a : ℕ) : ℝ) *
        (((R X (p - 2)).card.choose b : ℕ) : ℝ)) -
        (X : ℝ) * μ ^ (a + b) / (2 * a.factorial * b.factorial)| ≤ ε * X) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * X ≤ ∑ p ∈ (P X).filter (fun p => one X (p + 2) ∧ one X (p - 2)), Real.log p :=
  ⟨moments_asymptotic, simple_hits_lower⟩

end
end TwinPrimesBothNeighborsMain

theorem Conjectures.TwinPrimes.BothNeighborsTwelveAndSimpleHits : (by
  classical
  exact
    let P := fun X : ℕ => (Finset.Ioc (X/2) (X-2)).filter Nat.Prime
    let R := fun X m : ℕ => m.primeFactors.filter fun r => r^24 ≤ X ∧ X ≤ r^42
    let one := fun X m : ℕ => ∃ r : ℕ, R X m = {r} ∧ ¬ r^2 ∣ m
    let μ := Real.log (7/4)
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ a b : ℕ, a+b ≤ 12 →
      |(∑ p ∈ P X, Real.log p * (((R X (p+2)).card.choose a : ℕ) : ℝ) *
        (((R X (p-2)).card.choose b : ℕ) : ℝ)) -
        (X : ℝ)*μ^(a+b)/(2*a.factorial*b.factorial)| ≤ ε * X) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * X ≤ ∑ p ∈ (P X).filter (fun p => one X (p+2) ∧ one X (p-2)), Real.log p) := by
  exact TwinPrimesBothNeighborsMain.main_theorem
