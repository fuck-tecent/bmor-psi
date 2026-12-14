import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhRect
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairMap
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSingle

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Dropping the Coprimality Constraint and Signed Rectangle Sums -/

/-- Sum of `vonMangoldt` over powers `r^a ≤ Y` (`a ≥ 1`) of a fixed prime `r` is at most `log Y`. -/
lemma sum_vonMangoldt_prime_pows_le (r Y : ℕ) (hr : Nat.Prime r) (hY : 1 ≤ Y) :
    ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => r ∣ k), vonMangoldt k ≤ Real.log (Y : ℝ) := by
  have hr2 : 2 ≤ r := hr.two_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  set L := Nat.log r Y
  have hsub : (Finset.Icc 1 Y).filter (fun k => r ∣ k ∧ vonMangoldt k ≠ 0) ⊆
      (Finset.Icc 1 L).image (fun a => r ^ a) := by
    intro k hk
    rcases Finset.mem_filter.1 hk with ⟨hkIcc, hrk, hne⟩
    rcases Finset.mem_Icc.1 hkIcc with ⟨hk1, hkY⟩
    have hpp : IsPrimePow k := vonMangoldt_ne_zero_iff.1 hne
    rcases hpp with ⟨p, a, hp_pr, ha_pos, hpa⟩
    have hp_nat : Nat.Prime p := Nat.prime_iff.2 hp_pr
    have hrp : r = p := by
      have hdvd : r ∣ p ^ a := hpa ▸ hrk
      have h1 := hr.dvd_of_dvd_pow hdvd
      exact ((Nat.dvd_prime hp_nat).1 h1).resolve_left hr.ne_one
    subst hrp
    have haL : a ≤ L := Nat.le_log_of_pow_le (by omega : 1 < r) (hpa ▸ hkY)
    exact Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨ha_pos, haL⟩, hpa⟩
  have hrew : ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => r ∣ k), vonMangoldt k =
      ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => r ∣ k ∧ vonMangoldt k ≠ 0), vonMangoldt k := by
    symm
    refine Finset.sum_subset ?_ fun k hk hnot => ?_
    · intro k hk; rcases Finset.mem_filter.1 hk with ⟨h1, h2, _⟩; exact Finset.mem_filter.2 ⟨h1, h2⟩
    · rcases Finset.mem_filter.1 hk with ⟨h1, h2⟩
      by_contra hne; exact hnot (Finset.mem_filter.2 ⟨h1, h2, hne⟩)
  rw [hrew]
  calc ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => r ∣ k ∧ vonMangoldt k ≠ 0), vonMangoldt k
      ≤ ∑ k ∈ (Finset.Icc 1 L).image (fun a => r ^ a), vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ ≤ ∑ a ∈ Finset.Icc 1 L, vonMangoldt (r ^ a) :=
        Finset.sum_image_le_of_nonneg fun _ _ => vonMangoldt_nonneg
    _ = ∑ _a ∈ Finset.Icc 1 L, Real.log (r : ℝ) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hr]
    _ = (L : ℝ) * Real.log (r : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = Real.log (((r ^ L : ℕ) : ℝ)) := by rw [Nat.cast_pow, Real.log_pow]
    _ ≤ Real.log (Y : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast Nat.pow_log_le_self r (by omega)

/-- The non-coprime (`¬ Nat.Coprime k1 q`) contribution to a rectangle congruence sum is `≤ 2 log q (log Y)^2`. -/
lemma noncoprime_congruence_sum_le (q c A1 B1 A2 B2 Y : ℕ) (hq : 2 ≤ q)
    (hA1 : 1 ≤ A1) (hBY1 : B1 ≤ Y) (hA2 : 1 ≤ A2) (hBY2 : B2 ≤ Y) (hY : 2 ≤ Y) :
    ∑ p ∈ (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
        (fun p => ¬ Nat.Coprime p.1 q ∧ p.2 % q = (c * p.1) % q),
        vonMangoldt p.1 * vonMangoldt p.2 ≤
      2 * Real.log (q : ℝ) * (Real.log (Y : ℝ)) ^ 2 := by
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  set S := (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
    (fun p => ¬ Nat.Coprime p.1 q ∧ p.2 % q = (c * p.1) % q)
  have hsub : S.filter (fun p => vonMangoldt p.1 * vonMangoldt p.2 ≠ 0) ⊆
      q.primeFactors.biUnion (fun r =>
        ((Finset.Icc 1 Y).filter (fun k => r ∣ k)) ×ˢ ((Finset.Icc 1 Y).filter (fun k => r ∣ k))) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpS, hne⟩
    rcases Finset.mem_filter.1 hpS with ⟨hpProd, hnc, hmod⟩
    rcases Finset.mem_product.1 hpProd with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.1 hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_Icc.1 hp2 with ⟨h2a, h2b⟩
    have hne1 : vonMangoldt p.1 ≠ 0 := left_ne_zero_of_mul hne
    have hpp1 : IsPrimePow p.1 := vonMangoldt_ne_zero_iff.1 hne1
    rcases hpp1 with ⟨r, a, hr_pr, ha_pos, hra⟩
    have hr : Nat.Prime r := Nat.prime_iff.2 hr_pr
    have hr_dvd_p1 : r ∣ p.1 := hra ▸ dvd_pow_self r (by omega)
    have hr_dvd_q : r ∣ q := by
      by_contra hnd
      have hcop_rq : Nat.Coprime r q := (hr.coprime_iff_not_dvd.2 hnd)
      have hcop_p1 : Nat.Coprime p.1 q := hra ▸ hcop_rq.pow_left a
      exact hnc hcop_p1
    have hr_dvd_p2 : r ∣ p.2 := by
      have h1 : p.2 % r = (c * p.1) % r := by
        have h := congrArg (· % r) hmod
        rwa [Nat.mod_mod_of_dvd _ hr_dvd_q, Nat.mod_mod_of_dvd _ hr_dvd_q] at h
      have h2 : (c * p.1) % r = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hr_dvd_p1 c)
      exact Nat.dvd_of_mod_eq_zero (h1.trans h2)
    refine Finset.mem_biUnion.2 ⟨r, Nat.mem_primeFactors.2 ⟨hr, hr_dvd_q, by omega⟩, ?_⟩
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hr_dvd_p1⟩,
       Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hr_dvd_p2⟩⟩
  have hrew : ∑ p ∈ S, vonMangoldt p.1 * vonMangoldt p.2 =
      ∑ p ∈ S.filter (fun p => vonMangoldt p.1 * vonMangoldt p.2 ≠ 0), vonMangoldt p.1 * vonMangoldt p.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    by_contra hne; exact hnot (Finset.mem_filter.2 ⟨hp, hne⟩)
  have hcard_pf : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
    have hpow : 2 ^ q.primeFactors.card ≤ q := by
      have h1 : 2 ^ q.primeFactors.card = ∏ _r ∈ q.primeFactors, 2 := by simp
      rw [h1]
      calc ∏ _r ∈ q.primeFactors, 2 ≤ ∏ r ∈ q.primeFactors, r :=
            Finset.prod_le_prod' fun r hr => (Nat.prime_of_mem_primeFactors hr).two_le
        _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    have hpowR : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) q.primeFactors.card]
  rw [hrew]
  calc ∑ p ∈ S.filter (fun p => vonMangoldt p.1 * vonMangoldt p.2 ≠ 0), vonMangoldt p.1 * vonMangoldt p.2
      ≤ ∑ p ∈ q.primeFactors.biUnion (fun r =>
          ((Finset.Icc 1 Y).filter (fun k => r ∣ k)) ×ˢ ((Finset.Icc 1 Y).filter (fun k => r ∣ k))),
          vonMangoldt p.1 * vonMangoldt p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    _ ≤ ∑ r ∈ q.primeFactors, ∑ p ∈ ((Finset.Icc 1 Y).filter (fun k => r ∣ k)) ×ˢ
          ((Finset.Icc 1 Y).filter (fun k => r ∣ k)), vonMangoldt p.1 * vonMangoldt p.2 :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    _ ≤ ∑ _r ∈ q.primeFactors, (Real.log (Y : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.sum_product, ← Finset.sum_mul_sum, ← sq]
        have h1 := sum_vonMangoldt_prime_pows_le r Y (Nat.prime_of_mem_primeFactors hr) (by omega)
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg) h1 2
    _ = (q.primeFactors.card : ℝ) * (Real.log (Y : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log (q : ℝ)) * (Real.log (Y : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_pf (sq_nonneg _)
    _ = 2 * Real.log (q : ℝ) * (Real.log (Y : ℝ)) ^ 2 := by ring

/-- Helper: integer interval length approximation `|posLen α β - (max 0 β - max 0 α)| ≤ 3`. -/
private lemma pos_interval_len_approx (α β : ℝ) (hαβ : α ≤ β) :
    let A := max 1 (⌈α⌉.toNat)
    let B := ⌊β⌋.toNat
    |(if A ≤ B then ((B - A : ℕ) : ℝ) else 0) - (max 0 β - max 0 α)| ≤ 3 := by
  dsimp only
  set A := max 1 (⌈α⌉.toNat)
  set B := ⌊β⌋.toNat
  by_cases hβ0 : β ≤ 0
  · have hα0 : α ≤ 0 := hαβ.trans hβ0
    have hB0 : B = 0 := by
      have : ⌊β⌋ ≤ 0 := Int.floor_le_iff.2 (by push_cast; linarith)
      exact Int.toNat_of_nonpos this
    have hlt : ¬ A ≤ B := by omega
    rw [if_neg hlt, max_eq_left hβ0, max_eq_left hα0]; norm_num
  · push Not at hβ0
    have hfl_nn : 0 ≤ ⌊β⌋ := Int.floor_nonneg.2 hβ0.le
    have hB_cast : (B : ℝ) = (⌊β⌋ : ℝ) := by
      have : (B : ℤ) = ⌊β⌋ := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast this
    have hB_le : (B : ℝ) ≤ β := hB_cast ▸ Int.floor_le β
    have hB_ge : β - 1 < (B : ℝ) := hB_cast ▸ Int.sub_one_lt_floor β
    have hA_lo : max 0 α ≤ (A : ℝ) := by
      rw [max_le_iff]
      constructor
      · positivity
      · by_cases hα0 : α ≤ 0
        · exact hα0.trans (by positivity)
        · push Not at hα0
          have hc_nn : 0 ≤ ⌈α⌉ := Int.ceil_nonneg hα0.le
          have hc_cast : ((⌈α⌉.toNat : ℕ) : ℝ) = (⌈α⌉ : ℝ) := by
            have : ((⌈α⌉.toNat : ℕ) : ℤ) = ⌈α⌉ := Int.toNat_of_nonneg hc_nn
            exact_mod_cast this
          have hle1 : (⌈α⌉.toNat : ℝ) ≤ (A : ℝ) := by exact_mod_cast (le_max_right 1 ⌈α⌉.toNat)
          exact (Int.le_ceil α).trans (hc_cast ▸ hle1)
    have hA_hi : (A : ℝ) ≤ max 0 α + 2 := by
      by_cases h1 : ⌈α⌉.toNat ≤ 1
      · have hA1 : A = 1 := max_eq_left h1
        rw [hA1, Nat.cast_one]; linarith [le_max_left (0 : ℝ) α]
      · push Not at h1
        have hA2 : A = ⌈α⌉.toNat := max_eq_right (by omega)
        have hc_pos : 0 ≤ ⌈α⌉ := by omega
        have hc_cast : (A : ℝ) = (⌈α⌉ : ℝ) := by
          rw [hA2]
          have : ((⌈α⌉.toNat : ℕ) : ℤ) = ⌈α⌉ := Int.toNat_of_nonneg hc_pos
          exact_mod_cast this
        rw [hc_cast]
        have hlt := Int.ceil_lt_add_one α
        linarith [le_max_right (0 : ℝ) α]
    rw [max_eq_right hβ0.le]
    by_cases hAB : A ≤ B
    · rw [if_pos hAB, Nat.cast_sub hAB, abs_le]; constructor <;> linarith
    · push Not at hAB
      rw [if_neg (by omega)]
      have hBA : (B : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast hAB
      have hmax_le : max 0 α ≤ β := max_le hβ0.le hαβ
      rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **GRH Signed Rectangle Congruence Sum**:
Sums `Λ(k1) * Λ(|l2|)` over `k1 ∈ [A1, B1]` odd, `l2 ∈ [⌈α⌉, ⌊β⌋]` with `l2 ≡ c * k1 (mod q)`,
handling both positive and negative `l2` and dropping `Nat.Coprime k1 q`. -/
theorem grh_signed_rect_congruence_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (q c A1 B1 Y : ℕ) (α β : ℝ),
      2 ≤ q → 2 ∣ q → Nat.Coprime c q →
      1 ≤ A1 → A1 ≤ B1 → B1 ≤ Y → 2 ≤ Y →
      -(Y : ℝ) ≤ α → α ≤ β → β ≤ (Y : ℝ) →
      |(∑ p ∈ (Finset.Icc A1 B1 ×ˢ Finset.Icc ⌈α⌉ ⌊β⌋).filter
          (fun p : ℕ × ℤ => p.1 % 2 = 1 ∧ p.2 % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ)),
          vonMangoldt p.1 * vonMangoldt p.2.natAbs) -
        (((B1 - A1 : ℕ) : ℝ) * (β - α)) / (q.totient : ℝ)| ≤
        C * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
          (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
  obtain ⟨Cr, hCr, hrect⟩ := grh_rect_congruence_sum
  refine ⟨12 * Cr + 30, by positivity,
    fun q c A1 B1 Y α β hq h2q hcop hA1 hAB1 hBY1 hY hα_lo hαβ hβ_hi => ?_⟩
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) := by
    have h8 : (8 : ℝ) ≤ 2 * (q : ℝ) * (Y : ℝ) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      nlinarith
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hsqrtY_ge1 : (1 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hYpos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ Y)
  have hY32 : (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hYpos.le (by norm_num)]; norm_num
  -- Helper for a single positive-k2 rectangle without the coprimality constraint
  have hpos_rect : ∀ (c0 A2 B2 : ℕ), Nat.Coprime c0 q → 1 ≤ A2 → B2 ≤ Y →
      |(∑ p ∈ (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
          (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % q = (c0 * p.1) % q),
          vonMangoldt p.1 * vonMangoldt p.2) -
        (if A2 ≤ B2 then (((B1 - A1 : ℕ) : ℝ) * ((B2 - A2 : ℕ) : ℝ)) / (q.totient : ℝ) else 0)| ≤
        (3 * Cr + 4) * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
          (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
    intro c0 A2 B2 hc0 hA2 hBY2
    by_cases hAB2 : A2 ≤ B2
    · rw [if_pos hAB2]
      set Rfull := (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
        (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % q = (c0 * p.1) % q)
      set Rcop := (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
        (fun p : ℕ × ℕ => Nat.Coprime p.1 q ∧ p.2 % q = (c0 * p.1) % q)
      set Rnc := (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
        (fun p : ℕ × ℕ => (p.1 % 2 = 1 ∧ ¬ Nat.Coprime p.1 q) ∧ p.2 % q = (c0 * p.1) % q)
      have hcop_odd : ∀ k : ℕ, Nat.Coprime k q → k % 2 = 1 := by
        intro k hk
        have h2k : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right h2q hk
        exact Nat.odd_iff.1 (Nat.coprime_two_right.1 h2k)
      have hunion : Rfull = Rcop ∪ Rnc := by
        ext p; simp only [Rfull, Rcop, Rnc, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hodd, hmod⟩
          by_cases hc : Nat.Coprime p.1 q
          · left; exact ⟨hp, hc, hmod⟩
          · right; exact ⟨hp, ⟨hodd, hc⟩, hmod⟩
        · rintro (⟨hp, hc, hmod⟩ | ⟨hp, ⟨hodd, _⟩, hmod⟩)
          · exact ⟨hp, hcop_odd p.1 hc, hmod⟩
          · exact ⟨hp, hodd, hmod⟩
      have hdisj : Disjoint Rcop Rnc := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.1 h2).2.1.2 (Finset.mem_filter.1 h1).2.1
      rw [hunion, Finset.sum_union hdisj]
      have h1 := hrect q c0 A1 B1 A2 B2 Y (by omega) hc0 hA1 hAB1 hBY1 hA2 hAB2 hBY2 hY
      have h2_sub : Rnc ⊆ (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
          (fun p : ℕ × ℕ => ¬ Nat.Coprime p.1 q ∧ p.2 % q = (c0 * p.1) % q) := by
        intro p hp; rcases Finset.mem_filter.1 hp with ⟨hp1, ⟨_, hnc⟩, hmod⟩
        exact Finset.mem_filter.2 ⟨hp1, hnc, hmod⟩
      have h2 : ∑ p ∈ Rnc, vonMangoldt p.1 * vonMangoldt p.2 ≤
          2 * Real.log (q : ℝ) * (Real.log (Y : ℝ)) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg h2_sub fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg).trans
          (noncoprime_congruence_sum_le q c0 A1 B1 A2 B2 Y hq hA1 hBY1 hA2 hBY2 hY)
      have h2_nn : 0 ≤ ∑ p ∈ Rnc, vonMangoldt p.1 * vonMangoldt p.2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
      have hlogq : Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) :=
        Real.log_le_log hqpos (by nlinarith [show (2 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY])
      have hlogY : Real.log (Y : ℝ) ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) :=
        Real.log_le_log hYpos (by nlinarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq])
      have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
      have h2_bd : 2 * Real.log (q : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤
          2 * (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 := by
        have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
        have h3 : Real.log (q : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 3 := by
          have := mul_le_mul hlogq (pow_le_pow_left₀ hlogY_nn hlogY 2) (sq_nonneg _) (by linarith)
          linarith [show (Real.log (2 * (q : ℝ) * (Y : ℝ))) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 =
            (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 3 by ring]
        have h4 : (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 3 ≤ (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 := by
          nlinarith [sq_nonneg (Real.log (2 * (q : ℝ) * (Y : ℝ)))]
        nlinarith [pow_nonneg (show 0 ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) by linarith) 4]
      have hL12 : ((B1 - A1 : ℕ) : ℝ) + ((B2 - A2 : ℕ) : ℝ) ≤ 2 * (Y : ℝ) := by
        have hle1 : ((B1 - A1 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : B1 - A1 ≤ Y)
        have hle2 : ((B2 - A2 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : B2 - A2 ≤ Y)
        linarith
      have h1_term : (((B1 - A1 : ℕ) : ℝ) + ((B2 - A2 : ℕ) : ℝ)) * Real.sqrt (Y : ℝ) *
          (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) ≤
          2 * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ)) := by
        rw [← hY32]
        have hmul : (((B1 - A1 : ℕ) : ℝ) + ((B2 - A2 : ℕ) : ℝ)) * Real.sqrt (Y : ℝ) *
            (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 ≤
            (2 * (Y : ℝ)) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL12 (Real.sqrt_nonneg _)) (sq_nonneg _)
        have hdiv := div_le_div_of_nonneg_right hmul hphi_pos.le
        linarith [show (2 * (Y : ℝ)) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) =
          2 * ((Y : ℝ) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ)) by ring]
      have htri : |(∑ p ∈ Rcop, vonMangoldt p.1 * vonMangoldt p.2) +
            (∑ p ∈ Rnc, vonMangoldt p.1 * vonMangoldt p.2) -
            ((B1 - A1 : ℕ) : ℝ) * ((B2 - A2 : ℕ) : ℝ) / (q.totient : ℝ)| ≤
          |(∑ p ∈ Rcop, vonMangoldt p.1 * vonMangoldt p.2) -
            ((B1 - A1 : ℕ) : ℝ) * ((B2 - A2 : ℕ) : ℝ) / (q.totient : ℝ)| +
          ∑ p ∈ Rnc, vonMangoldt p.1 * vonMangoldt p.2 := by
        rw [show (∑ p ∈ Rcop, vonMangoldt p.1 * vonMangoldt p.2) +
            (∑ p ∈ Rnc, vonMangoldt p.1 * vonMangoldt p.2) -
            ((B1 - A1 : ℕ) : ℝ) * ((B2 - A2 : ℕ) : ℝ) / (q.totient : ℝ) =
          ((∑ p ∈ Rcop, vonMangoldt p.1 * vonMangoldt p.2) -
            ((B1 - A1 : ℕ) : ℝ) * ((B2 - A2 : ℕ) : ℝ) / (q.totient : ℝ)) +
          (∑ p ∈ Rnc, vonMangoldt p.1 * vonMangoldt p.2) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg h2_nn])
      have hnn1 : 0 ≤ (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) := by positivity
      have hnn2 : 0 ≤ (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 := by positivity
      nlinarith [hCr, h1, h1_term, h2, h2_bd, htri]
    · rw [if_neg hAB2, Finset.Icc_eq_empty hAB2, Finset.product_empty, Finset.filter_empty,
        Finset.sum_empty, sub_zero, abs_zero]
      positivity
  -- Split signed l2 ∈ Icc ⌈α⌉ ⌊β⌋ into l2 > 0 (mapped to k2 = l2.toNat) and l2 < 0 (mapped to k2 = (-l2).toNat)!
  set A2p : ℕ := max 1 (⌈α⌉.toNat)
  set B2p : ℕ := ⌊β⌋.toNat
  set A2m : ℕ := max 1 (⌈-β⌉.toNat)
  set B2m : ℕ := ⌊-α⌋.toNat
  have hB2p_le : B2p ≤ Y := by
    dsimp only [B2p]
    have hfl : ⌊β⌋ ≤ (Y : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
    omega
  have hB2m_le : B2m ≤ Y := by
    dsimp only [B2m]
    have hfl : ⌊-α⌋ ≤ (Y : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
    omega
  set c' : ℕ := (q - c % q) % q
  have hc'_cop : Nat.Coprime c' q := by
    have hcm_lt : c % q < q := Nat.mod_lt c (by omega)
    have hcq : Nat.Coprime (c % q) q := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop
    have hsub : Nat.Coprime (q - c % q) q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hle1 : Nat.gcd (q - c % q) q ∣ Nat.gcd (c % q) q := by
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have h1 := Nat.gcd_dvd_left (q - c % q) q
        have h2 := Nat.gcd_dvd_right (q - c % q) q
        have hd := Nat.dvd_sub h2 h1
        rwa [Nat.sub_sub_self (by omega)] at hd
      have hle2 : Nat.gcd (c % q) q ∣ Nat.gcd (q - c % q) q :=
        Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
      rw [Nat.dvd_antisymm hle1 hle2]; exact hcq
    dsimp only [c']
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hsub
  -- Split signed sum S = S_pos + S_neg!
  set Sfull := (Finset.Icc A1 B1 ×ˢ Finset.Icc ⌈α⌉ ⌊β⌋).filter
    (fun p : ℕ × ℤ => p.1 % 2 = 1 ∧ p.2 % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ))
  set Spos := (Finset.Icc A1 B1 ×ˢ Finset.Icc A2p B2p).filter
    (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % q = (c * p.1) % q)
  set Sneg := (Finset.Icc A1 B1 ×ˢ Finset.Icc A2m B2m).filter
    (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % q = (c' * p.1) % q)
  have hsplit_S : ∑ p ∈ Sfull, vonMangoldt p.1 * vonMangoldt p.2.natAbs =
      (∑ p ∈ Spos, vonMangoldt p.1 * vonMangoldt p.2) +
      (∑ p ∈ Sneg, vonMangoldt p.1 * vonMangoldt p.2) := by
    set Fp := Sfull.filter (fun p => 0 < p.2)
    set Fm := Sfull.filter (fun p => p.2 < 0)
    have hzero : ∑ p ∈ Sfull, vonMangoldt p.1 * vonMangoldt p.2.natAbs =
        ∑ p ∈ Fp ∪ Fm, vonMangoldt p.1 * vonMangoldt p.2.natAbs := by
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun p hp hnot => ?_
      have hp20 : p.2 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot (Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hp, hlt⟩)))
        · exact hnot (Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hp, hgt⟩)))
      simp [hp20]
    have hdisj : Disjoint Fp Fm := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    rw [hzero, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun p _ => (p.1, p.2.toNat)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpS, hp2⟩
        rcases Finset.mem_filter.1 hpS with ⟨hpProd, hodd, hmod⟩
        rcases Finset.mem_product.1 hpProd with ⟨h1, h2⟩
        rcases Finset.mem_Icc.1 h2 with ⟨ha, hb⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, hodd, ?_⟩
        have hcast : ((p.2.toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg (by omega)
        have hmodZ : ((p.2.toNat % q : ℕ) : ℤ) = (((c * p.1) % q : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod, hcast, Nat.cast_mul]; exact hmod
        exact_mod_cast hmodZ
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.1 hp1).2; have h2 := (Finset.mem_filter.1 hp2).2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (by omega)
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpProd, hodd, hmod⟩
        rcases Finset.mem_product.1 hpProd with ⟨h1, h2⟩
        rcases Finset.mem_Icc.1 h2 with ⟨ha, hb⟩
        have hp2_pos : 0 < (p.2 : ℤ) := by omega
        refine ⟨(p.1, (p.2 : ℤ)), Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, hodd, ?_⟩, hp2_pos⟩, ?_⟩
        · have : ((p.2 % q : ℕ) : ℤ) = (((c * p.1) % q : ℕ) : ℤ) := by exact_mod_cast hmod
          simpa [Int.natCast_emod, Nat.cast_mul] using this
        · simp
      · intro p hp
        have hp2 := (Finset.mem_filter.1 hp).2
        have : p.2.natAbs = p.2.toNat := by omega
        rw [this]
    · refine Finset.sum_bij (fun p _ => (p.1, (-p.2).toNat)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpS, hp2⟩
        rcases Finset.mem_filter.1 hpS with ⟨hpProd, hodd, hmod⟩
        rcases Finset.mem_product.1 hpProd with ⟨h1, h2⟩
        rcases Finset.mem_Icc.1 h2 with ⟨ha, hb⟩
        have hneg_ge : ⌈-β⌉ ≤ -p.2 := by
          have : -(⌊β⌋ : ℤ) ≤ -p.2 := by omega
          have hfl : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
          have hleR : -β ≤ (-(p.2 : ℤ) : ℝ) := by
            have : (p.2 : ℝ) ≤ (⌊β⌋ : ℝ) := by exact_mod_cast hb
            push_cast; linarith
          exact Int.ceil_le.2 hleR
        have hneg_le : -p.2 ≤ ⌊-α⌋ := by
          have hce : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
          have hleR : (-(p.2 : ℤ) : ℝ) ≤ -α := by
            have : (⌈α⌉ : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast ha
            push_cast; linarith
          exact Int.le_floor.2 hleR
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, hodd, ?_⟩
        have hcast : (((-p.2).toNat : ℕ) : ℤ) = -p.2 := Int.toNat_of_nonneg (by omega)
        have hq_dvd : (q : ℤ) ∣ p.2 - (c : ℤ) * (p.1 : ℤ) :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hmod)
        have hc'_sum : ((c' : ℤ) + (c : ℤ)) % (q : ℤ) = 0 := by
          have h1 : (c' + c) % q = 0 := by
            dsimp only [c']
            have hle : c % q ≤ q := le_of_lt (Nat.mod_lt c (by omega))
            calc ((q - c % q) % q + c) % q
                = ((q - c % q) % q % q + c % q) % q := Nat.add_mod _ _ _
              _ = ((q - c % q) % q + (c % q) % q) % q := by rw [Nat.mod_mod, Nat.mod_mod]
              _ = ((q - c % q) + c % q) % q := (Nat.add_mod _ _ _).symm
              _ = q % q := by rw [Nat.sub_add_cancel hle]
              _ = 0 := Nat.mod_self q
          exact_mod_cast h1
        have hq_dvd2 : (q : ℤ) ∣ (-p.2) - (c' : ℤ) * (p.1 : ℤ) := by
          have h1 : (-p.2) - (c' : ℤ) * (p.1 : ℤ) = -(p.2 - (c : ℤ) * (p.1 : ℤ)) - ((c' : ℤ) + (c : ℤ)) * (p.1 : ℤ) := by ring
          rw [h1]
          exact dvd_sub hq_dvd.neg_right (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hc'_sum) _)
        have hmodZ : ((-p.2) % (q : ℤ)) = ((c' : ℤ) * (p.1 : ℤ)) % (q : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hq_dvd2)
        have hmodN : (((-p.2).toNat % q : ℕ) : ℤ) = (((c' * p.1) % q : ℕ) : ℤ) := by
          rw [Int.natCast_emod, Int.natCast_emod, hcast, Nat.cast_mul]; exact hmodZ
        exact_mod_cast hmodN
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.1 hp1).2; have h2 := (Finset.mem_filter.1 hp2).2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (by omega)
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpProd, hodd, hmod⟩
        rcases Finset.mem_product.1 hpProd with ⟨h1, h2⟩
        rcases Finset.mem_Icc.1 h2 with ⟨ha, hb⟩
        have hp2_pos : 1 ≤ p.2 := le_trans (le_max_left _ _) ha
        have hceil_le : ⌈α⌉ ≤ -(p.2 : ℤ) := by
          have hle1 : (p.2 : ℤ) ≤ ⌊-α⌋ := by omega
          have hleR : (p.2 : ℝ) ≤ -α := (by exact_mod_cast hle1 : (p.2 : ℝ) ≤ (⌊-α⌋ : ℝ)).trans (Int.floor_le _)
          exact Int.ceil_le.2 (by push_cast; linarith)
        have hfl_ge : -(p.2 : ℤ) ≤ ⌊β⌋ := by
          have hge1 : ⌈-β⌉ ≤ (p.2 : ℤ) := by omega
          have hgeR : -β ≤ (p.2 : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hge1)
          exact Int.le_floor.2 (by push_cast; linarith)
        have hc'_sum : ((c' : ℤ) + (c : ℤ)) % (q : ℤ) = 0 := by
          have h1 : (c' + c) % q = 0 := by
            dsimp only [c']
            have hle : c % q ≤ q := le_of_lt (Nat.mod_lt c (by omega))
            calc ((q - c % q) % q + c) % q
                = ((q - c % q) % q % q + c % q) % q := Nat.add_mod _ _ _
              _ = ((q - c % q) % q + (c % q) % q) % q := by rw [Nat.mod_mod, Nat.mod_mod]
              _ = ((q - c % q) + c % q) % q := (Nat.add_mod _ _ _).symm
              _ = q % q := by rw [Nat.sub_add_cancel hle]
              _ = 0 := Nat.mod_self q
          exact_mod_cast h1
        have hmodZ : (-(p.2 : ℤ)) % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ) := by
          have h1 : (p.2 : ℤ) % (q : ℤ) = ((c' : ℤ) * (p.1 : ℤ)) % (q : ℤ) := by
            have : ((p.2 % q : ℕ) : ℤ) = (((c' * p.1) % q : ℕ) : ℤ) := by exact_mod_cast hmod
            simpa [Int.natCast_emod, Nat.cast_mul] using this
          have hd1 : (q : ℤ) ∣ (p.2 : ℤ) - (c' : ℤ) * (p.1 : ℤ) :=
            Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h1)
          have hd2 : (q : ℤ) ∣ (-(p.2 : ℤ)) - (c : ℤ) * (p.1 : ℤ) := by
            have heq : (-(p.2 : ℤ)) - (c : ℤ) * (p.1 : ℤ) =
                -((p.2 : ℤ) - (c' : ℤ) * (p.1 : ℤ)) - ((c' : ℤ) + (c : ℤ)) * (p.1 : ℤ) := by ring
            rw [heq]; exact dvd_sub hd1.neg_right (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hc'_sum) _)
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hd2)
        refine ⟨(p.1, -(p.2 : ℤ)), Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨hceil_le, hfl_ge⟩⟩, hodd, hmodZ⟩, by omega⟩, ?_⟩
        simp
      · intro p hp
        have hp2 := (Finset.mem_filter.1 hp).2
        have : p.2.natAbs = (-p.2).toNat := by omega
        rw [this]
  rw [hsplit_S]
  -- Combine hpos_rect for Spos and Sneg with pos_interval_len_approx!
  have hp1 := hpos_rect c A2p B2p hcop (le_max_left _ _) hB2p_le
  have hp2 := hpos_rect c' A2m B2m hc'_cop (le_max_left _ _) hB2m_le
  set Lp : ℝ := if A2p ≤ B2p then ((B2p - A2p : ℕ) : ℝ) else 0
  set Lm : ℝ := if A2m ≤ B2m then ((B2m - A2m : ℕ) : ℝ) else 0
  have hLp_app := pos_interval_len_approx α β hαβ
  have hLm_app := pos_interval_len_approx (-β) (-α) (by linarith)
  have hsum_max : (max 0 β - max 0 α) + (max 0 (-α) - max 0 (-β)) = β - α := by
    have h1 : ∀ x : ℝ, max 0 x - max 0 (-x) = x := fun x => by
      by_cases hx : 0 ≤ x
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    linarith [h1 β, h1 α]
  have hlen_err : |(Lp + Lm) - (β - α)| ≤ 6 := by
    rw [show (Lp + Lm) - (β - α) = (Lp - (max 0 β - max 0 α)) + (Lm - (max 0 (-α) - max 0 (-β))) by linarith [hsum_max]]
    exact (abs_add_le _ _).trans (by linarith)
  have hL1_le : ((B1 - A1 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : B1 - A1 ≤ Y)
  have hmain_diff : |(((B1 - A1 : ℕ) : ℝ) * Lp / (q.totient : ℝ) +
        ((B1 - A1 : ℕ) : ℝ) * Lm / (q.totient : ℝ)) -
      ((B1 - A1 : ℕ) : ℝ) * (β - α) / (q.totient : ℝ)| ≤
      6 * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ)) := by
    have heq : ((B1 - A1 : ℕ) : ℝ) * Lp / (q.totient : ℝ) +
        ((B1 - A1 : ℕ) : ℝ) * Lm / (q.totient : ℝ) -
        ((B1 - A1 : ℕ) : ℝ) * (β - α) / (q.totient : ℝ) =
        (((B1 - A1 : ℕ) : ℝ) / (q.totient : ℝ)) * ((Lp + Lm) - (β - α)) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : ((B1 - A1 : ℕ) : ℝ) / (q.totient : ℝ) * |(Lp + Lm) - (β - α)| ≤
        6 * ((Y : ℝ) / (q.totient : ℝ)) := by
      have := mul_le_mul (div_le_div_of_nonneg_right hL1_le hphi_pos.le) hlen_err (abs_nonneg _) (by positivity)
      linarith
    have h2 : (Y : ℝ) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
      rw [← hY32]
      have hlg2 : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by nlinarith
      nlinarith [mul_le_mul hsqrtY_ge1 hlg2 (by norm_num) (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hphi_pos.le) (by norm_num))
  have hp1' : |(∑ p ∈ Spos, vonMangoldt p.1 * vonMangoldt p.2) -
      ((B1 - A1 : ℕ) : ℝ) * Lp / (q.totient : ℝ)| ≤
      (3 * Cr + 4) * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
        (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
    dsimp only [Lp]; split_ifs with h <;> [simpa [h] using hp1; simpa [h] using hp1]
  have hp2' : |(∑ p ∈ Sneg, vonMangoldt p.1 * vonMangoldt p.2) -
      ((B1 - A1 : ℕ) : ℝ) * Lm / (q.totient : ℝ)| ≤
      (3 * Cr + 4) * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
        (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
    dsimp only [Lm]; split_ifs with h <;> [simpa [h] using hp2; simpa [h] using hp2]
  have htri : |(∑ p ∈ Spos, vonMangoldt p.1 * vonMangoldt p.2) +
        (∑ p ∈ Sneg, vonMangoldt p.1 * vonMangoldt p.2) -
        ((B1 - A1 : ℕ) : ℝ) * (β - α) / (q.totient : ℝ)| ≤
      |(∑ p ∈ Spos, vonMangoldt p.1 * vonMangoldt p.2) - ((B1 - A1 : ℕ) : ℝ) * Lp / (q.totient : ℝ)| +
      |(∑ p ∈ Sneg, vonMangoldt p.1 * vonMangoldt p.2) - ((B1 - A1 : ℕ) : ℝ) * Lm / (q.totient : ℝ)| +
      |(((B1 - A1 : ℕ) : ℝ) * Lp / (q.totient : ℝ) + ((B1 - A1 : ℕ) : ℝ) * Lm / (q.totient : ℝ)) -
        ((B1 - A1 : ℕ) : ℝ) * (β - α) / (q.totient : ℝ)| := by
    have heq : (∑ p ∈ Spos, vonMangoldt p.1 * vonMangoldt p.2) +
        (∑ p ∈ Sneg, vonMangoldt p.1 * vonMangoldt p.2) -
        ((B1 - A1 : ℕ) : ℝ) * (β - α) / (q.totient : ℝ) =
        ((∑ p ∈ Spos, vonMangoldt p.1 * vonMangoldt p.2) - ((B1 - A1 : ℕ) : ℝ) * Lp / (q.totient : ℝ)) +
        ((∑ p ∈ Sneg, vonMangoldt p.1 * vonMangoldt p.2) - ((B1 - A1 : ℕ) : ℝ) * Lm / (q.totient : ℝ)) +
        ((((B1 - A1 : ℕ) : ℝ) * Lp / (q.totient : ℝ) + ((B1 - A1 : ℕ) : ℝ) * Lm / (q.totient : ℝ)) -
          ((B1 - A1 : ℕ) : ℝ) * (β - α) / (q.totient : ℝ)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hnn1 : 0 ≤ (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) := by positivity
  have hnn2 : 0 ≤ (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 := by positivity
  nlinarith [hCr, hp1', hp2', hmain_diff, htri]

/-! ### Part 2: Quarter-Circle Riemann Sum Bounds & Ellipse Congruence Asymptotic -/

/-- Left and right Riemann sums of `√(R^2 - x^2)` on `[0, R]` (`K ≥ 1` equal strips) approximate `(π/4) R^2` within `3 R^2 / K`. -/
lemma riemann_sqrt_quarter_circle (R : ℝ) (hR : 0 ≤ R) (K : ℕ) (hK : 1 ≤ K) :
    |(∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - (((j : ℝ) * R / (K : ℝ))) ^ 2)) -
      (Real.pi / 4) * R ^ 2| ≤ 3 * R ^ 2 / (K : ℝ) ∧
    |(∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - ((((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) ^ 2)) -
      (Real.pi / 4) * R ^ 2| ≤ 2 * R ^ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hqc := sum_sqrt_quarter_circle (K ^ 2) (by nlinarith)
  rw [show Nat.sqrt (K ^ 2) = K by rw [sq, Nat.sqrt_eq]] at hqc
  have hright_eq : ∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - ((((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) ^ 2) =
      (R ^ 2 / ((K : ℝ) ^ 2)) * ∑ m ∈ Finset.Icc 1 K, Real.sqrt (((K ^ 2 : ℕ) : ℝ) - (m : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩
    · intro a _ b _ h; omega
    · intro m hm; rcases Finset.mem_Icc.1 hm with ⟨h1, h2⟩
      exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro j _
      have harg : R ^ 2 - ((((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) ^ 2 =
          (R / (K : ℝ)) ^ 2 * (((K ^ 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast; field_simp [hKpos.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hright : |(∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - ((((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) ^ 2)) -
      (Real.pi / 4) * R ^ 2| ≤ 2 * R ^ 2 / (K : ℝ) := by
    rw [hright_eq]
    have heq : (R ^ 2 / (K : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 K, Real.sqrt (((K ^ 2 : ℕ) : ℝ) - (m : ℝ) ^ 2) -
        (Real.pi / 4) * R ^ 2 =
        (R ^ 2 / (K : ℝ) ^ 2) * ((∑ m ∈ Finset.Icc 1 K, Real.sqrt (((K ^ 2 : ℕ) : ℝ) - (m : ℝ) ^ 2)) -
          (Real.pi / 4) * ((K ^ 2 : ℕ) : ℝ)) := by
      push_cast; field_simp [hKpos.ne']
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have hsqrtK : Real.sqrt (((K ^ 2 : ℕ) : ℝ)) = (K : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq hKpos.le]
    rw [hsqrtK] at hqc
    calc (R ^ 2 / (K : ℝ) ^ 2) * |(∑ m ∈ Finset.Icc 1 K, Real.sqrt (((K ^ 2 : ℕ) : ℝ) - (m : ℝ) ^ 2)) -
            (Real.pi / 4) * ((K ^ 2 : ℕ) : ℝ)|
        ≤ (R ^ 2 / (K : ℝ) ^ 2) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hqc (by positivity)
      _ = 2 * R ^ 2 / (K : ℝ) := by field_simp [hKpos.ne']
  have hdiff : (∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - (((j : ℝ) * R / (K : ℝ))) ^ 2)) -
      (∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - ((((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) ^ 2)) =
      R ^ 2 / (K : ℝ) := by
    set g : ℕ → ℝ := fun j => (R / (K : ℝ)) * Real.sqrt (R ^ 2 - (((j : ℝ) * R / (K : ℝ))) ^ 2)
    have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, (g j - g (j + 1)) = g 0 - g n := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [← Finset.sum_sub_distrib]
    change ∑ j ∈ Finset.range K, (g j - g (j + 1)) = R ^ 2 / (K : ℝ)
    rw [htel K]
    have hg0 : g 0 = R ^ 2 / (K : ℝ) := by
      dsimp only [g]; rw [Nat.cast_zero, zero_mul, zero_div, zero_pow (by norm_num), sub_zero, Real.sqrt_sq hR]; ring
    have hgK : g K = 0 := by
      dsimp only [g]; rw [mul_div_cancel_left₀ R hKpos.ne', sub_self, Real.sqrt_zero, mul_zero]
    rw [hg0, hgK, sub_zero]
  refine ⟨?_, hright⟩
  have hsplit : (∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - (((j : ℝ) * R / (K : ℝ))) ^ 2)) -
      (Real.pi / 4) * R ^ 2 =
      ((∑ j ∈ Finset.range K, (R / (K : ℝ)) * Real.sqrt (R ^ 2 - ((((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) ^ 2)) -
        (Real.pi / 4) * R ^ 2) + R ^ 2 / (K : ℝ) := by linarith
  rw [hsplit]
  have hrk_nn : 0 ≤ R ^ 2 / (K : ℝ) := by positivity
  exact (abs_add_le _ _).trans (by
    rw [abs_of_nonneg hrk_nn]
    linarith only [hright, show 2 * R ^ 2 / (K : ℝ) + R ^ 2 / (K : ℝ) = 3 * R ^ 2 / (K : ℝ) by ring])

set_option maxHeartbeats 1600000 in
/-- **GRH Ellipse Congruence Asymptotic (`F_2` per root `t`)**:
For odd-even Gaussian primes `z1, z2` with `Δ = u1 v2 - v1 u2 ≠ 0`, good `d` coprime to `N(z1), N(z2)`,
and any strip count `K ≥ 1`:
`∑_{w ∈ oddEvenBall M, w.im ≡ t w.re (mod d)} Λ(|Re(w z1)|) Λ(|Re(w z2)|)`
`= π M |Δ| / φ(2 |Δ| d) + O(M √(N1 N2) / (K φ(q)) + K Y^{3/2} (log 2qY)^2 / φ(q) + K Y (log 2qY)^4)`. -/
theorem pair_congruence_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ (M d t K : ℕ) (z1 z2 : GaussianInt),
      16 ≤ M → IsGoodModulus d → t < d → (t ^ 2 + 1) % d = 0 → 1 ≤ K →
      Nat.Prime (gnorm z1) → (2 : GaussianInt) ∣ z1 - 1 → 5 ≤ gnorm z1 →
      Nat.Prime (gnorm z2) → (2 : GaussianInt) ∣ z2 - 1 → 5 ≤ gnorm z2 →
      Nat.Coprime d (gnorm z1) → Nat.Coprime d (gnorm z2) →
      z1.re * z2.im - z1.im * z2.re ≠ 0 →
      let Δ : ℕ := (z1.re * z2.im - z1.im * z2.re).natAbs
      let q : ℕ := 2 * Δ * d
      let Y : ℕ := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
      |(∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0),
          vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) -
        Real.pi * (M : ℝ) * (Δ : ℝ) / (q.totient : ℝ)| ≤
        C * ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ)) +
            (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
            (K : ℝ) * (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
  obtain ⟨Cs, hCs, hsrect⟩ := grh_signed_rect_congruence_sum
  refine ⟨4 * Cs + 40, by positivity,
    fun M d t K z1 z2 hM hd ht htsq hK hz1_pr hz1_oe hz1_5 hz2_pr hz2_oe hz2_5 hcop1 hcop2 hΔ_ne => ?_⟩
  dsimp only
  set u1 : ℤ := z1.re; set v1 : ℤ := z1.im
  set u2 : ℤ := z2.re; set v2 : ℤ := z2.im
  set N1 : ℕ := gnorm z1; set N2 : ℕ := gnorm z2
  set ΔZ : ℤ := u1 * v2 - v1 * u2
  set Δ : ℕ := ΔZ.natAbs
  set q : ℕ := 2 * Δ * d
  set Y : ℕ := max 2 (max (Nat.sqrt (M * N1)) (Nat.sqrt (M * N2)))
  have hd1 : 1 ≤ d := hd.1
  have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.2 hΔ_ne
  have hq2 : 2 ≤ q := by dsimp only [q]; nlinarith [hΔ_pos, hd1]
  have h2q : 2 ∣ q := ⟨Δ * d, by dsimp only [q]; ring⟩
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by omega : 0 < N1)
  have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast (by omega : 0 < N2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hΔ_Rpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    have h8 : (4 : ℝ) ≤ 2 * (q : ℝ) * (Y : ℝ) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
      nlinarith
    exact h4.trans (Real.log_le_log (by norm_num) h8)
  have hY_le_Y32 : (Y : ℝ) ≤ (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hY_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ Y)
    have h32 : (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hY_pos.le (by norm_num)]; norm_num
    have hlg2 : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := one_le_pow₀ hlog_ge1
    have hprod : (1 : ℝ) ≤ Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h1 hlg2
    rw [← h32, mul_assoc]
    exact le_mul_of_one_le_right hY_pos.le hprod
  obtain ⟨c, hcop_c, hbij⟩ := pair_congruence_bijection M d t z1 z2 hd ht htsq
    hz1_pr hz1_oe hz1_5 hz2_pr hz2_oe hz2_5 hcop1 hcop2 hΔ_ne
  -- Quadratic form & vertical fiber formulas!
  set B : ℤ := u1 * u2 + v1 * v2
  have hN1_eq : (N1 : ℤ) = u1 ^ 2 + v1 ^ 2 := gnorm_eq_int z1
  have hN2_eq : (N2 : ℤ) = u2 ^ 2 + v2 ^ 2 := gnorm_eq_int z2
  have hlag : (N1 : ℝ) * (N2 : ℝ) - (B : ℝ) ^ 2 = (Δ : ℝ) ^ 2 := by
    have hZ : (N1 : ℤ) * (N2 : ℤ) - B ^ 2 = ΔZ ^ 2 := by
      rw [hN1_eq, hN2_eq]; dsimp only [B, ΔZ]; ring
    have hR : (N1 : ℝ) * (N2 : ℝ) - (B : ℝ) ^ 2 = (ΔZ : ℝ) ^ 2 := by exact_mod_cast hZ
    have hΔsq : (Δ : ℝ) ^ 2 = (ΔZ : ℝ) ^ 2 := by
      have : (Δ : ℤ) ^ 2 = ΔZ ^ 2 := Int.natAbs_sq ΔZ
      exact_mod_cast this
    linarith
  have hB_le : |(B : ℝ)| ≤ Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (Δ : ℝ)]
  have hΔ_le : (Δ : ℝ) ≤ Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) := by
    rw [← sq_le_sq₀ hΔ_Rpos.le (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (B : ℝ)]
  set X1 : ℝ := Real.sqrt ((M : ℝ) * (N1 : ℝ))
  set X2 : ℝ := Real.sqrt ((M : ℝ) * (N2 : ℝ))
  have hX1_nn : 0 ≤ X1 := Real.sqrt_nonneg _
  have hX2_nn : 0 ≤ X2 := Real.sqrt_nonneg _
  have hX1_sq : X1 ^ 2 = (M : ℝ) * (N1 : ℝ) := Real.sq_sqrt (by positivity)
  have hX2_sq : X2 ^ 2 = (M : ℝ) * (N2 : ℝ) := Real.sq_sqrt (by positivity)
  have hL1_le_Y : Nat.sqrt (M * N1) ≤ Y := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL2_le_Y : Nat.sqrt (M * N2) ≤ Y := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Exact ellipse inequality in real coordinates:
  -- Q(x, y) ≤ M * Δ^2 ↔ |x| ≤ X1 ∧ (B*x - Δ*√(X1^2 - x^2))/N1 ≤ y ≤ (B*x + Δ*√(X1^2 - x^2))/N1
  have hell_eq : ∀ x y : ℝ,
      (N1 : ℝ) * ((v2 * x - v1 * y) ^ 2 + (u2 * x - u1 * y) ^ 2) =
        ((N1 : ℝ) * y - (B : ℝ) * x) ^ 2 + (Δ : ℝ) ^ 2 * x ^ 2 := by
    intro x y
    have hN1R : (N1 : ℝ) = (u1 : ℝ) ^ 2 + (v1 : ℝ) ^ 2 := by exact_mod_cast hN1_eq
    have hN2R : (N2 : ℝ) = (u2 : ℝ) ^ 2 + (v2 : ℝ) ^ 2 := by exact_mod_cast hN2_eq
    have hBR : (B : ℝ) = (u1 : ℝ) * (u2 : ℝ) + (v1 : ℝ) * (v2 : ℝ) := by dsimp only [B]; push_cast; ring
    have hΔR : (Δ : ℝ) ^ 2 = ((u1 : ℝ) * (v2 : ℝ) - (v1 : ℝ) * (u2 : ℝ)) ^ 2 := by
      have : (Δ : ℤ) ^ 2 = ΔZ ^ 2 := Int.natAbs_sq ΔZ
      have : (Δ : ℝ) ^ 2 = (ΔZ : ℝ) ^ 2 := by exact_mod_cast this
      rw [this]; dsimp only [ΔZ]; push_cast; ring
    rw [hΔR]
    calc (N1 : ℝ) * ((v2 * x - v1 * y) ^ 2 + (u2 * x - u1 * y) ^ 2)
        = ((u1 : ℝ) ^ 2 + (v1 : ℝ) ^ 2) * ((v2 * x - v1 * y) ^ 2 + (u2 * x - u1 * y) ^ 2) := by rw [hN1R]
      _ = (((u1 : ℝ) ^ 2 + (v1 : ℝ) ^ 2) * y - ((u1 : ℝ) * (u2 : ℝ) + (v1 : ℝ) * (v2 : ℝ)) * x) ^ 2 +
          ((u1 : ℝ) * (v2 : ℝ) - (v1 : ℝ) * (u2 : ℝ)) ^ 2 * x ^ 2 := by ring
      _ = ((N1 : ℝ) * y - (B : ℝ) * x) ^ 2 + ((u1 : ℝ) * (v2 : ℝ) - (v1 : ℝ) * (u2 : ℝ)) ^ 2 * x ^ 2 := by
          rw [← hN1R, ← hBR]
  have hell_eq2 : ∀ x y : ℝ,
      (N2 : ℝ) * ((v2 * x - v1 * y) ^ 2 + (u2 * x - u1 * y) ^ 2) =
        ((N2 : ℝ) * x - (B : ℝ) * y) ^ 2 + (Δ : ℝ) ^ 2 * y ^ 2 := by
    intro x y
    have hN1R : (N1 : ℝ) = (u1 : ℝ) ^ 2 + (v1 : ℝ) ^ 2 := by exact_mod_cast hN1_eq
    have hN2R : (N2 : ℝ) = (u2 : ℝ) ^ 2 + (v2 : ℝ) ^ 2 := by exact_mod_cast hN2_eq
    have hBR : (B : ℝ) = (u1 : ℝ) * (u2 : ℝ) + (v1 : ℝ) * (v2 : ℝ) := by dsimp only [B]; push_cast; ring
    have hΔR : (Δ : ℝ) ^ 2 = ((u1 : ℝ) * (v2 : ℝ) - (v1 : ℝ) * (u2 : ℝ)) ^ 2 := by
      have : (Δ : ℤ) ^ 2 = ΔZ ^ 2 := Int.natAbs_sq ΔZ
      have : (Δ : ℝ) ^ 2 = (ΔZ : ℝ) ^ 2 := by exact_mod_cast this
      rw [this]; dsimp only [ΔZ]; push_cast; ring
    rw [hΔR]
    calc (N2 : ℝ) * ((v2 * x - v1 * y) ^ 2 + (u2 * x - u1 * y) ^ 2)
        = ((u2 : ℝ) ^ 2 + (v2 : ℝ) ^ 2) * ((v2 * x - v1 * y) ^ 2 + (u2 * x - u1 * y) ^ 2) := by rw [hN2R]
      _ = (((u2 : ℝ) ^ 2 + (v2 : ℝ) ^ 2) * x - ((u1 : ℝ) * (u2 : ℝ) + (v1 : ℝ) * (v2 : ℝ)) * y) ^ 2 +
          ((u1 : ℝ) * (v2 : ℝ) - (v1 : ℝ) * (u2 : ℝ)) ^ 2 * y ^ 2 := by ring
      _ = ((N2 : ℝ) * x - (B : ℝ) * y) ^ 2 + ((u1 : ℝ) * (v2 : ℝ) - (v1 : ℝ) * (u2 : ℝ)) ^ 2 * y ^ 2 := by
          rw [← hN2R, ← hBR]
  -- Identify W-sum as 2 * (half-ellipse sum over k1 ∈ [1, Nat.sqrt (M*N1)], l2 ∈ [-Y, Y])!
  set W := (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0)
  set L1 : ℕ := Nat.sqrt (M * N1)
  have hL1_le_X1 : (L1 : ℝ) ≤ X1 := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]; exact_mod_cast Nat.sqrt_le (M * N1)
  set Ehalf := (Finset.Icc 1 L1 ×ˢ Finset.Icc (-(Y : ℤ)) (Y : ℤ)).filter
    (fun p : ℕ × ℤ => (v2 * (p.1 : ℤ) - v1 * p.2) ^ 2 + (u2 * (p.1 : ℤ) - u1 * p.2) ^ 2 ≤ (M : ℤ) * ΔZ ^ 2 ∧
      p.1 % 2 = 1 ∧ p.2 % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ))
  have hW_eq_two_half : ∑ w ∈ W, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs =
      2 * ∑ p ∈ Ehalf, vonMangoldt p.1 * vonMangoldt p.2.natAbs := by
    set Wp := W.filter (fun w => 0 < (w * z1).re)
    set Wm := W.filter (fun w => (w * z1).re < 0)
    have hsplit_W : W = Wp ∪ Wm := by
      ext w; simp only [Wp, Wm, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        have h := (hbij (w * z1).re (w * z2).re).1 ⟨w, hw, rfl, rfl⟩
        have hne : (w * z1).re ≠ 0 := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨hw, hlt⟩
        · left; exact ⟨hw, hgt⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisj_W : Disjoint Wp Wm := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have hneg_symm : ∑ w ∈ Wm, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs =
        ∑ w ∈ Wp, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs := by
      refine Finset.sum_bij (fun w _ => -w) ?_ ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hwW, hlt⟩
        rcases Finset.mem_filter.1 hwW with ⟨hwB, hwt⟩
        rcases Finset.mem_filter.1 hwB with ⟨hwBall, hwoe⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [mem_gBall]; have h1 := mem_gBall.1 hwBall
          have hgn : gnorm (-w) = gnorm w := by
            have hZ : (gnorm (-w) : ℤ) = (gnorm w : ℤ) := by
              rw [gnorm_eq_int, gnorm_eq_int]; change (-w.re) ^ 2 + (-w.im) ^ 2 = _; ring
            exact_mod_cast hZ
          rwa [hgn]
        · rw [two_dvd_sub_one_iff] at hwoe ⊢
          change (-w.re) % 2 = 1 ∧ (-w.im) % 2 = 0; omega
        · change ((-w.im) - (t : ℤ) * (-w.re)) % (d : ℤ) = 0
          have hdvd : (d : ℤ) ∣ w.im - (t : ℤ) * w.re := Int.dvd_of_emod_eq_zero hwt
          rw [show (-w.im) - (t : ℤ) * (-w.re) = -(w.im - (t : ℤ) * w.re) by ring]
          exact Int.emod_eq_zero_of_dvd hdvd.neg_right
        · have : ((-w) * z1).re = -(w * z1).re := by rw [neg_mul]; rfl
          omega
      · intro w1 _ w2 _ h; exact neg_inj.1 h
      · intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hwW, hgt⟩
        rcases Finset.mem_filter.1 hwW with ⟨hwB, hwt⟩
        rcases Finset.mem_filter.1 hwB with ⟨hwBall, hwoe⟩
        refine ⟨-w, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, neg_neg w⟩
        · rw [mem_gBall]; have h1 := mem_gBall.1 hwBall
          have hgn : gnorm (-w) = gnorm w := by
            have hZ : (gnorm (-w) : ℤ) = (gnorm w : ℤ) := by
              rw [gnorm_eq_int, gnorm_eq_int]; change (-w.re) ^ 2 + (-w.im) ^ 2 = _; ring
            exact_mod_cast hZ
          rwa [hgn]
        · rw [two_dvd_sub_one_iff] at hwoe ⊢
          change (-w.re) % 2 = 1 ∧ (-w.im) % 2 = 0; omega
        · change ((-w.im) - (t : ℤ) * (-w.re)) % (d : ℤ) = 0
          have hdvd : (d : ℤ) ∣ w.im - (t : ℤ) * w.re := Int.dvd_of_emod_eq_zero hwt
          rw [show (-w.im) - (t : ℤ) * (-w.re) = -(w.im - (t : ℤ) * w.re) by ring]
          exact Int.emod_eq_zero_of_dvd hdvd.neg_right
        · have : ((-w) * z1).re = -(w * z1).re := by rw [neg_mul]; rfl
          omega
      · intro w _
        have h1 : ((-w) * z1).re = -(w * z1).re := by rw [neg_mul]; rfl
        have h2 : ((-w) * z2).re = -(w * z2).re := by rw [neg_mul]; rfl
        rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg]
    have hWp_eq : ∑ w ∈ Wp, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs =
        ∑ p ∈ Ehalf, vonMangoldt p.1 * vonMangoldt p.2.natAbs := by
      refine Finset.sum_bij (fun w _ => ((w * z1).re.toNat, (w * z2).re)) ?_ ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hwW, hgt⟩
        have h := (hbij (w * z1).re (w * z2).re).1 ⟨w, hwW, rfl, rfl⟩
        have hcast : (((w * z1).re.toNat : ℕ) : ℤ) = (w * z1).re := Int.toNat_of_nonneg (by omega)
        have hle1 : (w * z1).re.toNat ≤ L1 := by
          have hR : (Δ : ℝ) ^ 2 * ((w * z1).re : ℝ) ^ 2 ≤ (N1 : ℝ) * ((M : ℝ) * (Δ : ℝ) ^ 2) := by
            have hqR : ((v2 * (w * z1).re - v1 * (w * z2).re : ℤ) : ℝ) ^ 2 +
                ((u2 * (w * z1).re - u1 * (w * z2).re : ℤ) : ℝ) ^ 2 ≤ (M : ℝ) * (Δ : ℝ) ^ 2 := by
              have hΔsq : (Δ : ℤ) ^ 2 = ΔZ ^ 2 := Int.natAbs_sq ΔZ
              have h1 := h.1; rw [← hΔsq] at h1
              exact_mod_cast h1
            have h2 := hell_eq ((w * z1).re : ℝ) ((w * z2).re : ℝ)
            push_cast at hqR
            nlinarith [sq_nonneg ((N1 : ℝ) * ((w * z2).re : ℝ) - (B : ℝ) * ((w * z1).re : ℝ)), hN1_pos]
          have hsqR : ((w * z1).re : ℝ) ^ 2 ≤ (M : ℝ) * (N1 : ℝ) := by
            have hΔ2 : (0 : ℝ) < (Δ : ℝ) ^ 2 := sq_pos_of_pos hΔ_Rpos
            nlinarith
          have hsqN : (w * z1).re.toNat * (w * z1).re.toNat ≤ M * N1 := by
            have h1 : (((w * z1).re.toNat : ℕ) : ℝ) ^ 2 ≤ ((M * N1 : ℕ) : ℝ) := by
              rw [show (((w * z1).re.toNat : ℕ) : ℝ) = ((w * z1).re : ℝ) by exact_mod_cast hcast]
              simpa [Nat.cast_mul] using hsqR
            have h2 : (w * z1).re.toNat ^ 2 ≤ M * N1 := by exact_mod_cast h1
            rwa [sq] at h2
          exact Nat.le_sqrt.2 hsqN
        have hle2 : -(Y : ℤ) ≤ (w * z2).re ∧ (w * z2).re ≤ (Y : ℤ) := by
          have hR : (Δ : ℝ) ^ 2 * ((w * z2).re : ℝ) ^ 2 ≤ (N2 : ℝ) * ((M : ℝ) * (Δ : ℝ) ^ 2) := by
            have hqR : ((v2 * (w * z1).re - v1 * (w * z2).re : ℤ) : ℝ) ^ 2 +
                ((u2 * (w * z1).re - u1 * (w * z2).re : ℤ) : ℝ) ^ 2 ≤ (M : ℝ) * (Δ : ℝ) ^ 2 := by
              have hΔsq : (Δ : ℤ) ^ 2 = ΔZ ^ 2 := Int.natAbs_sq ΔZ
              have h1 := h.1; rw [← hΔsq] at h1; exact_mod_cast h1
            have h2 := hell_eq2 ((w * z1).re : ℝ) ((w * z2).re : ℝ)
            push_cast at hqR
            nlinarith [sq_nonneg ((N2 : ℝ) * ((w * z1).re : ℝ) - (B : ℝ) * ((w * z2).re : ℝ)), hN2_pos]
          have hsqR : ((w * z2).re : ℝ) ^ 2 ≤ (M : ℝ) * (N2 : ℝ) := by
            have hΔ2 : (0 : ℝ) < (Δ : ℝ) ^ 2 := sq_pos_of_pos hΔ_Rpos
            nlinarith
          have habs : (w * z2).re.natAbs ≤ Nat.sqrt (M * N2) := by
            have h1 : ((w * z2).re.natAbs : ℝ) ^ 2 ≤ ((M * N2 : ℕ) : ℝ) := by
              have hsq_eq : ((w * z2).re.natAbs : ℝ) ^ 2 = ((w * z2).re : ℝ) ^ 2 := by
                rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
              rw [hsq_eq]; simpa [Nat.cast_mul] using hsqR
            have h2 : (w * z2).re.natAbs ^ 2 ≤ M * N2 := by exact_mod_cast h1
            exact Nat.le_sqrt.2 (by rwa [← sq])
          have hleY : (w * z2).re.natAbs ≤ Y := habs.trans hL2_le_Y
          omega
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, hle1⟩,
          Finset.mem_Icc.2 hle2⟩, ?_, ?_, ?_⟩
        · rw [hcast]; exact h.1
        · omega
        · rw [hcast]; exact h.2.2
      · intro w1 hw1 w2 hw2 heq
        have hg1 := (Finset.mem_filter.1 hw1).2; have hg2 := (Finset.mem_filter.1 hw2).2
        simp only [Prod.mk.injEq] at heq
        have hre1 : (w1 * z1).re = (w2 * z1).re := by omega
        have hre2 : (w1 * z2).re = (w2 * z2).re := heq.2
        rw [gmul_re, gmul_re] at hre1 hre2
        have hda : ΔZ * w1.re = ΔZ * w2.re := by dsimp only [ΔZ, u1, v1, u2, v2]; linear_combination v2 * hre1 - v1 * hre2
        have hdb : ΔZ * w1.im = ΔZ * w2.im := by dsimp only [ΔZ, u1, v1, u2, v2]; linear_combination u2 * hre1 - u1 * hre2
        ext
        · exact Int.eq_of_mul_eq_mul_left hΔ_ne hda
        · exact Int.eq_of_mul_eq_mul_left hΔ_ne hdb
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpProd, hell, hodd, hmod⟩
        rcases Finset.mem_product.1 hpProd with ⟨hp1, _⟩
        rcases Finset.mem_Icc.1 hp1 with ⟨h1, _⟩
        obtain ⟨w, hwW, hre1, hre2⟩ := (hbij (p.1 : ℤ) p.2).2 ⟨hell, by omega, hmod⟩
        refine ⟨w, Finset.mem_filter.2 ⟨hwW, by omega⟩, ?_⟩
        simp [hre1, hre2]
      · intro w hw
        have hgt := (Finset.mem_filter.1 hw).2
        have : (w * z1).re.natAbs = (w * z1).re.toNat := by omega
        rw [this]
    rw [hsplit_W, Finset.sum_union hdisj_W, hneg_symm, hWp_eq]; ring
  -- Slice Ehalf into K vertical strips x_j = j * X1 / K (j = 0, ..., K-1)!
  set xpt : ℕ → ℝ := fun j => (j : ℝ) * X1 / (K : ℝ)
  set A1j : ℕ → ℕ := fun j => ⌊xpt j⌋₊ + 1
  set B1j : ℕ → ℕ := fun j => ⌊xpt (j + 1)⌋₊
  have hxpt_mono : ∀ j : ℕ, xpt j ≤ xpt (j + 1) := fun j => by
    dsimp only [xpt]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by push_cast; linarith) hX1_nn) hK_pos.le
  have hxpt_0 : xpt 0 = 0 := by simp [xpt]
  have hxpt_K : xpt K = X1 := by dsimp only [xpt]; rw [mul_div_cancel_left₀ X1 hK_pos.ne']
  have hfloor_X1 : ⌊X1⌋₊ = L1 := by
    apply le_antisymm
    · rw [Nat.le_sqrt, ← sq]
      have h1 : (⌊X1⌋₊ : ℝ) ≤ X1 := Nat.floor_le hX1_nn
      have h2 : (⌊X1⌋₊ : ℝ) ^ 2 ≤ ((M * N1 : ℕ) : ℝ) := by
        calc (⌊X1⌋₊ : ℝ) ^ 2 ≤ X1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = ((M * N1 : ℕ) : ℝ) := by rw [hX1_sq, Nat.cast_mul]
      exact_mod_cast h2
    · exact Nat.le_floor hL1_le_X1
  -- Exact partition of Icc 1 L1 into strips j ∈ range K!
  have hpart_Icc : Finset.Icc 1 L1 = (Finset.range K).biUnion (fun j => Finset.Icc (A1j j) (B1j j)) := by
    have hind : ∀ n : ℕ, 1 ≤ n →
        Finset.Icc 1 (⌊xpt n⌋₊) = (Finset.range n).biUnion (fun j => Finset.Icc (A1j j) (B1j j)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        simp [A1j, B1j, hxpt_0]
      | succ m hm ih =>
        rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
        have hle : ⌊xpt m⌋₊ ≤ ⌊xpt (m + 1)⌋₊ := Nat.floor_mono (hxpt_mono m)
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, A1j, B1j]; omega
    rw [← hfloor_X1, ← hxpt_K]; exact hind K hK
  have hdisj_strips : ∀ j1 ∈ Finset.range K, ∀ j2 ∈ Finset.range K, j1 ≠ j2 →
      Disjoint (Finset.Icc (A1j j1) (B1j j1)) (Finset.Icc (A1j j2) (B1j j2)) := by
    intro j1 _ j2 _ hne
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rcases Finset.mem_Icc.1 hk1 with ⟨ha1, hb1⟩
    rcases Finset.mem_Icc.1 hk2 with ⟨ha2, hb2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ⌊xpt (j1 + 1)⌋₊ ≤ ⌊xpt j2⌋₊ := Nat.floor_mono (by
        dsimp only [xpt]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j1 + 1 ≤ j2)) hX1_nn) hK_pos.le)
      dsimp only [A1j, B1j] at hb1 ha2; omega
    · have hle : ⌊xpt (j2 + 1)⌋₊ ≤ ⌊xpt j1⌋₊ := Nat.floor_mono (by
        dsimp only [xpt]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j2 + 1 ≤ j1)) hX1_nn) hK_pos.le)
      dsimp only [A1j, B1j] at hb2 ha1; omega
  -- Define outer and inner y-bounds on strip j (clamped to [-Y, Y]!)
  set bmin : ℕ → ℝ := fun j => min ((B : ℝ) * xpt j) ((B : ℝ) * xpt (j + 1))
  set bmax : ℕ → ℝ := fun j => max ((B : ℝ) * xpt j) ((B : ℝ) * xpt (j + 1))
  set rhi : ℕ → ℝ := fun j => (Δ : ℝ) * Real.sqrt (X1 ^ 2 - (xpt j) ^ 2)
  set rlo : ℕ → ℝ := fun j => (Δ : ℝ) * Real.sqrt (X1 ^ 2 - (xpt (j + 1)) ^ 2)
  set αout : ℕ → ℝ := fun j => max (-(Y : ℝ)) ((bmin j - rhi j) / (N1 : ℝ))
  set βout : ℕ → ℝ := fun j => min (Y : ℝ) ((bmax j + rhi j) / (N1 : ℝ))
  set αin : ℕ → ℝ := fun j => max (-(Y : ℝ)) ((bmax j - rlo j) / (N1 : ℝ))
  set βin : ℕ → ℝ := fun j => min (Y : ℝ) ((bmin j + rlo j) / (N1 : ℝ))
  -- For every j < K, the exact strip sum S_j is sandwiched between the inner and outer rectangle sums!
  set Sstrip : ℕ → ℝ := fun j => ∑ p ∈ Ehalf.filter (fun p => p.1 ∈ Finset.Icc (A1j j) (B1j j)),
    vonMangoldt p.1 * vonMangoldt p.2.natAbs
  have hEhalf_sum : ∑ p ∈ Ehalf, vonMangoldt p.1 * vonMangoldt p.2.natAbs = ∑ j ∈ Finset.range K, Sstrip j := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hp
        have hp1 : p.1 ∈ Finset.Icc 1 L1 := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
        rw [hpart_Icc] at hp1
        rcases Finset.mem_biUnion.1 hp1 with ⟨j, hj, hk⟩
        exact ⟨j, hj, hp, hk⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro j1 hj1 j2 hj2 hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact Finset.disjoint_left.1 (hdisj_strips j1 hj1 j2 hj2 hne)
        (Finset.mem_filter.1 hp1).2 (Finset.mem_filter.1 hp2).2
  -- Key per-strip bounds: Sstrip j ≤ Main_out j + Err_j AND Main_in j - Err_j ≤ Sstrip j!
  set E1 : ℝ := Cs * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
    (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4)
  have hE1_nn : 0 ≤ E1 := by positivity
  have hX1_le_Y1 : X1 ≤ (Y : ℝ) + 1 := by
    have h1 : X1 < (L1 : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hlt : M * N1 < (L1 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (M * N1)
      exact_mod_cast hlt
    have h2 : (L1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hL1_le_Y
    linarith
  have hX2_le_Y1 : X2 ≤ (Y : ℝ) + 1 := by
    have h1 : X2 < (Nat.sqrt (M * N2) : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hlt : M * N2 < (Nat.sqrt (M * N2) + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (M * N2)
      exact_mod_cast hlt
    have h2 : (Nat.sqrt (M * N2) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hL2_le_Y
    linarith
  have hstrip_bounds : ∀ j ∈ Finset.range K,
      Sstrip j ≤ ((X1 / (K : ℝ)) * ((bmax j - bmin j + 2 * rhi j) / (N1 : ℝ))) / (q.totient : ℝ) +
        (E1 + 10 * (Y : ℝ) / (q.totient : ℝ)) ∧
      ((X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ))) / (q.totient : ℝ) -
        (E1 + 10 * (Y : ℝ) / (q.totient : ℝ)) ≤ Sstrip j := by
    intro j hj
    have hj_lt : j < K := Finset.mem_range.1 hj
    have hxj_le : xpt j ≤ X1 := by
      dsimp only [xpt]; have : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt.le
      rw [div_le_iff₀ hK_pos]; nlinarith [hX1_nn]
    have hxj1_le : xpt (j + 1) ≤ X1 := by
      dsimp only [xpt]; have : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt
      rw [div_le_iff₀ hK_pos]; nlinarith [hX1_nn]
    have hxj_nn : 0 ≤ xpt j := by dsimp only [xpt]; positivity
    have hxj1_nn : 0 ≤ xpt (j + 1) := by dsimp only [xpt]; positivity
    have hB1_le_Y : B1j j ≤ Y := (by rw [← hfloor_X1]; exact Nat.floor_mono hxj1_le : B1j j ≤ L1).trans hL1_le_Y
    have hA1_pos : 1 ≤ A1j j := by dsimp only [A1j]; omega
    have hdiff_xpt : xpt (j + 1) - xpt j = X1 / (K : ℝ) := by dsimp only [xpt]; push_cast; ring
    have hlen_x_hi : (if A1j j ≤ B1j j then ((B1j j - A1j j : ℕ) : ℝ) else 0) ≤ X1 / (K : ℝ) + 2 := by
      split_ifs with hle
      · rw [Nat.cast_sub hle]
        have h1 : (B1j j : ℝ) ≤ xpt (j + 1) := Nat.floor_le hxj1_nn
        have h2 : xpt j < (A1j j : ℝ) := by dsimp only [A1j]; push_cast; exact Nat.lt_floor_add_one _
        linarith
      · positivity
    have hlen_x_lo : X1 / (K : ℝ) - 2 ≤ (if A1j j ≤ B1j j then ((B1j j - A1j j : ℕ) : ℝ) else 0) := by
      split_ifs with hle
      · rw [Nat.cast_sub hle]
        have h1 : xpt (j + 1) - 1 < (B1j j : ℝ) := by dsimp only [B1j]; linarith [Nat.lt_floor_add_one (xpt (j + 1))]
        have h2 : (A1j j : ℝ) ≤ xpt j + 1 := by dsimp only [A1j]; push_cast; linarith [Nat.floor_le hxj_nn]
        linarith
      · push Not at hle
        have h1 : xpt (j + 1) - 1 < (B1j j : ℝ) := by dsimp only [B1j]; linarith [Nat.lt_floor_add_one (xpt (j + 1))]
        have h2 : (A1j j : ℝ) ≤ xpt j + 1 := by dsimp only [A1j]; push_cast; linarith [Nat.floor_le hxj_nn]
        have h3 : (B1j j : ℝ) ≤ (A1j j : ℝ) := by exact_mod_cast hle.le
        linarith
    have hxy_range : ∀ k : ℕ, k ∈ Finset.Icc (A1j j) (B1j j) →
        xpt j ≤ (k : ℝ) ∧ (k : ℝ) ≤ xpt (j + 1) := by
      intro k hk; rcases Finset.mem_Icc.1 hk with ⟨hka, hkb⟩
      have h1 : xpt j < (A1j j : ℝ) := by dsimp only [A1j]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (B1j j : ℝ) ≤ xpt (j + 1) := Nat.floor_le hxj1_nn
      exact ⟨by linarith [show (A1j j : ℝ) ≤ (k : ℝ) by exact_mod_cast hka],
             by linarith [show (k : ℝ) ≤ (B1j j : ℝ) by exact_mod_cast hkb]⟩
    have hBx_bounds : ∀ x : ℝ, xpt j ≤ x → x ≤ xpt (j + 1) → bmin j ≤ (B : ℝ) * x ∧ (B : ℝ) * x ≤ bmax j := by
      intro x hx1 hx2
      by_cases hB0 : (0 : ℝ) ≤ (B : ℝ)
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx1 hB0),
               (mul_le_mul_of_nonneg_left hx2 hB0).trans (le_max_right _ _)⟩
      · push Not at hB0
        exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx2 hB0.le),
               (mul_le_mul_of_nonpos_left hx1 hB0.le).trans (le_max_left _ _)⟩
    have hr_bounds : ∀ x : ℝ, xpt j ≤ x → x ≤ xpt (j + 1) →
        rlo j ≤ (Δ : ℝ) * Real.sqrt (X1 ^ 2 - x ^ 2) ∧ (Δ : ℝ) * Real.sqrt (X1 ^ 2 - x ^ 2) ≤ rhi j := by
      intro x hx1 hx2
      have h1 : (xpt j) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxj_nn hx1 2
      have h2 : x ^ 2 ≤ (xpt (j + 1)) ^ 2 := pow_le_pow_left₀ (hxj_nn.trans hx1) hx2 2
      exact ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hΔ_Rpos.le,
             mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hΔ_Rpos.le⟩
    have hell_y_iff : ∀ (k : ℕ) (l2 : ℤ), k ∈ Finset.Icc (A1j j) (B1j j) →
        ((v2 * (k : ℤ) - v1 * l2) ^ 2 + (u2 * (k : ℤ) - u1 * l2) ^ 2 ≤ (M : ℤ) * ΔZ ^ 2 ↔
          ((B : ℝ) * (k : ℝ) - (Δ : ℝ) * Real.sqrt (X1 ^ 2 - (k : ℝ) ^ 2)) / (N1 : ℝ) ≤ (l2 : ℝ) ∧
          (l2 : ℝ) ≤ ((B : ℝ) * (k : ℝ) + (Δ : ℝ) * Real.sqrt (X1 ^ 2 - (k : ℝ) ^ 2)) / (N1 : ℝ)) := by
      intro k l2 hk
      have hkr := hxy_range k hk
      have hsq_nn : 0 ≤ X1 ^ 2 - (k : ℝ) ^ 2 := by
        have : (k : ℝ) ^ 2 ≤ X1 ^ 2 := pow_le_pow_left₀ (by positivity) (hkr.2.trans hxj1_le) 2
        linarith
      have hΔsqZ : (Δ : ℤ) ^ 2 = ΔZ ^ 2 := Int.natAbs_sq ΔZ
      have h1 : ((v2 * (k : ℤ) - v1 * l2) ^ 2 + (u2 * (k : ℤ) - u1 * l2) ^ 2 ≤ (M : ℤ) * ΔZ ^ 2) ↔
          ((N1 : ℝ) * (l2 : ℝ) - (B : ℝ) * (k : ℝ)) ^ 2 ≤ ((Δ : ℝ) * Real.sqrt (X1 ^ 2 - (k : ℝ) ^ 2)) ^ 2 := by
        have hcast : ((v2 * (k : ℤ) - v1 * l2) ^ 2 + (u2 * (k : ℤ) - u1 * l2) ^ 2 ≤ (M : ℤ) * ΔZ ^ 2) ↔
            ((v2 : ℝ) * (k : ℝ) - (v1 : ℝ) * (l2 : ℝ)) ^ 2 + ((u2 : ℝ) * (k : ℝ) - (u1 : ℝ) * (l2 : ℝ)) ^ 2 ≤
              (M : ℝ) * (Δ : ℝ) ^ 2 := by
          rw [← hΔsqZ]; constructor <;> intro h <;> exact_mod_cast h
        rw [hcast, ← mul_le_mul_iff_of_pos_left hN1_pos, hell_eq (k : ℝ) (l2 : ℝ), mul_pow, Real.sq_sqrt hsq_nn, hX1_sq]
        constructor <;> intro h <;> linarith
      rw [h1, sq_le_sq, abs_of_nonneg (show 0 ≤ (Δ : ℝ) * Real.sqrt (X1 ^ 2 - (k : ℝ) ^ 2) by positivity),
        abs_le, div_le_iff₀ hN1_pos, le_div_iff₀ hN1_pos]
      constructor <;> (rintro ⟨ha, hb⟩; constructor <;> linarith only [ha, hb])
    -- Bound y_±(xpt (j+1)) by ±X2 so clamping to [-Y, Y] loses ≤ 1 at each end!
    have hy_in_X2 : ∀ x : ℝ, 0 ≤ x → x ≤ X1 →
        |(B : ℝ) * x| + (Δ : ℝ) * Real.sqrt (X1 ^ 2 - x ^ 2) ≤ (N1 : ℝ) * X2 := by
      intro x hx0 hx1
      have hsq_nn : 0 ≤ X1 ^ 2 - x ^ 2 := by
        have : x ^ 2 ≤ X1 ^ 2 := pow_le_pow_left₀ hx0 hx1 2; linarith
      have hcs : (|(B : ℝ) * x| + (Δ : ℝ) * Real.sqrt (X1 ^ 2 - x ^ 2)) ^ 2 ≤ ((N1 : ℝ) * X2) ^ 2 := by
        have h1 : (|(B : ℝ) * x| + (Δ : ℝ) * Real.sqrt (X1 ^ 2 - x ^ 2)) ^ 2 ≤
            ((B : ℝ) ^ 2 + (Δ : ℝ) ^ 2) * (x ^ 2 + (X1 ^ 2 - x ^ 2)) := by
          have h2 : 0 ≤ (|(B : ℝ)| * Real.sqrt (X1 ^ 2 - x ^ 2) - (Δ : ℝ) * x) ^ 2 := sq_nonneg _
          have habs : |(B : ℝ) * x| = |(B : ℝ)| * x := by rw [abs_mul, abs_of_nonneg hx0]
          rw [habs]
          nlinarith [sq_abs (B : ℝ), Real.sq_sqrt hsq_nn]
        have h2 : ((B : ℝ) ^ 2 + (Δ : ℝ) ^ 2) * (x ^ 2 + (X1 ^ 2 - x ^ 2)) = ((N1 : ℝ) * X2) ^ 2 := by
          have hBN : (B : ℝ) ^ 2 + (Δ : ℝ) ^ 2 = (N1 : ℝ) * (N2 : ℝ) := by linarith [hlag]
          rw [hBN, add_sub_cancel, hX1_sq, mul_pow, hX2_sq]; ring
        linarith
      exact le_of_sq_le_sq hcs (by positivity)
    have hS_nn : 0 ≤ Sstrip j :=
      Finset.sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    have hdiff_b_nn : 0 ≤ bmax j - bmin j := sub_nonneg.2 (min_le_max)
    have hrhi_nn : 0 ≤ rhi j := by dsimp only [rhi]; positivity
    have hrlo_nn : 0 ≤ rlo j := by dsimp only [rlo]; positivity
    -- Upper bound on Sstrip j
    have hupper : Sstrip j ≤ ((X1 / (K : ℝ)) * ((bmax j - bmin j + 2 * rhi j) / (N1 : ℝ))) / (q.totient : ℝ) +
        (E1 + 10 * (Y : ℝ) / (q.totient : ℝ)) := by
      by_cases hcond : A1j j ≤ B1j j ∧ αout j ≤ βout j
      · rcases hcond with ⟨hAB, hαβ⟩
        have hsub : Ehalf.filter (fun p => p.1 ∈ Finset.Icc (A1j j) (B1j j)) ⊆
            (Finset.Icc (A1j j) (B1j j) ×ˢ Finset.Icc ⌈αout j⌉ ⌊βout j⌋).filter
              (fun p : ℕ × ℤ => p.1 % 2 = 1 ∧ p.2 % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ)) := by
          intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpE, hp1⟩
          rcases Finset.mem_filter.1 hpE with ⟨hpProd, hell, hodd, hmod⟩
          rcases Finset.mem_Icc.1 (Finset.mem_product.1 hpProd).2 with ⟨h2lo, h2hi⟩
          have hy := (hell_y_iff p.1 p.2 hp1).1 hell
          have hkr := hxy_range p.1 hp1
          have hB := hBx_bounds (p.1 : ℝ) hkr.1 hkr.2
          have hr := hr_bounds (p.1 : ℝ) hkr.1 hkr.2
          have hα_le : αout j ≤ (p.2 : ℝ) := max_le (by exact_mod_cast h2lo)
            ((div_le_div_of_nonneg_right (by linarith) hN1_pos.le).trans hy.1)
          have hβ_ge : (p.2 : ℝ) ≤ βout j := le_min (by exact_mod_cast h2hi)
            (hy.2.trans (div_le_div_of_nonneg_right (by linarith) hN1_pos.le))
          exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp1,
            Finset.mem_Icc.2 ⟨Int.ceil_le.2 hα_le, Int.le_floor.2 hβ_ge⟩⟩, hodd, hmod⟩
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun p : ℕ × ℤ => vonMangoldt p.1 * vonMangoldt p.2.natAbs) hsub
          fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
        have hrect_bd := hsrect q c (A1j j) (B1j j) Y (αout j) (βout j) hq2 h2q hcop_c
          hA1_pos hAB hB1_le_Y hY2 (le_max_left _ _) hαβ (min_le_left _ _)
        have hrect_hi : (∑ p ∈ (Finset.Icc (A1j j) (B1j j) ×ˢ Finset.Icc ⌈αout j⌉ ⌊βout j⌋).filter
              (fun p : ℕ × ℤ => p.1 % 2 = 1 ∧ p.2 % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ)),
              vonMangoldt p.1 * vonMangoldt p.2.natAbs) ≤
            (((B1j j - A1j j : ℕ) : ℝ) * (βout j - αout j)) / (q.totient : ℝ) + E1 := by
          linarith only [(abs_le.1 hrect_bd).2]
        have hlen_y_le1 : βout j - αout j ≤ (bmax j - bmin j + 2 * rhi j) / (N1 : ℝ) := by
          have h1 : βout j ≤ (bmax j + rhi j) / (N1 : ℝ) := min_le_right _ _
          have h2 : (bmin j - rhi j) / (N1 : ℝ) ≤ αout j := le_max_right _ _
          linarith [show (bmax j + rhi j) / (N1 : ℝ) - (bmin j - rhi j) / (N1 : ℝ) =
            (bmax j - bmin j + 2 * rhi j) / (N1 : ℝ) by ring]
        have hlen_y_le2 : βout j - αout j ≤ 2 * (Y : ℝ) := by
          linarith only [min_le_left (Y : ℝ) ((bmax j + rhi j) / (N1 : ℝ)),
                    le_max_left (-(Y : ℝ)) ((bmin j - rhi j) / (N1 : ℝ))]
        have hlen_x : ((B1j j - A1j j : ℕ) : ℝ) ≤ X1 / (K : ℝ) + 2 := by simpa [hAB] using hlen_x_hi
        have hprod_le : ((B1j j - A1j j : ℕ) : ℝ) * (βout j - αout j) ≤
            (X1 / (K : ℝ)) * ((bmax j - bmin j + 2 * rhi j) / (N1 : ℝ)) + 4 * (Y : ℝ) := by
          have h1 : ((B1j j - A1j j : ℕ) : ℝ) * (βout j - αout j) ≤
              (X1 / (K : ℝ) + 2) * (βout j - αout j) := mul_le_mul_of_nonneg_right hlen_x (sub_nonneg.2 hαβ)
          have h2 : (X1 / (K : ℝ)) * (βout j - αout j) ≤ (X1 / (K : ℝ)) * ((bmax j - bmin j + 2 * rhi j) / (N1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlen_y_le1 (by positivity)
          linarith only [h1, h2, hlen_y_le2]
        have hdiv := div_le_div_of_nonneg_right hprod_le hphi_pos.le
        have hY_nn : 0 ≤ (Y : ℝ) / (q.totient : ℝ) := by positivity
        have hdiv_eq : ((X1 / (K : ℝ)) * ((bmax j - bmin j + 2 * rhi j) / (N1 : ℝ)) + 4 * (Y : ℝ)) / (q.totient : ℝ) =
            ((X1 / (K : ℝ)) * ((bmax j - bmin j + 2 * rhi j) / (N1 : ℝ))) / (q.totient : ℝ) +
            4 * ((Y : ℝ) / (q.totient : ℝ)) := by ring
        have h10Y : 10 * (Y : ℝ) / (q.totient : ℝ) = 10 * ((Y : ℝ) / (q.totient : ℝ)) := by ring
        have hS_le : Sstrip j ≤ (((B1j j - A1j j : ℕ) : ℝ) * (βout j - αout j)) / (q.totient : ℝ) + E1 :=
          hsum_le.trans hrect_hi
        linarith only [hS_le, hdiv, hdiv_eq, h10Y, hY_nn]
      · have hS0 : Sstrip j = 0 := by
          dsimp only [Sstrip]
          refine Finset.sum_eq_zero fun p hp => ?_
          rcases Finset.mem_filter.1 hp with ⟨hpE, hp1⟩
          rcases Finset.mem_Icc.1 hp1 with ⟨hka, hkb⟩
          have hAB : A1j j ≤ B1j j := hka.trans hkb
          rcases Finset.mem_filter.1 hpE with ⟨hpProd, hell, _, _⟩
          rcases Finset.mem_Icc.1 (Finset.mem_product.1 hpProd).2 with ⟨h2lo, h2hi⟩
          have hy := (hell_y_iff p.1 p.2 hp1).1 hell
          have hkr := hxy_range p.1 hp1
          have hB := hBx_bounds (p.1 : ℝ) hkr.1 hkr.2
          have hr := hr_bounds (p.1 : ℝ) hkr.1 hkr.2
          have hα_le : αout j ≤ (p.2 : ℝ) := max_le (by exact_mod_cast h2lo)
            ((div_le_div_of_nonneg_right (by linarith only [hB.1, hr.2]) hN1_pos.le).trans hy.1)
          have hβ_ge : (p.2 : ℝ) ≤ βout j := le_min (by exact_mod_cast h2hi)
            (hy.2.trans (div_le_div_of_nonneg_right (by linarith only [hB.2, hr.2]) hN1_pos.le))
          exact absurd ⟨hAB, hα_le.trans hβ_ge⟩ hcond
        rw [hS0]; positivity
    -- Lower bound on Sstrip j
    have hlower : ((X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ))) / (q.totient : ℝ) -
        (E1 + 10 * (Y : ℝ) / (q.totient : ℝ)) ≤ Sstrip j := by
      have hbmin_rlo_hi : (bmin j + rlo j) / (N1 : ℝ) ≤ (Y : ℝ) + 1 := by
        have h1 : bmin j ≤ (B : ℝ) * xpt (j + 1) := min_le_right _ _
        have h2 := hy_in_X2 (xpt (j + 1)) hxj1_nn hxj1_le
        have h3 : (B : ℝ) * xpt (j + 1) + rlo j ≤ (N1 : ℝ) * X2 := by
          linarith only [h2, le_abs_self ((B : ℝ) * xpt (j + 1))]
        rw [div_le_iff₀ hN1_pos]; nlinarith only [h1, h3, hX2_le_Y1, hN1_pos]
      have hbmax_rlo_lo : -((Y : ℝ) + 1) ≤ (bmax j - rlo j) / (N1 : ℝ) := by
        have h1 : (B : ℝ) * xpt (j + 1) ≤ bmax j := le_max_right _ _
        have h2 := hy_in_X2 (xpt (j + 1)) hxj1_nn hxj1_le
        have h3 : -(N1 : ℝ) * X2 ≤ (B : ℝ) * xpt (j + 1) - rlo j := by
          linarith only [h2, neg_abs_le ((B : ℝ) * xpt (j + 1))]
        rw [le_div_iff₀ hN1_pos]; nlinarith only [h1, h3, hX2_le_Y1, hN1_pos]
      have hβin_ge : (bmin j + rlo j) / (N1 : ℝ) - 1 ≤ βin j :=
        le_min (by linarith only [hbmin_rlo_hi]) (by linarith only [])
      have hαin_le : αin j ≤ (bmax j - rlo j) / (N1 : ℝ) + 1 :=
        max_le (by linarith only [hbmax_rlo_lo]) (by linarith only [])
      have hdiff_in_ge : (2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ) - 2 ≤ βin j - αin j := by
        linarith only [hβin_ge, hαin_le, show (bmin j + rlo j) / (N1 : ℝ) - (bmax j - rlo j) / (N1 : ℝ) =
          (2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ) by ring]
      have hdiff_in_hi : (2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ) ≤ 2 * ((Y : ℝ) + 1) := by
        have hrew : (2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ) =
            (bmin j + rlo j) / (N1 : ℝ) - (bmax j - rlo j) / (N1 : ℝ) := by ring
        linarith only [hrew, hbmin_rlo_hi, hbmax_rlo_lo]
      by_cases hcond : A1j j ≤ B1j j ∧ αin j ≤ βin j
      · rcases hcond with ⟨hAB, hαβ⟩
        have hsub : (Finset.Icc (A1j j) (B1j j) ×ˢ Finset.Icc ⌈αin j⌉ ⌊βin j⌋).filter
              (fun p : ℕ × ℤ => p.1 % 2 = 1 ∧ p.2 % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ)) ⊆
            Ehalf.filter (fun p => p.1 ∈ Finset.Icc (A1j j) (B1j j)) := by
          intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpProd, hodd, hmod⟩
          rcases Finset.mem_product.1 hpProd with ⟨hp1, hp2⟩
          rcases Finset.mem_Icc.1 hp1 with ⟨hka, hkb⟩
          rcases Finset.mem_Icc.1 hp2 with ⟨h2a, h2b⟩
          have h1L : p.1 ∈ Finset.Icc 1 L1 := Finset.mem_Icc.2
            ⟨le_trans hA1_pos hka, hkb.trans (by rw [← hfloor_X1]; exact Nat.floor_mono hxj1_le)⟩
          have hp2_lo : αin j ≤ (p.2 : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast h2a)
          have hp2_hi : (p.2 : ℝ) ≤ βin j := (by exact_mod_cast h2b : (p.2 : ℝ) ≤ (⌊βin j⌋ : ℝ)).trans (Int.floor_le _)
          have h2Y : p.2 ∈ Finset.Icc (-(Y : ℤ)) (Y : ℤ) := Finset.mem_Icc.2
            ⟨by exact_mod_cast ((le_max_left _ _).trans hp2_lo),
             by exact_mod_cast (hp2_hi.trans (min_le_left _ _))⟩
          have hkr := hxy_range p.1 hp1
          have hB := hBx_bounds (p.1 : ℝ) hkr.1 hkr.2
          have hr := hr_bounds (p.1 : ℝ) hkr.1 hkr.2
          have hy1 : ((B : ℝ) * (p.1 : ℝ) - (Δ : ℝ) * Real.sqrt (X1 ^ 2 - (p.1 : ℝ) ^ 2)) / (N1 : ℝ) ≤ (p.2 : ℝ) :=
            (div_le_div_of_nonneg_right (by linarith only [hB.2, hr.1]) hN1_pos.le).trans ((le_max_right _ _).trans hp2_lo)
          have hy2 : (p.2 : ℝ) ≤ ((B : ℝ) * (p.1 : ℝ) + (Δ : ℝ) * Real.sqrt (X1 ^ 2 - (p.1 : ℝ) ^ 2)) / (N1 : ℝ) :=
            hp2_hi.trans ((min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith only [hB.1, hr.1]) hN1_pos.le))
          have hell := (hell_y_iff p.1 p.2 hp1).2 ⟨hy1, hy2⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1L, h2Y⟩, hell, hodd, hmod⟩, hp1⟩
        have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun p : ℕ × ℤ => vonMangoldt p.1 * vonMangoldt p.2.natAbs) hsub
          fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
        have hrect_bd := hsrect q c (A1j j) (B1j j) Y (αin j) (βin j) hq2 h2q hcop_c
          hA1_pos hAB hB1_le_Y hY2 (le_max_left _ _) hαβ (min_le_left _ _)
        have hrect_lo : (((B1j j - A1j j : ℕ) : ℝ) * (βin j - αin j)) / (q.totient : ℝ) - E1 ≤
            ∑ p ∈ (Finset.Icc (A1j j) (B1j j) ×ˢ Finset.Icc ⌈αin j⌉ ⌊βin j⌋).filter
              (fun p : ℕ × ℤ => p.1 % 2 = 1 ∧ p.2 % (q : ℤ) = ((c : ℤ) * (p.1 : ℤ)) % (q : ℤ)),
              vonMangoldt p.1 * vonMangoldt p.2.natAbs := by
          linarith only [(abs_le.1 hrect_bd).1]
        have hlen_x : X1 / (K : ℝ) - 2 ≤ ((B1j j - A1j j : ℕ) : ℝ) := by simpa [hAB] using hlen_x_lo
        have hβin_αin_le : βin j - αin j ≤ 2 * (Y : ℝ) := by
          linarith only [min_le_left (Y : ℝ) ((bmin j + rlo j) / (N1 : ℝ)),
                    le_max_left (-(Y : ℝ)) ((bmax j - rlo j) / (N1 : ℝ))]
        have hX1K_le : X1 / (K : ℝ) ≤ (Y : ℝ) + 1 :=
          (div_le_self hX1_nn (by exact_mod_cast hK)).trans hX1_le_Y1
        have hY_ge2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
        have hprod_ge : (X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ)) - 10 * (Y : ℝ) ≤
            ((B1j j - A1j j : ℕ) : ℝ) * (βin j - αin j) := by
          have h1 : (X1 / (K : ℝ) - 2) * (βin j - αin j) ≤ ((B1j j - A1j j : ℕ) : ℝ) * (βin j - αin j) :=
            mul_le_mul_of_nonneg_right hlen_x (sub_nonneg.2 hαβ)
          have h2 : (X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ) - 2) ≤ (X1 / (K : ℝ)) * (βin j - αin j) :=
            mul_le_mul_of_nonneg_left hdiff_in_ge (by positivity)
          linarith only [h1, h2, hβin_αin_le, hX1K_le, hY_ge2]
        have hdiv := div_le_div_of_nonneg_right hprod_ge hphi_pos.le
        have hdiv_eq : (((X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ)) - 10 * (Y : ℝ)) / (q.totient : ℝ)) =
            ((X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ))) / (q.totient : ℝ) -
            10 * (Y : ℝ) / (q.totient : ℝ) := by ring
        have hS_ge : (((B1j j - A1j j : ℕ) : ℝ) * (βin j - αin j)) / (q.totient : ℝ) - E1 ≤ Sstrip j :=
          hrect_lo.trans hsum_ge
        linarith only [hS_ge, hdiv, hdiv_eq]
      · have hY_ge2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
        have hX1K_le : X1 / (K : ℝ) ≤ (Y : ℝ) + 1 :=
          (div_le_self hX1_nn (by exact_mod_cast hK)).trans hX1_le_Y1
        have hX1K_nn : 0 ≤ X1 / (K : ℝ) := by positivity
        have hprod_small : (X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ)) ≤ 10 * (Y : ℝ) := by
          by_cases hAB : A1j j ≤ B1j j
          · have hlt : βin j < αin j := by
              by_contra hge; exact hcond ⟨hAB, not_lt.1 hge⟩
            have hle2 : (2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ) ≤ 2 := by linarith only [hdiff_in_ge, hlt]
            nlinarith only [hX1K_nn, hX1K_le, hY_ge2, hle2]
          · have hlt : X1 / (K : ℝ) ≤ 2 := by
              have htmp := hlen_x_lo; rw [if_neg hAB] at htmp; linarith only [htmp]
            by_cases hpos : 0 ≤ (2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ)
            · nlinarith only [hX1K_nn, hlt, hdiff_in_hi, hY_ge2, hpos]
            · nlinarith only [hX1K_nn, hY_ge2, hpos]
        have hdiv := div_le_div_of_nonneg_right hprod_small hphi_pos.le
        linarith only [hdiv, hS_nn, hE1_nn]
    exact ⟨hupper, hlower⟩
  -- Sum hstrip_bounds over j ∈ range K and combine with riemann_sqrt_quarter_circle!
  have hsum_bdiff : ∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * ((bmax j - bmin j) / (N1 : ℝ)) ≤
      (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) := by
    have hterm : ∀ j ∈ Finset.range K,
        (X1 / (K : ℝ)) * ((bmax j - bmin j) / (N1 : ℝ)) =
          |(B : ℝ)| * X1 ^ 2 / ((N1 : ℝ) * (K : ℝ) ^ 2) := by
      intro j _
      have hbm : bmax j - bmin j = |(B : ℝ)| * (X1 / (K : ℝ)) := by
        have h1 : ∀ a b : ℝ, max a b - min a b = |a - b| := fun a b => by
          by_cases h : a ≤ b
          · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_left (le_of_not_ge h), min_eq_right (le_of_not_ge h), abs_of_pos (by linarith)]
        dsimp only [bmax, bmin]
        rw [h1, ← mul_sub, abs_mul, abs_sub_comm (xpt j) (xpt (j + 1)),
          abs_of_nonneg (sub_nonneg.2 (hxpt_mono j))]
        rw [show xpt (j + 1) - xpt j = X1 / (K : ℝ) by dsimp only [xpt]; push_cast; ring]
      rw [hbm]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hX1_sq]
    have heq : (K : ℝ) * (|(B : ℝ)| * ((M : ℝ) * (N1 : ℝ)) / ((N1 : ℝ) * (K : ℝ) ^ 2)) =
        (M : ℝ) * |(B : ℝ)| / (K : ℝ) := by field_simp [hN1_pos.ne', hK_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le hM_pos.le) hK_pos.le
  have hriem := riemann_sqrt_quarter_circle X1 hX1_nn K hK
  have hsum_rhi : |(∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rhi j / (N1 : ℝ))) -
      (Real.pi / 2) * (M : ℝ) * (Δ : ℝ)| ≤ 6 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) := by
    have hfac : ∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rhi j / (N1 : ℝ)) =
        (2 * (Δ : ℝ) / (N1 : ℝ)) * ∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * Real.sqrt (X1 ^ 2 - (xpt j) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp only [rhi]; ring
    have hmain : (Real.pi / 2) * (M : ℝ) * (Δ : ℝ) = (2 * (Δ : ℝ) / (N1 : ℝ)) * ((Real.pi / 4) * X1 ^ 2) := by
      rw [hX1_sq]; field_simp [hN1_pos.ne']; ring
    rw [hfac, hmain, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * (Δ : ℝ) / (N1 : ℝ)) * |(∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * Real.sqrt (X1 ^ 2 - (xpt j) ^ 2)) -
            (Real.pi / 4) * X1 ^ 2|
        ≤ (2 * (Δ : ℝ) / (N1 : ℝ)) * (3 * X1 ^ 2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hriem.1 (by positivity)
      _ = 6 * (M : ℝ) * (Δ : ℝ) / (K : ℝ) := by rw [hX1_sq]; field_simp [hN1_pos.ne']; ring
      _ ≤ 6 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by positivity)) hK_pos.le
  have hsum_rlo : |(∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rlo j / (N1 : ℝ))) -
      (Real.pi / 2) * (M : ℝ) * (Δ : ℝ)| ≤ 4 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) := by
    have hfac : ∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rlo j / (N1 : ℝ)) =
        (2 * (Δ : ℝ) / (N1 : ℝ)) * ∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * Real.sqrt (X1 ^ 2 - (xpt (j + 1)) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp only [rlo]; ring
    have hmain : (Real.pi / 2) * (M : ℝ) * (Δ : ℝ) = (2 * (Δ : ℝ) / (N1 : ℝ)) * ((Real.pi / 4) * X1 ^ 2) := by
      rw [hX1_sq]; field_simp [hN1_pos.ne']; ring
    rw [hfac, hmain, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * (Δ : ℝ) / (N1 : ℝ)) * |(∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * Real.sqrt (X1 ^ 2 - (xpt (j + 1)) ^ 2)) -
            (Real.pi / 4) * X1 ^ 2|
        ≤ (2 * (Δ : ℝ) / (N1 : ℝ)) * (2 * X1 ^ 2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hriem.2 (by positivity)
      _ = 4 * (M : ℝ) * (Δ : ℝ) / (K : ℝ) := by rw [hX1_sq]; field_simp [hN1_pos.ne']; ring
      _ ≤ 4 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le (by positivity)) hK_pos.le
  -- Combine upper and lower sums over j ∈ range K!
  have hEhalf_hi : ∑ j ∈ Finset.range K, Sstrip j ≤
      ((Real.pi / 2) * (M : ℝ) * (Δ : ℝ)) / (q.totient : ℝ) +
      7 * ((M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ))) +
      (K : ℝ) * (E1 + 10 * (Y : ℝ) / (q.totient : ℝ)) := by
    have h1 := Finset.sum_le_sum fun j hj => (hstrip_bounds j hj).1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : ∑ j ∈ Finset.range K, ((X1 / (K : ℝ)) * ((bmax j - bmin j + 2 * rhi j) / (N1 : ℝ))) / (q.totient : ℝ) =
        ((∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * ((bmax j - bmin j) / (N1 : ℝ))) +
         (∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rhi j / (N1 : ℝ)))) / (q.totient : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    have h3 : (∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rhi j / (N1 : ℝ))) ≤
        (Real.pi / 2) * (M : ℝ) * (Δ : ℝ) + 6 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) := by
      linarith [(abs_le.1 hsum_rhi).2]
    have h4 := div_le_div_of_nonneg_right (add_le_add hsum_bdiff h3) hphi_pos.le
    have h5 : ((M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) +
        ((Real.pi / 2) * (M : ℝ) * (Δ : ℝ) + 6 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ))) / (q.totient : ℝ) =
        ((Real.pi / 2) * (M : ℝ) * (Δ : ℝ)) / (q.totient : ℝ) +
        7 * ((M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ))) := by
      field_simp [hK_pos.ne', hphi_pos.ne']; ring
    linarith
  have hEhalf_lo : ((Real.pi / 2) * (M : ℝ) * (Δ : ℝ)) / (q.totient : ℝ) -
      5 * ((M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ))) -
      (K : ℝ) * (E1 + 10 * (Y : ℝ) / (q.totient : ℝ)) ≤ ∑ j ∈ Finset.range K, Sstrip j := by
    have h1 := Finset.sum_le_sum fun j hj => (hstrip_bounds j hj).2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : ∑ j ∈ Finset.range K, ((X1 / (K : ℝ)) * ((2 * rlo j - (bmax j - bmin j)) / (N1 : ℝ))) / (q.totient : ℝ) =
        ((∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rlo j / (N1 : ℝ))) -
         (∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * ((bmax j - bmin j) / (N1 : ℝ)))) / (q.totient : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    have h3 : (Real.pi / 2) * (M : ℝ) * (Δ : ℝ) - 4 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ) ≤
        ∑ j ∈ Finset.range K, (X1 / (K : ℝ)) * (2 * rlo j / (N1 : ℝ)) := by
      linarith [(abs_le.1 hsum_rlo).1]
    have h4 := div_le_div_of_nonneg_right (sub_le_sub h3 hsum_bdiff) hphi_pos.le
    have h5 : (((Real.pi / 2) * (M : ℝ) * (Δ : ℝ) - 4 * (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ)) -
        (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / (K : ℝ)) / (q.totient : ℝ) =
        ((Real.pi / 2) * (M : ℝ) * (Δ : ℝ)) / (q.totient : ℝ) -
        5 * ((M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ))) := by
      field_simp [hK_pos.ne', hphi_pos.ne']; ring
    linarith
  rw [hW_eq_two_half, hEhalf_sum, abs_le]
  have hKY_bd : (K : ℝ) * ((Y : ℝ) / (q.totient : ℝ)) ≤
      (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) := by
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY_le_Y32 hphi_pos.le) hK_pos.le
    linarith [show (K : ℝ) * ((Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ)) =
      (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) by ring]
  have hKE1 : (K : ℝ) * E1 = Cs * ((K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) +
      (K : ℝ) * (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by dsimp only [E1]; ring
  have hnnA : 0 ≤ (M : ℝ) * Real.sqrt ((N1 : ℝ) * (N2 : ℝ)) / ((K : ℝ) * (q.totient : ℝ)) := by positivity
  have hnnB : 0 ≤ (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) := by positivity
  have hnnC : 0 ≤ (K : ℝ) * (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 := by positivity
  have h2main : 2 * (((Real.pi / 2) * (M : ℝ) * (Δ : ℝ)) / (q.totient : ℝ)) =
      Real.pi * (M : ℝ) * (Δ : ℝ) / (q.totient : ℝ) := by ring
  have hexp_K : (K : ℝ) * (E1 + 10 * (Y : ℝ) / (q.totient : ℝ)) =
      (K : ℝ) * E1 + 10 * ((K : ℝ) * ((Y : ℝ) / (q.totient : ℝ))) := by ring
  constructor <;> nlinarith only [hCs, hEhalf_hi, hEhalf_lo, hKY_bd, hKE1, h2main, hexp_K, hnnA, hnnB, hnnC]

end

end FouvryIwaniec1997
