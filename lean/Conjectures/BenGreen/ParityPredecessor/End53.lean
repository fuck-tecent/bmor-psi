import Conjectures.BenGreen.ParityPredecessor.Base53
noncomputable section
open Finset ArithmeticFunction Filter
open scoped Classical
namespace BG53

namespace End53

def bad (H n : ℕ) : ℝ :=
  if ¬ n.Prime then vonMangoldt n else
    if n^2 ≤ H then vonMangoldt n else 0

theorem bad_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∑ n ∈ Ioo 0 H, bad H n ≤ ε * H := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun H : ℕ => Real.sqrt (H:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((C+Real.log 4)/ε))] with H hH
  have h₁ : (∑ n ∈ (Ioo 0 H).filter (fun n => ¬n.Prime), vonMangoldt n) ≤
      C * Real.sqrt H := by
    have h := hC H
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (by
      intro n _ _; exact vonMangoldt_nonneg)) h
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨Ioo_subset_Ioc_self hn,hp⟩
  have h₂ : (∑ n ∈ (Ioo 0 H).filter (fun n => n.Prime ∧ n^2 ≤ H), vonMangoldt n) ≤
      Real.log 4 * Real.sqrt H := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg H))
    rw [Chebyshev.theta_eq_sum_Icc]
    let A := (Icc 0 ⌊Real.sqrt (H:ℝ)⌋₊).filter Nat.Prime
    refine le_trans (b := ∑ n ∈ A, vonMangoldt n) ?_ ?_
    · refine sum_le_sum_of_subset_of_nonneg ?_ (by
        intro n _ _; exact vonMangoldt_nonneg)
      intro n hn
      obtain ⟨_,hp,hs⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ?_⟩,hp⟩
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      exact_mod_cast hs
    · exact le_of_eq (sum_congr rfl fun _ hn => vonMangoldt_apply_prime (mem_filter.mp hn).2)
  rw [sum_filter] at h₁ h₂
  have h₃ := add_le_add h₁ h₂
  rw [← sum_add_distrib, ← add_mul] at h₃
  refine le_trans ?_ (le_trans h₃ ?_)
  · apply sum_le_sum
    intro n _
    by_cases hp : n.Prime <;> simp [bad,hp]
  · have ha : C+Real.log 4 ≤ Real.sqrt (H:ℝ) * ε := (div_le_iff₀ hε).mp hH
    refine le_trans (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) ?_
    rw [mul_comm _ ε,mul_assoc, Real.mul_self_sqrt (by positivity)]

theorem lambda_ge (n : ℕ) : (-1:ℝ) ≤ liouville n := by
  by_cases h : n = 0
  · simp [h]
  rw [liouville_apply h]
  rcases Nat.even_or_odd (cardFactors n) with hp | hp
  · rw [hp.neg_one_pow]; norm_num
  · rw [hp.neg_one_pow]; norm_num

theorem matched (H : ℕ) (R F : ℕ → Prop) [DecidablePred F]
    (hR : ∀ p : ℕ, p.Prime → H < p^2 → R p)
    (hpos : ∀ p : ℕ, p.Prime → H < p^2 → liouville (p-1) = 1)
    (ε : ℝ)
    (hb : ∑ n ∈ Ioo 0 H, bad H n ≤ ε * H)
    (ht : |weighted H R (fun n => if F n then (liouville (n-1) : ℝ) else 0)| ≤ ε*H) :
    ∑ n ∈ Ioo 0 H, (if F n then vonMangoldt n else 0) ≤ 3*ε*H := by
  have h := add_le_add (le_trans (le_abs_self _) ht)
    (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2 by norm_num))
  unfold weighted at h
  rw [mul_sum, ← sum_add_distrib] at h
  refine le_trans ?_ (le_trans h (by linarith))
  apply sum_le_sum
  intro n _
  have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have ha : 0 ≤ bad H n := by
    unfold bad
    split_ifs <;> first | exact hv | exact le_rfl
  by_cases hf : F n
  · simp only [ite_eq_left hf]
    by_cases hx : n.Prime ∧ H < n^2
    · obtain ⟨hp,hh⟩ := hx
      rw [ite_eq_left (hR n hp hh), hpos n hp hh, Int.cast_one, mul_one]
      linarith
    · have hbad : bad H n = vonMangoldt n := by
        by_cases hp : n.Prime
        · have hq : n^2 ≤ H := le_of_not_gt fun hq => hx ⟨hp,hq⟩
          simp [bad,hp,hq]
        · simp [bad,hp]
      rw [hbad]
      split
      · linarith [mul_le_mul_of_nonneg_left (lambda_ge (n-1)) hv]
      · linarith
  · simp only [ite_eq_right hf, mul_zero, ite_self, zero_add]
    linarith

theorem cover (H t : ℕ) (A : Finset ℕ) (F : ℕ → ℕ → Prop)
    [∀ n i, Decidable (F n i)] :
    (∑ n ∈ (Ioo 0 H).filter (fun n => t ≤ (A.filter (F n)).card), vonMangoldt n) ≤
      ∑ J ∈ A.powersetCard t, ∑ n ∈ Ioo 0 H,
        if ∀ i ∈ J, F n i then vonMangoldt n else 0 := by
  rw [sum_comm (s := A.powersetCard t),sum_filter]
  apply sum_le_sum
  intro n _
  have hp : ∀ J ∈ A.powersetCard t,
      (0:ℝ) ≤ if ∀ i ∈ J, F n i then vonMangoldt n else 0 := by
    intro J _
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  split
  next h =>
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq h
    have hm : J ∈ A.powersetCard t :=
      mem_powersetCard.mpr ⟨hJ.trans (filter_subset _ _),hc⟩
    have hf : ∀ i ∈ J, F n i := fun _ hi => (mem_filter.mp (hJ hi)).2
    have hs := single_le_sum hp hm
    rwa [ite_eq_left hf] at hs
  next => exact sum_nonneg hp

end End53

theorem finish53 (k : ℕ) (P : ℕ → ℕ → Finset ℕ) (R : ℕ → ℕ → Prop)
    (hR : ∀ᶠ H : ℕ in atTop, ∀ p : ℕ, p.Prime → H < p^2 → R H p)
    (hit : ∀ᶠ H : ℕ in atTop, (H:ℝ)/10 ≤ ∑ n ∈ (Finset.Ioo 0 H).filter
      (fun n => 3*k ≤ ((Finset.range (10000000*k)).filter
        (fun i => ∃ q ∈ P H i, q ∣ n-1)).card), ArithmeticFunction.vonMangoldt n)
    (cancel : ∀ J ∈ (Finset.range (10000000*k)).powersetCard (3*k), ∀ ε : ℝ, 0<ε →
      ∀ᶠ H : ℕ in atTop, |weighted H (R H)
        (fun n => if ∀ i ∈ J, ∃ q ∈ P H i, q ∣ n-1 then
          (ArithmeticFunction.liouville (n-1) : ℝ) else 0)| ≤ ε*H) :
    {p : ℕ | p.Prime ∧ Odd (p-1).primeFactorsList.length}.Infinite := by

  by_contra h
  have hfin : {p : ℕ | p.Prime ∧ Odd (p-1).primeFactorsList.length}.Finite := Classical.byContradiction h
  obtain ⟨B,hB⟩ := hfin.bddAbove
  let A := Finset.range (10000000*k)
  let K := A.powersetCard (3*k)
  let ε : ℝ := 1 / (100 * ((K.card:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hcut : ∀ᶠ H : ℕ in atTop, ∀ J ∈ K,
      |weighted H (R H) (fun n => if ∀ i ∈ J, ∃ q ∈ P H i, q ∣ n-1
        then (liouville (n-1) : ℝ) else 0)| ≤ ε*H :=
    (Filter.eventually_all_finset K).mpr fun J hJ => cancel J hJ ε hε
  obtain ⟨H,hR',hh,hb,hc,hH,hM⟩ := (hR.and (hit.and ((End53.bad_le ε hε).and
    (hcut.and ((eventually_ge_atTop (B^2)).and (eventually_gt_atTop 0)))))).exists
  have hp : ∀ p : ℕ, p.Prime → H < p^2 → liouville (p-1) = 1 := by
    intro p hpr hq
    have hno : ¬Odd (p-1).primeFactorsList.length := by
      intro ho
      have hpb : p ≤ B := hB ⟨hpr,ho⟩
      exact not_le_of_gt hq (le_trans (Nat.pow_le_pow_left hpb _) hH)
    have ht := hpr.two_le
    rw [liouville_apply (by omega),cardFactors_apply]
    exact (Nat.not_odd_iff_even.mp hno).neg_one_pow
  let F := fun n i : ℕ => ∃ q ∈ P H i, q ∣ n-1
  have hh' := le_trans hh (End53.cover H (3*k) A F)
  have hs : (H:ℝ)/10 ≤ ∑ _J ∈ K, 3*ε*H := by
    refine le_trans hh' (sum_le_sum ?_)
    intro J hJ
    exact End53.matched H (R H) (fun n => ∀ i ∈ J, F n i) hR' hp ε hb (hc J hJ)
  rw [sum_const, nsmul_eq_mul] at hs
  have hcoeff : (K.card:ℝ) * (3 * ε) < 1/10 := by
    unfold ε
    have hz : 0 ≤ (K.card:ℝ) := by positivity
    field_simp
    linarith
  have hlt := mul_lt_mul_of_pos_right hcoeff (show (0:ℝ) < H by exact_mod_cast hM)
  rw [mul_assoc] at hlt
  linarith

end BG53
