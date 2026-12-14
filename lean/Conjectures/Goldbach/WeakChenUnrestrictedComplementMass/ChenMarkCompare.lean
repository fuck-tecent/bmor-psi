import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenMarkDefs

/- Adapted from Goldbach-Proofs, Apache-2.0,
PortWangSieveS7ThirdBandSingleMarkUpper/Mark.lean, in turn based on
PortWangSieveS4S5S6SingleMarkUpperPremises/Selection.lean.
The roughness predicate here is strict, so it removes all sieve primes
without any rational endpoint argument. The small input primes are
discarded at a variable exponent to accommodate arbitrary tolerances. -/
noncomputable section
namespace ChenMass.Compare
open Finset Filter WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def score (N p : ℕ) (z x y : ℝ) : ℝ :=
  if p.Prime ∧ ¬ p ∣ N ∧ Rough N (N-p) z then ((interval N (N-p) x y).card:ℝ) else 0

def source (N n : ℕ) (z x y : ℝ) : ℝ :=
  vonMangoldt n * (divisorSum (markWeight N x y) (N-n) *
    sieveSetIndicator (primeSet z N) (N-n))

variable {N p : ℕ} {z x y a : ℝ}

theorem survives (h : Rough N (N-p) z) :
    sieveSetIndicator (primeSet z N) (N-p) = 1 := by
  rw [sieveSetIndicator, ite_eq_left]
  intro q hq hd
  exact (h q (primeSet_mem.mp hq).1 hd).not_ge (primeSet_mem.mp hq).2.2.2

theorem odd_prime (he : Even N) (hp : p.Prime) (hd : ¬ p ∣ N) : Odd p := by
  apply hp.odd_of_ne_two
  intro h
  rw [h] at hd
  exact hd (even_iff_two_dvd.mp he)

theorem divisor_lower (he : Even N) (hp : p ∈ primeInputs N) :
    ((interval N (N-p) x y).card:ℝ) ≤ divisorSum (markWeight N x y) (N-p) := by
  obtain ⟨hp',hpr,hd⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hp'
  have hs : interval N (N-p) x y ⊆ (N-p).divisors := by
    intro q hq
    obtain ⟨_,hdiv,h0⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
    exact Nat.mem_divisors.mpr ⟨hdiv,h0⟩
  calc
    _ = ∑ _q ∈ interval N (N-p) x y, (1:ℝ) := by simp
    _ = ∑ q ∈ interval N (N-p) x y, markWeight N x y q := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hm,hx,hy⟩ := mem_filter.mp hq
      obtain ⟨hpr',hdiv,h0⟩ := Nat.mem_primeFactors.mp hm
      have hn : ¬ q ∣ N := by
        intro h
        have hs := Nat.dvd_sub h hdiv
        rw [Nat.sub_sub_self hlt.le] at hs
        have heq := (Nat.prime_dvd_prime_iff_eq hpr' hpr).mp hs
        exact hd (heq ▸ h)
      have hqN := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdiv).trans (Nat.sub_le _ _)
      rw [markWeight_apply,ite_eq_left (mem_marks.mpr
        ⟨hqN,hpr',odd_prime he hpr' hn,hn,hx,hy⟩)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun q _ _ => by
      rw [markWeight_apply]; split <;> norm_num

theorem card_bound (hN : 1 < N) (hp : p < N) (hx : 89/1000 ≤ x) :
    (interval N (N-p) x y).card ≤ 12 := by
  let S := interval N (N-p) x y
  have hs : S ⊆ (N-p).primeFactors := filter_subset _ _
  have hd : S.prod id ∣ N-p :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have hu : S.prod id ≤ N := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd).trans (Nat.sub_le _ _)
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have h0 := zero_lt_one.trans h1
  have he : (N:ℝ)^(x*(S.card:ℝ)) ≤ N := by
    rw [Real.rpow_mul_natCast h0.le,← prod_const]
    refine le_trans (prod_le_prod₀ (fun _ _ => by positivity)
      (fun q hq => (mem_filter.mp hq).2.1)) ?_
    rw [← Nat.cast_prod]
    exact_mod_cast hu
  have hle : x*(S.card:ℝ) ≤ 1 := by
    by_contra! hh
    exact not_lt_of_ge he ((Real.rpow_one (N:ℝ)).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt h1 hh))
  by_contra! h
  have hh : (13:ℝ) ≤ S.card := by exact_mod_cast (show 13 ≤ S.card from h)
  linarith only [hle,mul_le_mul hx hh (by norm_num) (by linarith : 0 ≤ x)]

theorem source_nn (N n : ℕ) (z x y : ℝ) : 0 ≤ source N n z x y := by
  refine mul_nonneg vonMangoldt_nonneg (mul_nonneg ?_ ?_)
  · exact sum_nonneg fun q _ => by rw [markWeight_apply]; split <;> norm_num
  · unfold sieveSetIndicator; split <;> norm_num

theorem single (hN : 1 < N) (he : Even N) (hp : p ∈ range N) (hx : 89/1000 ≤ x) (ha : 0 < a) :
    a * Real.log N * score N p z x y ≤
      (if p ∈ (Ico 1 N).filter Odd then source N p z x y else 0) +
      if (p:ℝ) ≤ (N:ℝ)^a then a * Real.log N * 12 else 0 := by
  have hm : 0 ≤ a * Real.log N := mul_nonneg ha.le (Real.log_natCast_nonneg _)
  have ht : 0 ≤ if p ∈ (Ico 1 N).filter Odd then source N p z x y else 0 :=
    by split; exact source_nn _ _ _ _ _; exact le_rfl
  have hs : 0 ≤ if (p:ℝ) ≤ (N:ℝ)^a then a * Real.log N * 12 else 0 :=
    by split; exact mul_nonneg hm (by norm_num); exact le_rfl
  unfold score
  split
  next h =>
    by_cases hsmall : (p:ℝ) ≤ (N:ℝ)^a
    · rw [ite_eq_left hsmall]
      exact le_add_of_nonneg_of_le ht (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (card_bound (y := y) hN (mem_range.mp hp) hx)) hm)
    obtain ⟨hpr,hd,hr⟩ := h
    have hm' : p ∈ (Ico 1 N).filter Odd :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hpr.pos,mem_range.mp hp⟩,odd_prime he hpr hd⟩
    rw [ite_eq_left hm',ite_eq_right hsmall,add_zero,source,
      vonMangoldt_apply_prime hpr,survives hr,mul_one]
    have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hl : a * Real.log N ≤ Real.log p := by
      rw [← Real.log_rpow h0]
      exact Real.log_le_log (by positivity) (le_of_not_ge hsmall)
    exact mul_le_mul hl (divisor_lower he (mem_filter.mpr ⟨hp,hpr,hd⟩))
      (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  next => rw [mul_zero]; exact add_nonneg ht hs

def smallCost (a : ℝ) (N : ℕ) := 2*(N:ℝ)^a * (a * Real.log N * 12)

theorem small_bound (hN : 1 < N) (ha : 0 < a) :
    (∑ p ∈ range N, if (p:ℝ) ≤ (N:ℝ)^a then a * Real.log N * 12 else 0)
      ≤ smallCost a N := by
  let S : Finset ℕ := (range N).filter fun (p : ℕ) => (p:ℝ) ≤ (N:ℝ)^a
  have hsub : S ⊆ range (⌊(N:ℝ)^a⌋₊+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2))
  have h1 : (1:ℝ) ≤ (N:ℝ)^a :=
    Real.one_le_rpow (by exact_mod_cast hN.le) ha.le
  have hc : (S.card:ℝ) ≤ 2 * (N:ℝ)^a := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
    rw [card_range,Nat.cast_add,Nat.cast_one] at h
    linarith only [h,h1,Nat.floor_le (by positivity : (0:ℝ) ≤ (N:ℝ)^a)]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem compare_sum (hN : 1 < N) (he : Even N) (hx : 89/1000 ≤ x) (ha : 0 < a) :
    a * Real.log N * markCount N z x y ≤ targetSum N z x y + smallCost a N := by
  have hs := sum_le_sum (s := range N) (fun p hp => single (z := z) (y := y) hN he hp hx ha)
  rw [← mul_sum,sum_add_distrib] at hs
  have hscore : markCount N z x y = ∑ p ∈ range N, score N p z x y := by
    simp only [markCount, sum_filter, score]
  rw [hscore]
  refine hs.trans (add_le_add ?_ (small_bound hN ha))
  have hsub : (Ico 1 N).filter Odd ⊆ range N :=
    fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  exact le_rfl

theorem cost_small {δ : ℝ} (ha : 0 < a) (ha' : a < 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, smallCost a N ≤ δ * base N := by
  have hgap := sub_pos.mpr ha'
  have ho := (isLittleO_log_rpow_rpow_atTop 2 hgap).bound (show 0 < δ/48 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_gt_atTop 1] with N hn hN
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1-a))] at hn
  have hsq : Real.log N ^ 2 ≤ δ/48 * (N:ℝ)^(1-a) := (le_abs_self _).trans hn
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [smallCost,base,← mul_div_assoc,le_div_iff₀ hl]
  calc
    _ = 24 * a * (N:ℝ)^a * Real.log N^2 := by ring
    _ ≤ 24 * a * (N:ℝ)^a * (δ/48 * (N:ℝ)^(1-a)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 24 * a * (δ/48) * ((N:ℝ)^a * (N:ℝ)^(1-a)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hpos,show a+(1-a) = 1 by ring,Real.rpow_one,← mul_assoc]
      have hcoeff : 24 * a * (δ/48) ≤ δ * sing N := by
        linarith only [mul_le_mul_of_nonneg_left ha'.le hδ.le,
          mul_le_mul_of_nonneg_left (sing_half N) hδ.le]
      exact mul_le_mul_of_nonneg_right hcoeff hpos.le

private theorem exponent_choice (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ C + ε/4 + ε/4 ≤ a * (C + ε) := by
  by_cases hc : 0 < C + ε
  · have hlt : (C + ε/4 + ε/4)/(C + ε) < 1 :=
      (div_lt_one hc).mpr (by linarith only [hε])
    obtain ⟨a,ha,h1⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) hlt)
    refine ⟨a,(le_max_left _ _).trans_lt ha,h1,?_⟩
    exact ((div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ha)).le
  · exact ⟨1/2, by norm_num, by norm_num, by linarith only [hc,hε]⟩

theorem from_target {C : ℝ} (hx : 89/1000 ≤ x)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → targetSum N z x y ≤ (C + ε) * base N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → markCount N z x y ≤ (C + ε) * H N := by
  intro ε hε
  obtain ⟨a,ha,ha',hg⟩ := exponent_choice C hε
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [ht _ hδ, cost_small ha ha' hδ,eventually_gt_atTop 1] with N hn hcost hN he
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  apply le_of_mul_le_mul_left _ (mul_pos ha hl)
  refine (compare_sum hN he hx ha).trans ((add_le_add (hn he) hcost).trans ?_)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hg (base_pos universal_half hN).le).trans_eq ?_
  rw [base_eq hN]
  ring

end ChenMass.Compare
end
