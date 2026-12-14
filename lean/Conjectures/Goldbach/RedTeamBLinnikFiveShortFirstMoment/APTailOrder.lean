import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RShiftAverage

/-!
Quantitative rough-prime version of the reciprocal-order estimate. Adapted from
GBLin.ShiftRamTail (BlueLinnikSubpowerTripleVariance.ShiftAverage, ShiftRamTailOrder)
and OrderTail.tail_bound (BlueLinnikSubpowerTripleVariance.OrdersOfTwo).
The empty subset is excluded before estimating the Euler product. This gives
an additional small factor when all contributing primes exceed P.
-/

noncomputable section

namespace Five.AP
open Finset GBLin GBLin.ShiftRamTail
open GBLin.FiberTail (ord oddMod)

/-- The geometric decomposition uses order blocks starting at 4^k. -/
private def envelope (k : ℕ) : ℝ :=
  Real.exp 216 * (4 * (k+1:ℝ))^144

private def cost (k : ℕ) : ℝ := 72 * envelope k / 2^k

private theorem cost_summable : Summable cost := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 144
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left (72 * Real.exp 216 * 4^144 * 2)
  refine ht.congr fun k => ?_
  rw [cost, envelope, pow_succ, one_div_pow, mul_pow]
  push_cast
  generalize ((k:ℝ)+1)^144 = x
  ring

private theorem exp_le_envelope {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {k : ℕ}
    (hc : s.card ≤ 2^(4*(k+1))) :
    Real.exp (∑ p ∈ s, 36 / (p:ℝ)) ≤ envelope k := by
  have hv := OrderTail.sum_inv_prime_le_of_card_le s _ hs hc (by omega)
  have he : (∑ p ∈ s, 36 / (p:ℝ)) ≤ 216 + (144:ℕ) * Real.log (4 * (k+1:ℝ)) := by
    have hv' := mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 36)
    rw [Finset.mul_sum] at hv'
    simp only [mul_one_div] at hv'
    push_cast at hv' ⊢
    linarith
  refine (Real.exp_le_exp.mpr he).trans_eq ?_
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]
  rfl

private theorem small_factor {P k : ℕ} (hP : 2 ≤ P) {s : Finset ℕ}
    (hs : ∀ p ∈ s, P < p) (hc : s.card ≤ 2^(4*(k+1))) :
    min (1:ℝ) (∑ p ∈ s, 36 / (p:ℝ)) ≤
      36 * 2^(k+1) * (P:ℝ)^(-(1:ℝ)/8) := by
  have hp : (0:ℝ) < P := by positivity
  rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv]
  let y := (P:ℝ)^((1:ℝ)/8)
  have hy : 0 < y := by unfold y; positivity
  have hpow : y^8 = P := by
    unfold y
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  apply (le_div_iff₀ hy).mpr
  by_cases h : y ≤ (2:ℝ)^(k+1)
  · calc
      _ ≤ 1 * y := mul_le_mul_of_nonneg_right (min_le_left _ _) hy.le
      _ ≤ 36 * 2^(k+1) := mul_le_mul (by norm_num) h hy.le (by norm_num)
  have h' : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  have ha : (s.card:ℝ) * y ≤ P := by
    rw [← hpow, show (8:ℕ) = 7+1 by rfl, pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ hy.le
    calc
      _ ≤ (2:ℝ)^(4*(k+1)) := by exact_mod_cast hc
      _ = ((2:ℝ)^(k+1))^4 := by rw [mul_comm 4, pow_mul]
      _ ≤ y^4 := pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _
      _ ≤ y^7 := pow_le_pow_right₀ (h'.trans (le_of_not_ge h)) (by decide)
  calc
    _ ≤ (∑ _p ∈ s, 36 / (P:ℝ)) * y := by
      refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hy.le
      exact sum_le_sum fun p hp' => div_le_div_of_nonneg_left (by norm_num) hp
        (Nat.cast_le.mpr (hs p hp').le)
    _ = 36 * ((s.card:ℝ) * y / P) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 36 * 2^(k+1) := mul_le_mul_of_nonneg_left
      ((div_le_one_of_le₀ ha hp.le).trans h') (by norm_num)

private theorem partial_sum {P k : ℕ} (hP : 2 ≤ P) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ P < p) (hc : s.card ≤ 2^(4*(k+1))) :
    (∑ t ∈ s.powerset.erase ∅, wt t) / (4:ℝ)^k ≤
      cost k * (P:ℝ)^(-(1:ℝ)/8) := by
  let u := ∑ p ∈ s, 36 / (p:ℝ)
  have h : (∑ t ∈ s.powerset.erase ∅, wt t) + 1 ≤ Real.exp u := by
    have he : wt ∅ = 1 := by simp [wt]
    rw [← he, sum_erase_add _ _ (mem_powerset.mpr (empty_subset _))]
    unfold wt u
    rw [← prod_one_add, Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have h' : Real.exp u - 1 ≤ Real.exp u * min 1 u := by
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    refine le_min (by linarith) ?_
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht
    linarith
  refine (div_le_div_of_nonneg_right (((le_sub_iff_add_le.mpr h).trans h').trans
    (mul_le_mul (exp_le_envelope (fun p hp => (hs p hp).1) hc)
      (small_factor hP (fun p hp => (hs p hp).2) hc)
      (le_min zero_le_one (sum_nonneg fun _ _ => by positivity))
      (by unfold envelope; positivity))) (by positivity)).trans_eq ?_
  rw [cost, pow_succ, show (4:ℝ) = 2^2 by norm_num, ← pow_mul, two_mul, pow_add]
  field_simp
  ring

private def small (s : Finset ℕ) (k : ℕ) : Finset ℕ :=
  s.filter fun p => orderOf ((2 : ZMod p)^1) ≤ 4^(k+1)

private theorem card_small {P : ℕ} (hP : 2 ≤ P) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ P < p) (k : ℕ) :
    (small s k).card ≤ 2^(4*(k+1)) := by
  have he : 2^(4*(k+1)) = 1 * (4^(k+1))^2 := by
    rw [one_mul, show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [he]
  apply OrderTail.card_le_of_dvd_two_pow _ _ _ (by decide)
  intro p hp
  obtain ⟨hp',ho⟩ := mem_filter.mp hp
  obtain ⟨hpr,hgt⟩ := hs p hp'
  have hn : p ≠ 2 := by omega
  exact ⟨hpr, _, OrderTail.Alg.orderOf_two_pow_pos_of_coprime hpr.ne_zero
    ((Nat.coprime_primes Nat.prime_two hpr).mpr hn.symm) 1, ho,
    OrderTail.dvd_two_pow_mul_orderOf_sub_one 1 hpr hn⟩


private theorem group_est {P : ℕ} (hP : 2 ≤ P) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ P < p) (k : ℕ) :
    (∑ t ∈ (s.powerset.erase ∅).filter (fun t => Nat.log 4 (ord 1 t) = k),
      rate 1 t) ≤ cost k * (P:ℝ)^(-(1:ℝ)/8) := by
  have sub : (s.powerset.erase ∅).filter (fun t => Nat.log 4 (ord 1 t) = k) ⊆
      (small s k).powerset.erase ∅ := by
    intro t ht
    obtain ⟨ht,hk⟩ := mem_filter.mp ht
    obtain ⟨hne,hsub⟩ := mem_erase.mp ht
    have hts := mem_powerset.mp hsub
    refine mem_erase.mpr ⟨hne, mem_powerset.mpr fun p hp => ?_⟩
    have hp2 := (hs p (hts hp)).2
    have hd : p ∣ oddMod t := dvd_prod_of_mem id (mem_erase.mpr ⟨by omega,hp⟩)
    refine mem_filter.mpr ⟨hts hp, ?_⟩
    refine (Nat.le_of_dvd (order_pos 1 (fun p hp => (hs p (hts hp)).1))
      (OrderTail.Alg.orderOf_two_pow_dvd_of_dvd hd 1)).trans ?_
    rw [← hk]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _).le
  refine le_trans ?_ (partial_sum hP (fun p hp => hs p (mem_filter.mp hp).1)
    (card_small hP hs k))
  rw [sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun t _ _ => div_nonneg (wt_nonneg t) (by positivity)))
  refine sum_le_sum fun t ht => ?_
  obtain ⟨ht,hk⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp (mem_erase.mp ht).2
  apply div_le_div_of_nonneg_left (wt_nonneg t) (by positivity)
  rw [← hk]
  exact_mod_cast Nat.pow_log_le_self 4 (order_pos 1 (fun p hp => (hs p (hts hp)).1)).ne'

theorem rough_rate : ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 2 ≤ P →
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ P < p) →
      (∑ t ∈ s.powerset.erase ∅, rate 1 t) ≤ C * (P:ℝ)^(-(1:ℝ)/8) := by
  have hc : ∀ k : ℕ, 0 ≤ cost k := fun k => by unfold cost envelope; positivity
  have h0 : 0 ≤ ∑' k, cost k := tsum_nonneg hc
  refine ⟨1 + ∑' k, cost k, add_pos_of_pos_of_nonneg zero_lt_one h0, ?_⟩
  intro P hP s hs
  let g (t : Finset ℕ) := Nat.log 4 (ord 1 t)
  let V := (s.powerset.erase ∅).image g
  have hv (t : Finset ℕ) (ht : t ∈ s.powerset.erase ∅) : g t ∈ V := mem_image_of_mem g ht
  rw [← sum_fiberwise_of_maps_to hv]
  refine (sum_le_sum fun k _ => group_est hP hs k).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((cost_summable.sum_le_tsum V (fun k _ => hc k)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity)

end Five.AP
