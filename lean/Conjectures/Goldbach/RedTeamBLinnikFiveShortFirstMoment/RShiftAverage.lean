import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SieveMoment
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RArcSteps
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RFiberTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RAlignedSpectrum

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftAverage (Apache-2.0).
Only the sections used by the five-summand argument are included here. -/

/- ShiftRam -/
section

/-! Shifted orthogonality of Ramanujan sums. Summing first over both
divisor lattices turns the assertion into the elementary CRT density in
ShiftSelLift. Two Möbius inversions then remove both divisor sums. -/
noncomputable section
namespace GBLin.ShiftSel
open Finset ArithmeticFunction ShiftDisp LinnikK3Outside.SteppedVariance

private theorem ram_divisors {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (∑ d ∈ q.divisors, (ramSum d x.natAbs:ℝ)) =
      if (q:ℤ) ∣ x then (q:ℝ) else 0 := by
  refine (sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (ramSum d x.natAbs:ℝ))
    (g := fun d => if (d:ℤ) ∣ x then (d:ℝ) else 0)).mpr ?_ q hq
  intro n hn
  have he : (n.gcd x.natAbs).divisors = n.divisors.filter (· ∣ x.natAbs) := by
    ext d
    rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff,
      and_iff_left (Nat.gcd_pos_of_pos_left x.natAbs hn).ne', and_iff_left hn.ne']
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i:ℝ) *
    (if (j:ℤ) ∣ x then (j:ℝ) else 0)), ramSum, he, Int.cast_sum, sum_filter]
  simp only [Int.natCast_dvd, mul_zero, Int.cast_mul, Int.cast_natCast, apply_ite]

private theorem cancel_divisors {T : ℕ} (hT : 0 < T) (f g : ℕ → ℝ)
    (h : ∀ d, d ∣ T → ∑ i ∈ d.divisors, f i = ∑ i ∈ d.divisors, g i) {q : ℕ}
    (hq : q ∣ T) : f q = g q := by
  let F := fun d : ℕ => ∑ i ∈ d.divisors, g i
  have inv (u : ℕ → ℝ) (hu : ∀ d, d ∣ T → ∑ i ∈ d.divisors, u i = F d) :
      (∑ z ∈ q.divisorsAntidiagonal, (moebius z.1:ℝ) * F z.2) = u q :=
    (sum_eq_iff_sum_mul_moebius_eq_on (f := u) (g := F)
      {n | n ∣ T} (fun _ _ hd h' => hd.trans h')).mp
      (fun n _ hn => hu n hn) q (Nat.pos_of_dvd_of_pos hq hT) hq
  exact (inv f h).symm.trans (inv g (fun _ _ => rfl))

private theorem shift_range (T : ℕ) (F : ℤ → ℝ) (hp : ∀ x, F (x+T) = F x) (b : ℤ) :
    (∑ j ∈ range T, F (j+b)) = ∑ j ∈ range T, F j := by
  have step (z : ℤ) :
      (∑ j ∈ range T, F (j+(z+1))) = ∑ j ∈ range T, F (j+z) := by
    have h := sum_range_succ' (fun j : ℕ => F (j+z)) T
    rw [sum_range_succ, add_comm (T:ℤ) z, hp] at h
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
      show ∀ j : ℤ, j+1+z = j+(z+1) by intro j; ring] at h
    exact (add_right_cancel h).symm
  induction b using Int.induction_on with
  | zero => simp
  | succ b ih => exact (step _).trans ih
  | pred b ih => exact (step (-(b:ℤ)-1)).symm.trans (by rw [sub_add_cancel]; exact ih)

private theorem shifted_density {q v T : ℕ} (hT : 0 < T)
    (hqt : q ∣ T) (hvt : v ∣ T) (a b : ℤ) :
    (1/(T:ℝ)) * (∑ j ∈ range T, (if (q:ℤ) ∣ j+a then (q:ℝ) else 0) *
      (if (v:ℤ) ∣ j+b then (v:ℝ) else 0)) =
      if (q.gcd v:ℤ) ∣ a-b then (q.gcd v:ℝ) else 0 := by
  have hq := Nat.pos_of_dvd_of_pos hqt hT
  have hv := Nat.pos_of_dvd_of_pos hvt hT
  let F := fun x : ℤ => if (v:ℤ) ∣ x ∧ (q:ℤ) ∣ x+(a-b) then (1:ℝ) else 0
  have hp (x : ℤ) : F (x+T) = F x := by
    simp only [F, add_right_comm x (T:ℤ), dvd_add_left (Int.natCast_dvd_natCast.mpr hvt),
      dvd_add_left (Int.natCast_dvd_natCast.mpr hqt)]
  have he (j : ℤ) :
      (if (q:ℤ) ∣ j+a then (q:ℝ) else 0) * (if (v:ℤ) ∣ j+b then (v:ℝ) else 0) =
        (v:ℝ)*q * F (j+b) := by
    simp only [F, show j+b+(a-b) = j+a by ring]
    by_cases h : (q:ℤ) ∣ j+a <;> by_cases h' : (v:ℤ) ∣ j+b <;> simp [h, h', mul_comm]
  calc
    _ = (v:ℝ)*q * ((∑ j ∈ range T, F j)/T) := by
      simp_rw [he, ← mul_sum, shift_range T F hp b]
      ring
    _ = (v:ℝ)*q * ShiftSum.density (a-b) v q := by
      rw [density_eq hv hq hT hvt hqt]
    _ = _ := by
      rw [ShiftSum.density, Nat.gcd_comm v q]
      split <;> simp [mul_div_cancel₀, hq.ne', hv.ne']

private theorem double_divisors {q v T : ℕ} (hT : 0 < T)
    (hqt : q ∣ T) (hvt : v ∣ T) (a b : ℤ) :
    (∑ d ∈ q.divisors, ∑ e ∈ v.divisors, (1/(T:ℝ)) *
      (∑ j ∈ range T, (ramSum d ((j:ℤ)+a).natAbs:ℝ) * (ramSum e ((j:ℤ)+b).natAbs:ℝ))) =
    ∑ d ∈ q.divisors, ∑ e ∈ v.divisors,
      if d = e then (ramSum d (a-b).natAbs:ℝ) else 0 := by
  have hq := Nat.pos_of_dvd_of_pos hqt hT
  have hv := Nat.pos_of_dvd_of_pos hvt hT
  have hd : (q.gcd v).divisors = q.divisors.filter (· ∈ v.divisors) := by
    ext d
    rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff,
      and_iff_left (Nat.gcd_pos_of_pos_left v hq).ne', and_iff_left hq.ne', and_iff_left hv.ne']
  calc
    _ = (1/(T:ℝ)) * (∑ j ∈ range T, (∑ d ∈ q.divisors, (ramSum d ((j:ℤ)+a).natAbs:ℝ)) *
        (∑ e ∈ v.divisors, (ramSum e ((j:ℤ)+b).natAbs:ℝ))) := by
      simp only [sum_mul_sum]
      rw [sum_comm (s := range T), mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm (s := range T), mul_sum]
    _ = (∑ d ∈ (q.gcd v).divisors, (ramSum d (a-b).natAbs:ℝ)) := by
      simp_rw [ram_divisors hq, ram_divisors hv, ram_divisors (Nat.gcd_pos_of_pos_left v hq)]
      exact shifted_density hT hqt hvt a b
    _ = _ := by
      rw [hd, sum_filter]
      simp only [sum_ite_eq]

/-- Orthogonality on any common period, without a squarefreeness restriction. -/
theorem ram_pair_dvd {T q v : ℕ} (hT : 0 < T) (hqT : q ∣ T) (hvT : v ∣ T)
    (a b : ℤ) :
    (1/(T:ℝ))*(∑ j ∈ range T, (ramSum q ((j:ℤ)+a).natAbs:ℝ) *
      (ramSum v ((j:ℤ)+b).natAbs:ℝ)) = if q=v then (ramSum q (a-b).natAbs:ℝ) else 0 := by
  refine cancel_divisors hT
    (fun e => (1/(T:ℝ)) * (∑ j ∈ range T, (ramSum q ((j:ℤ)+a).natAbs:ℝ) *
      (ramSum e ((j:ℤ)+b).natAbs:ℝ)))
    (fun e => if q=e then (ramSum q (a-b).natAbs:ℝ) else 0) ?_ hvT
  intro e he
  refine cancel_divisors hT
    (fun k => ∑ i ∈ e.divisors, (1/(T:ℝ)) *
      (∑ j ∈ range T, (ramSum k ((j:ℤ)+a).natAbs:ℝ) * (ramSum i ((j:ℤ)+b).natAbs:ℝ)))
    (fun k => ∑ i ∈ e.divisors, if k=i then (ramSum k (a-b).natAbs:ℝ) else 0) ?_ hqT
  exact fun _ hk => double_divisors hT hk he a b

theorem ram_pair {T q v : ℕ} (hT : 0 < T) (_hq : Squarefree q) (_hv : Squarefree v)
    (hqT : q ∣ T) (hvT : v ∣ T) (a b : ℤ) :
    (1/(T:ℝ))*(∑ j ∈ range T, (ramSum q ((j:ℤ)+a).natAbs:ℝ) *
      (ramSum v ((j:ℤ)+b).natAbs:ℝ)) = if q=v then (ramSum q (a-b).natAbs:ℝ) else 0 :=
  ram_pair_dvd hT hqT hvT a b

private theorem ram_term {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    (moebius q:ℝ) / (q.totient:ℝ) * (ramSum q n:ℝ) =
      ∏ p ∈ q.primeFactors, aloc p n := by
  rw [div_mul_eq_mul_div]
  by_cases hn : n = 0
  · subst n
    have hzero : ramSum q 0 = ramSum q q := by simp [ramSum]
    rw [hzero, pieceA q q (Nat.one_le_iff_ne_zero.mpr hq.ne_zero) hq]
    exact prod_congr rfl fun p hp => by simp [aloc, Nat.dvd_of_mem_primeFactors hp]
  exact pieceA q n (Nat.one_le_iff_ne_zero.mpr hn) hq

private theorem model_product {D : ℕ} (hD : Squarefree D) (n : ℕ) :
    model D n = ∏ p ∈ D.primeFactors, (1 + aloc p n) := by
  classical
  unfold model
  by_cases hn : n.Coprime D
  · rw [ite_eq_left hn, shiftDispRam_totient_of_squarefree hD,
      show (D:ℝ) = ∏ p ∈ D.primeFactors, (p:ℝ) by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hD], ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd : ¬p ∣ n := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hpr,h,Nat.dvd_of_mem_primeFactors hp⟩) hn
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
    rw [aloc, ite_eq_right hd]
    field_simp [sub_ne_zero.mpr hp1.ne']
    ring
  · rw [ite_eq_right hn]
    obtain ⟨p,hpr,hpn,hpD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hpr,hpD,hD.ne_zero⟩)
      (by simp [aloc,hpn])).symm

theorem model_eq_ram {D : ℕ} (hD : Squarefree D) (n : ℕ) :
    model D n = ∑ q ∈ D.divisors, (moebius q:ℝ)/(q.totient:ℝ) * (ramSum q n:ℝ) := by
  rw [model_product hD, prod_one_add]
  symm
  refine sum_nbij' (fun q => q.primeFactors) (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hq) hD.ne_zero)
  · intro S hS
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hS)).trans
      (Nat.prod_primeFactors_dvd D), hD.ne_zero⟩
  · intro q hq
    exact Nat.prod_primeFactors_of_squarefree (hD.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq))
  · intro S hS
    exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)
  · intro q hq
    exact ram_term (hD.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq)) n

end GBLin.ShiftSel

end

end

/- ShiftRamTailOrder -/
section

/-! Weighted reciprocal-order estimates for the Ramanujan tail.
This is the dyadic argument from FiberTailOrder with weight 36/p.
The majorant increases to exp(216) * (4*(k+1))^144 / 2^k. -/

namespace GBLin.ShiftRamTail
open Finset Filter
open GBLin.FiberTail (oddMod ord oddMod_dvd oddMod_coprime)
noncomputable section

def wt (t : Finset ℕ) : ℝ := ∏ p ∈ t, 36 / (p:ℝ)

theorem wt_nonneg (t : Finset ℕ) : 0 ≤ wt t :=
  prod_nonneg fun _ _ => by positivity

theorem order_pos (d : ℕ) {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    0 < ord d t := OrderTail.Alg.orderOf_two_pow_pos_of_coprime
  (oddMod_coprime ht).1.ne' (oddMod_coprime ht).2 d

private theorem product_bound {d : ℕ} (hd : 0 < d) {t : Finset ℕ}
    (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p) ≤ 2 * 2^(d * ord d t) := by
  have he : oddMod t ∣ 2^(d * ord d t) - 1 := by
    apply OrderTail.Alg.dvd_two_pow_sub_one_of_eq_one
    rw [pow_mul]
    exact pow_orderOf_eq_one _
  have hpow : 0 < 2^(d * ord d t) - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by norm_num) (Nat.mul_pos hd (order_pos d ht)).ne')
  have hv := (Nat.le_of_dvd hpow he).trans (Nat.sub_le _ _)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hv)
  by_cases h2 : 2 ∈ t
  · exact le_of_eq (by rw [mul_comm]; exact (prod_erase_mul t id h2).symm)
  · simp only [oddMod, erase_eq_of_notMem h2, two_mul, le_add_iff_nonneg_right, Nat.zero_le]

private def ratio (k : ℕ) : ℝ := Real.exp 216 * (4 * (k+1:ℝ))^144 / 2^k

private theorem ratio_summable : Summable ratio := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 144
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left (Real.exp 216 * 4^144 * 2)
  refine ht.congr fun k => ?_
  rw [ratio, pow_succ, one_div_pow, mul_pow]
  push_cast
  generalize ((k:ℝ)+1)^144 = x
  ring

private theorem euler {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {k : ℕ}
    (hc : s.card ≤ 2^(4*(k+1))) :
    (∏ p ∈ s, (1 + 36 / (p:ℝ))) / (2:ℝ)^k ≤ ratio k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hv := OrderTail.sum_inv_prime_le_of_card_le s _ hs hc (by omega)
  have he : (∑ p ∈ s, 36 / (p:ℝ)) ≤ 216 + (144:ℕ) * Real.log (4 * (k+1:ℝ)) := by
    have hv' := mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 36)
    rw [Finset.mul_sum] at hv'
    simp only [mul_one_div] at hv'
    push_cast at hv' ⊢
    linarith
  refine le_trans ?_ ((Real.exp_le_exp.mpr he).trans_eq ?_)
  · rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
      rw [add_comm]
      exact Real.add_one_le_exp _
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

theorem endpoint {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → s.card ≤ m^4 →
      (∑ t ∈ s.powerset, wt t / (m:ℝ)) ≤ ε := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ratio_summable.tendsto_atTop_zero.eventually_le_const hε)
  filter_upwards [eventually_ge_atTop (2^K)] with m hm
  intro s hs hc
  have hl : K ≤ Nat.log 2 m := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hm
  have hm' : m ≠ 0 := (lt_of_lt_of_le (by positivity) hm).ne'
  have he : s.card ≤ 2^(4*(Nat.log 2 m + 1)) := by
    rw [mul_comm 4, pow_mul]
    exact hc.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le 4)
  unfold wt
  rw [← sum_div, ← prod_one_add]
  refine le_trans ?_ ((euler hs he).trans (hK _ hl))
  exact div_le_div_of_nonneg_left (prod_nonneg (fun _ _ => by positivity))
    (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hm')

private def single (d p : ℕ) : ℕ := if p = 2 then 1 else orderOf ((2 : ZMod p)^d)

private theorem single_dvd (d : ℕ) (t : Finset ℕ) (p : ℕ) (hp : p ∈ t) :
    single d p ∣ ord d t := by
  unfold single
  split
  · exact one_dvd _
  · rename_i h
    exact OrderTail.Alg.orderOf_two_pow_dvd_of_dvd
      (dvd_prod_of_mem id (mem_erase.mpr ⟨h, hp⟩)) d

private theorem card_small {d k : ℕ} (hd : 0 < d) (hk : d ≤ k)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (s.filter (fun p => single d p ≤ 2^(k+1))).card ≤ 2^(4*(k+1)) := by
  let S := s.filter (fun p => single d p ≤ 2^(k+1))
  have hc : (S.erase 2).card ≤ d * (2^(k+1))^2 := by
    refine OrderTail.card_le_of_dvd_two_pow d _ _ hd ?_
    intro p hp
    obtain ⟨hp2,hpS⟩ := mem_erase.mp hp
    obtain ⟨hp', hh⟩ := mem_filter.mp hpS
    have hpr := hs p hp'
    rw [single, ite_eq_right hp2] at hh
    exact ⟨hpr, _, OrderTail.Alg.orderOf_two_pow_pos_of_coprime hpr.ne_zero
      ((Nat.coprime_primes Nat.prime_two hpr).mpr hp2.symm) d, hh,
      OrderTail.dvd_two_pow_mul_orderOf_sub_one d hpr hp2⟩
  have hb : S.card ≤ (S.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ S
    · exact (card_erase_add_one h2).symm.le
    · rw [erase_eq_of_notMem h2]
      omega
  calc
    _ ≤ d * (2^(k+1))^2 + 1 := hb.trans (Nat.add_le_add_right hc _)
    _ ≤ 2^(k+1) * (2^(k+1))^2 := by
      have hd' : d + 1 ≤ 2^(k+1) := (Nat.succ_le_succ hk).trans Nat.lt_two_pow_self.le
      have hx := Nat.mul_le_mul_right ((2^(k+1))^2) hd'
      rw [add_mul, one_mul] at hx
      exact le_trans (Nat.add_le_add_left (by exact Nat.one_le_pow _ _ (by positivity) : 1 ≤ (2^(k+1))^2) _) hx
    _ ≤ 2^(4*(k+1)) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem order_tail {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ t ∈ s.powerset.filter (fun t => Y < ∏ p ∈ t, p),
        wt t / (ord d t:ℝ)) ≤ ε := by
  obtain ⟨J,hJd,hJ⟩ := ((eventually_ge_atTop d).and
    ((tendsto_sum_nat_add ratio).eventually_le_const hε)).exists
  refine ⟨2*2^(d*2^J), by exact Nat.mul_pos (by norm_num) (by positivity), fun s hs => ?_⟩
  let T (k : ℕ) := 2^(k + J)
  let K := ord d s
  have ht (t : Finset ℕ) (h : t ⊆ s) : ∀ p ∈ t, p.Prime := fun p hp => hs p (h hp)
  have hm : Monotone T := fun i j hij =>
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hij _)
  have hK (t : Finset ℕ) (h : t ⊆ s) : ord d t ≤ T K := by
    have hh : oddMod t ∣ oddMod s :=
      prod_dvd_prod_of_subset _ _ id (erase_subset_erase 2 h)
    have hl := Nat.le_of_dvd (order_pos d hs)
      (OrderTail.Alg.orderOf_two_pow_dvd_of_dvd hh d)
    exact hl.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right K J)))
  have hu := OrderTail.tail_bound s (fun p => 36 / (p:ℝ)) (single d) (ord d) T K
    (fun _ _ => by positivity) (fun t h => order_pos d (ht t h))
    (fun t _ p hp => single_dvd d t p hp) hm (by unfold T; positivity) hK
  refine le_trans ?_ (hu.trans (le_trans ?_ hJ))
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
      div_nonneg (wt_nonneg t) (Nat.cast_nonneg _))
    intro t ht'
    obtain ⟨htp, htq⟩ := mem_filter.mp ht'
    refine mem_filter.mpr ⟨htp, ?_⟩
    change 2^(0+J) < ord d t
    rw [zero_add]
    by_contra! hg
    exact (not_lt_of_ge ((product_bound hd (ht t (mem_powerset.mp htp))).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hg))))) htq
  · refine le_trans ?_ (((summable_nat_add_iff J).mpr ratio_summable).sum_le_tsum
      (range K) (fun k _ => by unfold ratio; positivity))
    refine sum_le_sum fun k _ => ?_
    unfold T
    rw [show k+1+J = k+J+1 by omega, Nat.cast_pow, Nat.cast_ofNat]
    exact euler (fun p hp => hs p (mem_filter.mp hp).1) (card_small hd (by omega) hs)

def rate (d : ℕ) (t : Finset ℕ) : ℝ := wt t / (ord d t:ℝ)

theorem rate_nn (d : ℕ) (t : Finset ℕ) : 0 ≤ rate d t :=
  div_nonneg (wt_nonneg t) (Nat.cast_nonneg _)

theorem rate_total {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ t ∈ s.powerset, rate d t) ≤ C := by
  obtain ⟨Y,_,hY⟩ := order_tail hd zero_lt_one
  refine ⟨1 + ∑ t ∈ (range (Y+1)).powerset, rate d t, add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => rate_nn _ _), ?_⟩
  intro s hs
  rw [← sum_filter_add_sum_filter_not s.powerset (fun t => Y < ∏ p ∈ t, p)]
  refine add_le_add (hY s hs) (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => rate_nn _ _))
  intro t ht
  obtain ⟨htp,htq⟩ := mem_filter.mp ht
  refine mem_powerset.mpr fun p hp => mem_range.mpr (Nat.lt_succ_of_le ?_)
  exact (Nat.le_of_dvd (prod_pos (fun u hu => (hs u (mem_powerset.mp htp hu)).pos))
    (dvd_prod_of_mem id hp)).trans (le_of_not_gt htq)

theorem wt_div_le_rate (d : ℕ) {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    wt t / ((∏ p ∈ t, p : ℕ):ℝ) ≤ rate d t := by
  have : NeZero (oddMod t) := ⟨(oddMod_coprime ht).1.ne'⟩
  have he : ord d t ≤ oddMod t := by
    unfold ord
    simpa only [ZMod.card] using (orderOf_le_card_univ (x := ((2:ZMod (oddMod t))^d)))
  exact div_le_div_of_nonneg_left (wt_nonneg t) (Nat.cast_pos.mpr (order_pos d ht))
    (Nat.cast_le.mpr (he.trans (Nat.le_of_dvd (prod_pos fun p hp => (ht p hp).pos)
      (oddMod_dvd _))))

end
end GBLin.ShiftRamTail

end

/- ShiftRamTailPoint -/
section

/-! Split a squarefree modulus at the primes dividing the nonzero shift.
On the complementary set, the extra inverse product can be replaced by
an inverse multiplicative order, giving the same majorant on both sides. -/

namespace GBLin.ShiftRamTail
open Finset ShiftDisp
open GBLin.FiberTail (oddMod ord oddMod_dvd oddMod_coprime)
open scoped Classical BigOperators
noncomputable section

def terms (s : Finset ℕ) (Y : ℕ) := s.powerset.filter (fun t => Y < ∏ p ∈ t, p)

def hit (t : Finset ℕ) (z : ℤ) : ℝ :=
  wt t * if oddMod t ∣ z.natAbs then 1 else 0

theorem hit_nn (t : Finset ℕ) (z : ℤ) : 0 ≤ hit t z :=
  mul_nonneg (wt_nonneg _) (by split <;> norm_num)

private def parts (n q : ℕ) := (q.primeFactors ∩ n.primeFactors, q.primeFactors \ n.primeFactors)

private theorem parts_prod (n : ℕ) {q : ℕ} (hs : Squarefree q) :
    (∏ p ∈ (parts n q).1, p) * (∏ p ∈ (parts n q).2, p) = q := by
  unfold parts
  exact (prod_inter_mul_prod_sdiff q.primeFactors n.primeFactors id).trans
    (Nat.prod_primeFactors_of_squarefree hs)

private theorem ram_le {n q : ℕ} (hn : n ≠ 0) (hs : Squarefree q) :
    |(ramSum q n : ℝ)| ≤ ((∏ p ∈ (parts n q).1, p : ℕ):ℝ) := by
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  have hu : (parts n q).1 = (Nat.gcd q n).primeFactors :=
    (Nat.primeFactors_gcd hs.ne_zero hn).symm
  rw [← one_mul |(ramSum q n : ℝ)|, ← hμ, ← abs_mul, shiftDispRam_moebius_mul_ramSum hs,
    shiftDispRam_sum_moebius_mul_self (Nat.gcd_ne_zero_left hs.ne_zero), hu,
    Finset.abs_prod, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem ram_term (d : ℕ) {z : ℤ} (hz : z ≠ 0) {q : ℕ} (hs : Squarefree q) :
    (9:ℝ)^q.primeFactors.card / (q.totient:ℝ)^2 * |(ramSum q z.natAbs:ℝ)| ≤
      hit (parts z.natAbs q).1 z * rate d (parts z.natAbs q).2 := by
  let t := (parts z.natAbs q).1
  let u := (parts z.natAbs q).2
  have hu : ∀ p ∈ u, p.Prime := fun _ hp =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have he : oddMod t ∣ z.natAbs := (oddMod_dvd t).trans
    ((prod_dvd_prod_of_subset t z.natAbs.primeFactors id inter_subset_right).trans
      (Nat.prod_primeFactors_dvd _))
  have hp : ((∏ p ∈ t, p : ℕ):ℝ) * ((∏ p ∈ u, p : ℕ):ℝ) = q := by
    exact_mod_cast parts_prod z.natAbs hs
  have hwt : (9:ℝ)^q.primeFactors.card * ((q:ℝ) / (q.totient:ℝ)^2) ≤ wt t * wt u := by
    refine (mul_le_mul_of_nonneg_left (FiberTail.weight_le hs) (by positivity)).trans_eq ?_
    have hh : wt t * wt u = wt q.primeFactors :=
      prod_inter_mul_prod_sdiff q.primeFactors z.natAbs.primeFactors (fun p => 36 / (p:ℝ))
    rw [hh, wt, pow_card_mul_prod]
    exact prod_congr rfl fun p _ => by ring
  rw [hit, ite_eq_left he, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wt_div_le_rate d hu) (wt_nonneg t))
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (prod_pos fun p hp => (hu p hp).pos))]
  refine le_trans ?_ hwt
  have hr := mul_le_mul_of_nonneg_right (ram_le (mt Int.natAbs_eq_zero.mp hz) hs)
    (show (0:ℝ) ≤ ((∏ p ∈ u, p : ℕ):ℝ) by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hr.trans_eq hp) (by positivity)).trans_eq ?_
  ring

def tail (R Y : ℕ) (z : ℤ) : ℝ :=
  if z = 0 then 0 else
    ∑ q ∈ (Icc 1 R).filter (fun q => Squarefree q ∧ Y < q),
      (9:ℝ)^q.primeFactors.card / (q.totient:ℝ)^2 * |(ramSum q z.natAbs:ℝ)|

theorem point {s : Finset ℕ} {z : ℤ} (hs : z.natAbs.primeFactors ⊆ s) (d R Y : ℕ) :
    tail R (Y^2) z ≤
    (∑ t ∈ terms s Y, hit t z) * (∑ u ∈ (Nat.primesLE R).powerset, rate d u) +
    (∑ t ∈ s.powerset, hit t z) * (∑ u ∈ terms (Nat.primesLE R) Y, rate d u) := by
  unfold tail
  split
  · exact add_nonneg (mul_nonneg (sum_nonneg fun _ _ => hit_nn _ _)
      (sum_nonneg fun _ _ => rate_nn _ _))
      (mul_nonneg (sum_nonneg fun _ _ => hit_nn _ _) (sum_nonneg fun _ _ => rate_nn _ _))
  rename_i hz
  let S := (Icc 1 R).filter (fun q => Squarefree q ∧ Y^2 < q)
  let A := terms s Y ×ˢ (Nat.primesLE R).powerset
  let B := s.powerset ×ˢ terms (Nat.primesLE R) Y
  let F := fun v : Finset ℕ × Finset ℕ => hit v.1 z * rate d v.2
  have hn (v : Finset ℕ × Finset ℕ) : 0 ≤ F v := mul_nonneg (hit_nn _ _) (rate_nn _ _)
  have hi : Set.InjOn (parts z.natAbs) S := by
    intro q hq r hr he
    have e := parts_prod z.natAbs (mem_filter.mp hq).2.1
    rw [he] at e
    exact e.symm.trans (parts_prod z.natAbs (mem_filter.mp hr).2.1)
  have sub : S.image (parts z.natAbs) ⊆ A ∪ B := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨hqr,hsq,hy⟩ := mem_filter.mp hq
    have ht : (parts z.natAbs q).1 ∈ s.powerset :=
      mem_powerset.mpr (Subset.trans inter_subset_right hs)
    have hu : (parts z.natAbs q).2 ∈ (Nat.primesLE R).powerset := by
      refine mem_powerset.mpr fun p hp => ?_
      have hp' := (mem_sdiff.mp hp).1
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hqr).1
        (Nat.dvd_of_mem_primeFactors hp')).trans (mem_Icc.mp hqr).2,
        Nat.prime_of_mem_primeFactors hp'⟩
    by_cases he : Y < ∏ p ∈ (parts z.natAbs q).1, p
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨ht,he⟩, hu⟩)
    refine mem_union_right _ (mem_product.mpr ⟨ht, mem_filter.mpr ⟨hu, ?_⟩⟩)
    by_contra! h
    apply hy.not_ge
    rw [← parts_prod z.natAbs hsq, sq]
    exact Nat.mul_le_mul (le_of_not_gt he) h
  have hu : (∑ v ∈ A ∪ B, F v) ≤ (∑ v ∈ A, F v) + ∑ v ∈ B, F v := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hn _)).trans
    (hu.trans_eq ?_))
  · rw [sum_image hi]
    exact sum_le_sum fun _ hq => ram_term d hz (mem_filter.mp hq).2.1
  · simp only [A, B, F, sum_product, sum_mul_sum]

end
end GBLin.ShiftRamTail

end

/- ShiftLocalDefs -/
section

/-! #2753, `selberg.md` §5, equation (6), first half: definitions for the fixed-local
Fourier coefficient of `GBLin.ShiftSel.F`, and the interface statements of its pieces.

Sets of primes `T ⊆ primesLE R` index the squarefree moduli `q = ∏ T`.
`aloc p n = a_p(n)` satisfies `a_p ^ 2 = alp p + bet p * a_p` with
`alp p = 1/(p-1)` and `bet p = -(p-2)/(p-1)`. The coefficient of `∏_{p ∈ Q} a_p` in
`B(n)^2` is `setCoeff u R Q`: for each prime outside `Q` both sides contain it or not
(common part `t`, weight `∏_{p∈t} alp p`); each prime of `Q` lies on both sides
(set `E`, weight `bet p`), only on the left (set `A`) or only on the right. -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel

/-- Set weight `U(T) = u((∑_{p ∈ T} log p) / log R)`. -/
def setWt (u : ℝ → ℝ) (R : ℕ) (T : Finset ℕ) : ℝ :=
  u ((∑ p ∈ T, Real.log (p : ℝ)) / Real.log R)

/-- `alp p = 1/(p-1)`: the constant part of `a_p ^ 2`. -/
def alp (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

/-- `bet p = -(p-2)/(p-1)`: the linear part of `a_p ^ 2`. -/
def bet (p : ℕ) : ℝ := -((p : ℝ) - 2) / ((p : ℝ) - 1)

/-- Abstract coefficient of `∏_{p ∈ Q} a p` in the product of the subset sums
`∑_{T ⊆ P} U T ∏_{p∈T} a p` and `∑_{T ⊆ P} V T ∏_{p∈T} a p`, when `a p ^ 2 = α p + β p * a p`.
Left set `t ∪ E ∪ A`, right set `t ∪ (Q \ A)`. -/
def pairCoeff (P Q : Finset ℕ) (α β : ℕ → ℝ) (U V : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
    (∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))

/-- Coefficient of `∏_{p ∈ Q} aloc p n` in `Bsum u R n ^ 2`. -/
def setCoeff (u : ℝ → ℝ) (R : ℕ) (Q : Finset ℕ) : ℝ :=
  pairCoeff (Nat.primesLE R) Q alp bet (setWt u R) (setWt u R)

/-- Fixed-local Fourier coefficient of `F u R` at the modulus `q`
(zero unless `q` is squarefree). -/
def localCoeff (u : ℝ → ℝ) (R q : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ) * setCoeff u R q.primeFactors /
    G u R 2

/-- (S) Square expansion of a subset sum, given `a p ^ 2 = α p + β p * a p`. -/
def PairExpand : Prop :=
  ∀ (P : Finset ℕ) (a α β : ℕ → ℝ), (∀ p ∈ P, a p ^ 2 = α p + β p * a p) →
    ∀ U V : Finset ℕ → ℝ,
      (∑ T ∈ P.powerset, U T * ∏ p ∈ T, a p) * (∑ T ∈ P.powerset, V T * ∏ p ∈ T, a p) =
        ∑ Q ∈ P.powerset, pairCoeff P Q α β U V * ∏ p ∈ Q, a p

/-- (R1) Ramanujan factorisation for squarefree `q`, including `n = 0`. -/
def RamAll : Prop :=
  ∀ q n : ℕ, Squarefree q →
    (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, aloc p n

/-- (R2) `Bsum` and `G` as subset sums over the primes `≤ R`. -/
def SetForms : Prop :=
  ∀ (u : ℝ → ℝ) (R : ℕ), 2 ≤ R → (∀ x : ℝ, 1 ≤ x → u x = 0) →
    (∀ n : ℕ, Bsum u R n = ∑ T ∈ (Nat.primesLE R).powerset, setWt u R T * ∏ p ∈ T, aloc p n) ∧
    G u R 2 = ∑ T ∈ (Nat.primesLE R).powerset, (∏ p ∈ T, alp p) * setWt u R T ^ 2

/-- (R3) Reindex the squarefree moduli `q ≤ R ^ 2` by sets of primes `≤ R`. -/
def CoeffReindex : Prop :=
  ∀ (u : ℝ → ℝ) (R : ℕ), 2 ≤ R → (∀ x : ℝ, 1 ≤ x → u x = 0) → ∀ f : Finset ℕ → ℝ,
    ∑ q ∈ (Icc 1 (R ^ 2)).filter Squarefree, setCoeff u R q.primeFactors * f q.primeFactors =
      ∑ Q ∈ (Nat.primesLE R).powerset, setCoeff u R Q * f Q

/-- (L) Level: `G u R 2 ≥ 0.98 log R` for all large `R`. -/
def LevelLower : Prop :=
  ∀ u : ℝ → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
    (∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1) →
      ∀ᶠ R : ℕ in Filter.atTop, (0.98 : ℝ) * Real.log R ≤ G u R 2

/-- (P1) Size bound of the abstract coefficient. -/
def PairBound : Prop :=
  ∀ (P Q : Finset ℕ) (α β : ℕ → ℝ), (∀ p ∈ P, 0 ≤ α p) → (∀ p ∈ Q, |β p| ≤ 1) →
    ∀ U V : Finset ℕ → ℝ, (∀ T, |U T| ≤ 1) → (∀ T, |V T| ≤ 1) →
      |pairCoeff P Q α β U V| ≤ 3 ^ Q.card * ∏ p ∈ P, (1 + α p)

/-- (P2) Comparison of the abstract coefficient with the diagonal sum, when `U` moves by
at most `ε` under adjoining a subset of `Q`. -/
def PairNear : Prop :=
  ∀ (P Q : Finset ℕ), Q ⊆ P → ∀ α β : ℕ → ℝ, (∀ p ∈ P, 0 ≤ α p) → (∀ p ∈ Q, |β p| ≤ 1) →
    (∀ p ∈ Q, 2 + β p = 1 + α p) → ∀ U : Finset ℕ → ℝ, (∀ T, |U T| ≤ 1) → ∀ ε : ℝ,
      (∀ t ∈ (P \ Q).powerset, ∀ S ∈ Q.powerset, |U (t ∪ S) - U t| ≤ ε) →
        |pairCoeff P Q α β U U - ∑ T ∈ P.powerset, (∏ p ∈ T, α p) * U T ^ 2| ≤
          (3 ^ Q.card + ∏ p ∈ Q, (1 + α p)) * (2 * ε) * ∏ p ∈ P, (1 + α p)

/-- (W) Lipschitz control of the set weight. -/
def SetWtLip : Prop :=
  ∀ (u : ℝ → ℝ) (L : ℝ), (∀ x y, |u x - u y| ≤ L * |x - y|) → ∀ R : ℕ, 2 ≤ R →
    ∀ t S : Finset ℕ, Disjoint t S → (∀ p ∈ S, 1 ≤ p) →
      |setWt u R (t ∪ S) - setWt u R t| ≤ L * (∑ p ∈ S, Real.log (p : ℝ)) / Real.log R

end GBLin.ShiftSel

end

end

/- ShiftRamEnergyCore -/
section

/-!
Diagonalization on an arbitrary common period. Orthogonality first
combines the two Ramanujan expansions into one sum over the modulus.
The average over translates then has only the difference of the shifts
as its argument. We retain the exact diagonal, including coincidences
of distinct ordered pairs.
-/

noncomputable section
namespace GBLin.ShiftSel.RamEnergy
open Finset ArithmeticFunction ShiftDisp LinnikK3Outside.SteppedVariance
open scoped BigOperators

def corr (T : ℕ) (g : ℤ → ℝ) (a b : ℤ) : ℝ :=
  (1/(T:ℝ)) * (∑ j ∈ range T, g (j+a) * g (j+b))

theorem diagonalize {T : ℕ} (hT : 0 < T) {S : Finset ℕ} (hp : ∀ q ∈ S, q ∣ T)
    (w : ℕ → ℝ) {g : ℤ → ℝ} (he : ∀ x, g x = ∑ q ∈ S, w q * (ramSum q x.natAbs:ℝ))
    (a b : ℤ) :
    corr T g a b = ∑ q ∈ S, (w q)^2 * (ramSum q (a-b).natAbs:ℝ) := by
  unfold corr
  simp_rw [he, sum_mul_sum]
  rw [sum_comm (s := range T), mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm (s := range T), mul_sum]
  have term (v : ℕ) (hv : v ∈ S) :
      (1/(T:ℝ)) * (∑ j ∈ range T, w q * (ramSum q ((j:ℤ)+a).natAbs:ℝ) *
        (w v * (ramSum v ((j:ℤ)+b).natAbs:ℝ))) =
      w q * w v * (if q = v then (ramSum q (a-b).natAbs:ℝ) else 0) := by
    simp_rw [mul_mul_mul_comm (w q) _ (w v)]
    rw [← mul_sum, mul_left_comm, ram_pair_dvd hT (hp q hq) (hp v hv)]
  rw [sum_eq_single_of_mem q hq, term q hq, ite_eq_left rfl, sq]
  intro v hv hvq
  rw [term v hv, ite_eq_right (Ne.symm hvq), mul_zero]

end GBLin.ShiftSel.RamEnergy

end

end
