import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SieveMoment
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.FiberTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AlignedSpectrum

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

/- ShiftRamTail -/
section

/-! A tail bound uniform in the cutoff on the nonzero dyadic differences.
Only primes on the divisibility side incur the incomplete-period error.
Their number, summed over possible differences for a fixed translate, is at
most m⁴, so this error is negligible even for arbitrarily large cutoffs. -/

namespace GBLin
open Finset Filter
open scoped Classical BigOperators

namespace ShiftRamTail
open GBLin.FiberTail (oddMod_coprime)

/-- The dyadic size argument and elementary prime count are adapted from
TupleShift.size and TupleShiftEuler.prime_count in this project. -/
private theorem prime_count {d m a b : ℕ} (hm : d+2 ≤ m) (ha : a ≤ d) (hb : b ≤ d)
    (x y : Fin m × Fin m) :
    (tupleShift d a b x - tupleShift d a b y).natAbs.primeFactors.card ≤ m^2 := by
  let z := (tupleShift d a b x - tupleShift d a b y).natAbs
  have hv (i : Fin m) (c : ℕ) (hc : c ≤ d) :
      ((2:ℤ)^(c+d*i.val)).natAbs ≤ 2^(d*m) := by
    have he : c+d*i.val ≤ d*m := by
      have hl := Nat.mul_le_mul_left d (show i.val+1 ≤ m from i.isLt)
      rw [mul_add, mul_one] at hl
      omega
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hp (t : Fin m × Fin m) : (tupleShift d a b t).natAbs ≤ 2^(d*m+1) := by
    rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hv t.1 a ha) (hv t.2 b hb))
  have hz : z ≤ 2^(m^2) := by
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hp x) (hp y)).trans ?_)
    rw [← mul_two, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hl := Nat.mul_le_mul_right m hm
    rw [add_mul, ← sq] at hl
    omega
  change z.primeFactors.card ≤ m^2
  by_cases hz0 : z = 0
  · simp [hz0]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (pow_card_le_prod z.primeFactors id 2 (fun p h =>
    (Nat.prime_of_mem_primeFactors h).two_le)).trans ?_
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) (Nat.prod_primeFactors_dvd z)).trans hz

private theorem hit_avg {m : ℕ} (hm : 0 < m) (d a b : ℕ) (z : ℤ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {T : Finset (Finset ℕ)} (ht : T ⊆ s.powerset) :
    (𝔼 j : Fin m × Fin m, ∑ t ∈ T, hit t (tupleShift d a b j - z)) ≤
      (∑ t ∈ T, rate d t) + ∑ t ∈ s.powerset, wt t / (m:ℝ) := by
  rw [expect_sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ht
    (fun t _ _ => div_nonneg (wt_nonneg t) (Nat.cast_nonneg _))))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t h => ?_
  obtain ⟨hq,hc⟩ := oddMod_coprime (t := t) (fun p hp => hs p (mem_powerset.mp (ht h) hp))
  unfold hit
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (TupleShift.divisibility hm hq hc d a b z)
    (wt_nonneg t)).trans_eq ?_
  rw [mul_add, mul_one_div, mul_one_div]
  rfl

theorem finite {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, a ≤ d → b ≤ d →
      ∀ i : Fin m × Fin m, ∀ R : ℕ,
        (𝔼 j : Fin m × Fin m, tail R Y (tupleShift d a b j - tupleShift d a b i)) ≤ ε := by
  obtain ⟨C,hC,hC'⟩ := rate_total hd
  let δ := ε / (4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hY'⟩ := order_tail hd hδ
  refine ⟨Y^2, Nat.one_le_pow _ _ hY, ?_⟩
  filter_upwards [eventually_ge_atTop (d+2), endpoint (lt_min hδ hC)] with m hm hm'
  intro a b ha hb i R
  let S (j : Fin m × Fin m) := (tupleShift d a b j - tupleShift d a b i).natAbs.primeFactors
  let s := univ.biUnion S
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hj
  have hc : s.card ≤ m^4 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun j _ => prime_count hm ha hb j i)).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    ring
  have hm0 : 0 < m := by omega
  have hR (p : ℕ) (hp : p ∈ Nat.primesLE R) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have he := le_min_iff.mp (hm' s hs hc)
  have hf := (hit_avg hm0 d a b (tupleShift d a b i) hs
    (show terms s Y ⊆ s.powerset from filter_subset _ _)).trans
      (add_le_add (hY' s hs) he.1)
  have hg := (hit_avg hm0 d a b (tupleShift d a b i) hs (Subset.refl s.powerset)).trans
    (add_le_add (hC' s hs) he.2)
  refine le_trans (expect_le_expect fun j _ => point
    (show S j ⊆ s from fun _ hx => mem_biUnion.mpr ⟨j, mem_univ j, hx⟩) d R Y) ?_
  rw [expect_add_distrib, ← expect_mul, ← expect_mul]
  refine (add_le_add (mul_le_mul hf (hC' _ hR) (sum_nonneg fun _ _ => rate_nn _ _)
    (by positivity)) (mul_le_mul hg (hY' _ hR) (sum_nonneg fun _ _ => rate_nn _ _)
    (by positivity))).trans_eq ?_
  unfold δ
  field_simp
  ring

end ShiftRamTail

theorem shift_ram_tail {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, a ≤ d → b ≤ d →
      ∀ i : Fin m × Fin m, ∀ R : ℕ,
      (𝔼 j : Fin m × Fin m,
        let Δ := tupleShift d a b j - tupleShift d a b i
        if Δ = 0 then 0 else
          ∑ q ∈ (Icc 1 R).filter (fun q => Squarefree q ∧ Y < q),
            (9:ℝ)^q.primeFactors.card / (q.totient:ℝ)^2 *
              |(ShiftDisp.ramSum q Δ.natAbs : ℝ)|) ≤ ε :=
  ShiftRamTail.finite hd hε

end GBLin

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

def modes (R : ℕ) := (Icc 1 (R^2)).filter Squarefree

def diff (u : ℝ → ℝ) (R D : ℕ) (x : ℤ) : ℝ :=
  F u R x - model D x.natAbs

def coeff (u : ℝ → ℝ) (R D q : ℕ) : ℝ :=
  localCoeff u R q - (if q ∣ D then (moebius q:ℝ) / q.totient else 0)

def kernel (u : ℝ → ℝ) (R D : ℕ) (z : ℤ) : ℝ :=
  ∑ q ∈ modes R, (coeff u R D q)^2 * (ramSum q z.natAbs:ℝ)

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

variable {u : ℝ → ℝ} {R D T : ℕ}

theorem expand (hD : Squarefree D) (hDR : D ≤ R^2)
    (hA : ∀ x : ℤ, F u R x = ∑ q ∈ (Icc 1 (R^2)).filter Squarefree,
      localCoeff u R q * (ramSum q x.natAbs:ℝ)) (x : ℤ) :
    diff u R D x = ∑ q ∈ modes R, coeff u R D q * (ramSum q x.natAbs:ℝ) := by
  have he : (modes R).filter (· ∣ D) = D.divisors := by
    ext q
    rw [modes, mem_filter, mem_filter, mem_Icc, Nat.mem_divisors, and_iff_left hD.ne_zero]
    refine ⟨fun h => h.2,fun h => ⟨⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hD.ne_zero),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD.ne_zero) h).trans hDR⟩,
      hD.squarefree_of_dvd h⟩,h⟩⟩
  simp only [diff, hA, model_eq_ram hD, ← he, sum_filter, coeff, sub_mul, sum_sub_distrib,
    ite_mul, zero_mul]
  rw [← sum_filter]
  rfl

theorem corr_eq (hT : 0 < T) (ht : ∀ q ∈ Icc 1 (R^2), q ∣ T)
    (hD : Squarefree D) (hDR : D ≤ R^2)
    (hA : ∀ x : ℤ, F u R x = ∑ q ∈ (Icc 1 (R^2)).filter Squarefree,
      localCoeff u R q * (ramSum q x.natAbs:ℝ)) (a b : ℤ) :
    corr T (diff u R D) a b = kernel u R D (a-b) :=
  diagonalize hT (S := modes R) (fun q hq => ht q (mem_filter.mp hq).1)
    (coeff u R D) (expand hD hDR hA) a b

theorem kernel_zero {g : ℤ → ℝ} {T : ℕ} {K : ℤ → ℝ}
    (hk : ∀ a b, corr T g a b = K (a-b)) :
    K 0 = (1/(T:ℝ)) * (∑ j ∈ range T, (g j)^2) := by
  simpa only [corr, add_zero, sub_zero, sq] using (hk 0 0).symm

theorem energy_eq {ι : Type} [Fintype ι] {g : ℤ → ℝ} {T : ℕ} {K : ℤ → ℝ}
    (hk : ∀ a b, corr T g a b = K (a-b)) (h : ι → ℤ) (c : ℤ) :
    (1/(T:ℝ)) * (∑ j ∈ range T, (𝔼 i, g ((j:ℤ)+c-h i))^2) =
      𝔼 i, 𝔼 k, K (h k-h i) := by
  have he (i k : ι) : K (h k-h i) = corr T g (c-h i) (c-h k) := by
    rw [hk, sub_sub_sub_cancel_left]
  simp only [he, corr, ← add_sub_assoc, expect_sum_comm, ← mul_expect, sq, expect_mul_expect]


/-- Coincident shifts contribute the diagonal energy times the atom
bound, even when the two ordered pairs of indices are different. -/
theorem kernel_bound {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (a b : ℕ)
    {K tail : ℤ → ℝ} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hn : 0 ≤ K 0) (hdg : 2/(m:ℝ)^2 * K 0 ≤ ε/3)
    (hof : ∀ z : ℤ, z ≠ 0 → K z ≤ ε/3 + A * tail z)
    (htz : tail 0 = 0)
    (ht : ∀ i : Fin m × Fin m,
      (𝔼 j : Fin m × Fin m, tail (tupleShift d a b j - tupleShift d a b i)) ≤ (ε/3) / A) :
    (𝔼 i : Fin m × Fin m, 𝔼 j : Fin m × Fin m,
      K (tupleShift d a b j - tupleShift d a b i)) ≤ ε := by
  let : NeZero m := ⟨hm.ne'⟩
  let h := fun i : Fin m × Fin m => tupleShift d a b i
  have hp (i j : Fin m × Fin m) : K (h j - h i) ≤
      (if h j = h i then (1:ℝ) else 0) * K 0 + (ε/3 + A * tail (h j - h i)) := by
    by_cases e : h j = h i
    · rw [e, sub_self, htz, ite_eq_left rfl]
      linarith
    rw [ite_eq_right e, zero_mul, zero_add]
    exact hof _ (sub_ne_zero.mpr e)
  suffices H : ∀ i : Fin m × Fin m,
      (𝔼 j : Fin m × Fin m, K (h j - h i)) ≤ ε from
    (expect_le_expect (fun i _ => H i)).trans_eq (Fintype.expect_const _)
  intro i
  refine (expect_le_expect fun j _ => hp i j).trans ?_
  rw [expect_add_distrib, ← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have hu := (mul_le_mul_of_nonneg_right (tupleShift_atom hd hm a b i) hn).trans hdg
  have hv := (mul_le_mul_of_nonneg_left (ht i) hA.le).trans_eq (mul_div_cancel₀ _ hA.ne')
  exact (add_le_add hu (add_le_add le_rfl hv)).trans_eq (by ring)

end GBLin.ShiftSel.RamEnergy

end

end

/- ShiftWeightDefs -/
section

/-! The smoothed interval correlation and its complete-period counterpart. -/

noncomputable section
open MeasureTheory Finset GBLin.ShiftSel
open scoped SchwartzMap
namespace GBLin.ShiftWeight

structure Window (w : 𝓢(ℝ,ℂ)) (L : ℝ) : Prop where
  size : 1 ≤ L
  support : ∀ x, w x ≠ 0 → |x| ≤ 2
  real : ∀ x, ((w x).re:ℂ) = w x
  nn : ∀ x, 0 ≤ (w x).re
  le : ∀ x, (w x).re ≤ 1
  one : ∀ x, |x| ≤ 1 → (w x).re = 1
  lip : ∀ x y, |(w x).re - (w y).re| ≤ L*|x-y|

def pair (w : 𝓢(ℝ,ℂ)) (X : ℕ) (f g : ℤ → ℝ) (a b : ℤ) : ℝ :=
  ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), (w ((n:ℝ)/X)).re * f (n+a) * g (n+b)

def bulk (X : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ n ∈ Icc (-5*(X:ℤ)) (5*X), (f n)^2

def crt (T : ℕ) (f g : ℤ → ℝ) (a b : ℤ) : ℝ :=
  (∑ j ∈ range T, f ((j:ℤ)+a) * g ((j:ℤ)+b)) / (T:ℝ)

def mass (w : 𝓢(ℝ,ℂ)) : ℝ := (∫ t : ℝ, w t).re

def F₀ (u : ℝ → ℝ) (R : ℕ) (n : ℤ) : ℝ := if n = 0 then 0 else F u R n

end GBLin.ShiftWeight

end

end

/- ShiftWeightModel -/
section

/-! Writing the fixed periodic model as a short divisor sum. The divisor
indicator computation follows ShiftSumMobiusCut. -/

noncomputable section
open Finset ArithmeticFunction GBLin.ShiftSel LinnikK3Outside.SteppedVariance
namespace GBLin.ShiftWeight

def modelCoeff (M j : ℕ) : ℝ :=
  if j ∣ M then (moebius j:ℝ) * ((M:ℝ) / M.totient) else 0

theorem series_model (M : ℕ) (n : ℤ) :
    series M (modelCoeff M) n = model M n.natAbs := by
  by_cases h : M = 0
  · simp [h,series,model]
  have hm : 0 < M := Nat.pos_of_ne_zero h
  have hpos : 0 < n.natAbs.gcd M := Nat.gcd_pos_of_pos_right _ hm
  have hset : (Icc 1 M).filter (fun j => j ∣ n.natAbs ∧ j ∣ M) =
      (n.natAbs.gcd M).divisors := by
    ext j
    rw [mem_filter,mem_Icc,Nat.mem_divisors,and_iff_left hpos.ne',Nat.dvd_gcd_iff]
    exact ⟨fun h => h.2,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.2 hm,Nat.le_of_dvd hm h.2⟩,h⟩⟩
  have hsum : (∑ j ∈ (n.natAbs.gcd M).divisors, moebius j) =
      if n.natAbs.Coprime M then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  calc
    _ = ((∑ j ∈ (n.natAbs.gcd M).divisors,moebius j : ℤ):ℝ) * ((M:ℝ) / M.totient) := by
      rw [← hset,Int.cast_sum,sum_mul,sum_filter]
      refine sum_congr rfl fun j _ => ?_
      simp only [modelCoeff,Int.natCast_dvd]
      split_ifs <;> first | rfl | tauto
    _ = _ := by
      rw [hsum,model]
      split <;> simp

end GBLin.ShiftWeight

end

end

/- ShiftRamOff -/
section

/-! Uniform control at nonzero shifts. The finitely many coefficients up to
the cutoff converge to those of the model. The remaining squarefree
coefficients are compared directly with the absolute Ramanujan tail. -/

namespace GBLin.ShiftSel
open Finset Filter ShiftDisp
open scoped Topology

private theorem ram_abs_le {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    |(ramSum q n:ℝ)| ≤ q := by
  have hμ : |(ArithmeticFunction.moebius q:ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hq
  rw [← one_mul |(ramSum q n:ℝ)|, ← hμ, ← abs_mul,
    shiftDispRam_moebius_mul_ramSum hq,
    shiftDispRam_sum_moebius_mul_self (Nat.gcd_ne_zero_left hq.ne_zero), abs_prod]
  calc
    _ ≤ ∏ p ∈ (q.gcd n).primeFactors, (p:ℝ) := by
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
      have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ q := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero)
        ((Nat.prod_primeFactors_dvd _).trans (Nat.gcd_dvd_left _ _))

private theorem ram_off_small {q Y D : ℕ} (hq : Squarefree q) (hy : q ≤ Y)
    (hD : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) : q ∣ D := by
  rw [← Nat.prod_primeFactors_of_squarefree hq]
  refine prod_primes_dvd D (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  exact hD p (Nat.prime_of_mem_primeFactors hp)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans hy)

private theorem ram_off_large {q : ℕ} {C a : ℝ} (D : ℕ)
    (ha : |a| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ)) :
    (a - (if q ∣ D then (ArithmeticFunction.moebius q:ℝ) / q.totient else 0))^2 ≤
    (C+1)^2 * (9^q.primeFactors.card / (q.totient:ℝ)^2) := by
  have hb : |if q ∣ D then (ArithmeticFunction.moebius q:ℝ) / q.totient else 0| ≤
      3^q.primeFactors.card / (q.totient:ℝ) := by
    split
    · have ht : |(q.totient:ℝ)| = q.totient := abs_of_nonneg (Nat.cast_nonneg q.totient)
      rw [abs_div, ht]
      have hμ : |(ArithmeticFunction.moebius q:ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q)
      exact div_le_div_of_nonneg_right (hμ.trans (one_le_pow₀ (by norm_num))) (by positivity)
    · rw [abs_zero]
      positivity
  have h := (abs_sub _ _).trans (add_le_add ha hb)
  rw [← add_div, ← add_one_mul] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, div_pow, mul_pow, ← pow_mul, mul_comm q.primeFactors.card, pow_mul] at hs
  simpa only [mul_div_assoc, show (3:ℝ)^2 = 9 by norm_num] using hs

theorem ram_off (u : ℝ → ℝ)
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → Squarefree q →
      |localCoeff u R q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ))
    (hC : ∀ q : ℕ, 1 ≤ q → Squarefree q → Tendsto (fun R => localCoeff u R q)
      atTop (𝓝 ((ArithmeticFunction.moebius q:ℝ) / q.totient))) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ Y D : ℕ,
      (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) →
      ∀ᶠ R : ℕ in atTop, ∀ z : ℤ, z ≠ 0 →
      (∑ q ∈ (Icc 1 (R^2)).filter Squarefree,
        (localCoeff u R q - (if q ∣ D then (ArithmeticFunction.moebius q:ℝ) / q.totient else 0))^2 *
          (ramSum q z.natAbs:ℝ)) ≤ ε + K * ShiftRamTail.tail (R^2) Y z := by
  obtain ⟨C,hC₀,hB'⟩ := hB
  refine ⟨(C+1)^2, by positivity, ?_⟩
  intro ε hε Y D hD
  let f (q R : ℕ) : ℝ :=
    (localCoeff u R q - (ArithmeticFunction.moebius q:ℝ) / q.totient)^2 * (q:ℝ)
  let S := (Icc 1 Y).filter Squarefree
  have hlim : Tendsto (fun R => ∑ q ∈ S, f q R) atTop (𝓝 0) := by
    suffices Tendsto (fun R => ∑ q ∈ S, f q R) atTop (𝓝 (∑ _q ∈ S, (0:ℝ))) by
      simpa using this
    refine tendsto_finsetSum (a:=fun _ => (0:ℝ)) (f:=f) S ?_
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    have ht := hC q (mem_Icc.mp h₁).1 h₂
    simpa [f] using ((ht.sub_const ((ArithmeticFunction.moebius q:ℝ) / q.totient)).pow 2).mul_const
      (q:ℝ)
  filter_upwards [hB',hlim.eventually (gt_mem_nhds hε)] with R hb hs
  intro z hz
  rw [← sum_filter_add_sum_filter_not _ (fun q => q ≤ Y)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ hs.le
    have hsub : (((Icc 1 (R^2)).filter Squarefree).filter (fun q => q ≤ Y)) ⊆ S := by
      intro q hq
      obtain ⟨hq',hY⟩ := mem_filter.mp hq
      obtain ⟨hqr,hqf⟩ := mem_filter.mp hq'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hqr).1,hY⟩, hqf⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold f; positivity))
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq',hY⟩ := mem_filter.mp hq
    have hqf := (mem_filter.mp hq').2
    rw [ite_eq_left (ram_off_small hqf hY hD)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ram_abs_le hqf _)) (sq_nonneg _)
  · rw [ShiftRamTail.tail, ite_eq_right hz, mul_sum]
    simp only [filter_filter, not_le]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hqr,hqf,_⟩ := mem_filter.mp hq
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (ram_off_large D (hb q (mem_Icc.mp hqr).1 hqf))
        (abs_nonneg _))

end GBLin.ShiftSel

end

/- ShiftRamEnergyOff -/
section

/-!
Compare only distinct translates on a common period. Coincident
translates are estimated directly on the real interval. Thus no
fourth-moment input on a complete period is required.
-/
noncomputable section
namespace GBLin.ShiftSel
open Finset Filter ShiftDisp
open scoped BigOperators Topology

theorem ram_energy_off_of {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (u : ℝ → ℝ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hp : ∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1)
    (hA : ∀ R : ℕ, 2 ≤ R → 1 ≤ G u R 2 → ∀ x : ℤ,
      F u R x = ∑ q ∈ (Icc 1 (R^2)).filter Squarefree,
        localCoeff u R q * (ramSum q x.natAbs:ℝ))
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → Squarefree q →
      |localCoeff u R q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ))
    (hC : ∀ q : ℕ, 1 ≤ q → Squarefree q → Tendsto (fun R => localCoeff u R q)
      atTop (𝓝 ((ArithmeticFunction.moebius q:ℝ) / q.totient))) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ D : ℕ, Squarefree D → (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) →
      ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 0 < T →
      (∀ q ∈ Icc 1 ((Fiber.cutoffR N)^2), q ∣ T) →
      ∀ m : ℕ, 0 < m → (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      ∀ a b : ℕ, a ≤ d → b ≤ d → ∀ c : ℤ,
      (𝔼 i : Fin m × Fin m, 𝔼 k : Fin m × Fin m,
        if tupleShift d a b i = tupleShift d a b k then (0:ℝ) else
          ShiftWeight.crt T (F u (Fiber.cutoffR N) - series D (ShiftWeight.modelCoeff D))
            (F u (Fiber.cutoffR N) - series D (ShiftWeight.modelCoeff D))
            (c-tupleShift d a b i) (c-tupleShift d a b k)) ≤ ε := by
  obtain ⟨K,hK,ho⟩ := ram_off u hB hC
  have h₂ : 0 < ε/2 := by positivity
  obtain ⟨Y,hY,htail⟩ := ShiftRamTail.finite hd (div_pos h₂ hK)
  refine ⟨Y,hY,?_⟩
  intro D hD hpD
  have ht : Tendsto Fiber.cutoffR atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.2857)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [Aligned.eventually_length d htail,
    ht.eventually (ho _ h₂ Y D hpD), ht.eventually_ge_atTop D, ht.eventually_ge_atTop 2,
    level_gain hu hp] with N ht' hof hDR hR hg
  intro T hT hq m hm hl a b ha hb c
  let R := Fiber.cutoffR N
  have hDR' : D ≤ R^2 := hDR.trans (Nat.le_self_pow (by decide : 2 ≠ 0) R)
  have he := RamEnergy.corr_eq hT hq hD hDR' (hA R hR hg.2.2)
  let : NeZero m := ⟨hm.ne'⟩
  have hdiff : F u R - series D (ShiftWeight.modelCoeff D) = RamEnergy.diff u R D := by
    funext x
    rw [Pi.sub_apply, ShiftWeight.series_model, RamEnergy.diff]
  have hc (x y : ℤ) :
      ShiftWeight.crt T (F u R - series D (ShiftWeight.modelCoeff D))
        (F u R - series D (ShiftWeight.modelCoeff D)) (c-x) (c-y) =
        RamEnergy.kernel u R D (y-x) := by
    rw [hdiff, show y-x = (c-x)-(c-y) by abel, ← he]
    rw [ShiftWeight.crt, RamEnergy.corr, one_div, div_eq_inv_mul]
  apply expect_le univ_nonempty
  intro i _
  let h := fun j : Fin m × Fin m => tupleShift d a b j
  refine le_trans (b := 𝔼 k : Fin m × Fin m,
    (ε/2 + K * ShiftRamTail.tail (R^2) Y (h k - h i))) ?_ ?_
  · refine expect_le_expect fun k _ => ?_
    dsimp only [h]
    split_ifs with hk
    · rw [hk, sub_self, ShiftRamTail.tail, ite_eq_left rfl, mul_zero, add_zero]
      exact h₂.le
    rw [hc]
    exact hof _ (sub_ne_zero.mpr (Ne.symm hk))
  · rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
    have hle := ht' m hl a b ha hb i (R^2)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hK.le)).trans_eq
      (by rw [mul_div_cancel₀ _ hK.ne', add_halves])

end GBLin.ShiftSel

end

end

/- ShiftWeightCast -/
section

/-! Passing from the smooth complex estimate to a finite real weighted sum.
The support truncation is as in ShiftSelLift. -/

noncomputable section
open MeasureTheory Finset GBLin.ShiftSel
open scoped SchwartzMap
namespace GBLin.ShiftWeight

theorem mass_nonneg {w : 𝓢(ℝ,ℂ)} {L : ℝ} (hw : Window w L) : 0 ≤ mass w := by
  have h : (∫ x, (w x).re) = mass w := integral_re w.integrable
  rw [← h]
  exact integral_nonneg hw.nn

theorem pair_cast {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X : ℕ}
    (hw : Window w L) (hx : 1 ≤ X) (f g : ℤ → ℝ) (h : ℤ) (S : ℝ) :
    |pair w X f g 0 h - (X:ℝ)*mass w*S| ≤
    ‖(∑' n : ℤ, w ((n:ℝ)/X) * (f n:ℂ) * g (n+h)) -
      (X:ℂ) * (∫ t : ℝ, w t) * (S:ℂ)‖ := by
  let s := Icc (-2*(X:ℤ)) (2*X)
  have hw' (n : ℤ) (hn : n ∉ s) : w ((n:ℝ)/X) = 0 := by
    by_contra hne
    have hp : 0 < (X:ℝ) := by positivity
    have hb := hw.support _ hne
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at hb
    have hbn : |n| ≤ 2*(X:ℤ) := by exact_mod_cast hb
    have h' := abs_le.mp hbn
    exact hn (mem_Icc.mpr ⟨by rw [neg_mul]; exact h'.1, h'.2⟩)
  rw [tsum_eq_sum (s := s) (fun n hn => by rw [hw' n hn, zero_mul, zero_mul])]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp only [pair, mass, s, add_zero, Complex.sub_re, Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im,zero_mul,mul_zero,sub_zero]

end GBLin.ShiftWeight

end

end

/- ShiftWeightPositive -/
section

/-! Removing the singular integer on the real side costs nothing in an
upper bound for the correlation of two nonnegative sieve weights. -/

noncomputable section
open Filter Finset MeasureTheory GBLin.ShiftSel
open scoped SchwartzMap ContDiff
namespace GBLin.ShiftWeight

theorem series_period {K T : ℕ} (hm : ∀ d ∈ Icc 1 K, d ∣ T) (β : ℕ → ℝ) :
    Function.Periodic (series K β) (T:ℤ) := by
  intro n
  unfold series
  refine sum_congr rfl fun d hd => ?_
  have hdt : (d:ℤ) ∣ (T:ℤ) := by exact_mod_cast hm d hd
  simp only [dvd_add_left hdt]

theorem F_period {u : ℝ → ℝ} {R T : ℕ}
    (hz : ∀ x : ℝ, 1 ≤ x → u x = 0) (hr : 2 ≤ R)
    (hm : ∀ d ∈ Icc 1 (R^2), d ∣ T) : Function.Periodic (F u R) (T:ℤ) := by
  intro n
  unfold F
  rw [← series_eq u hr hz,← series_eq u hr hz,series_period hm (sqCoef u R) n]

theorem F₀_bounds (u : ℝ → ℝ) (R : ℕ) (n : ℤ) :
    0 ≤ F₀ u R n ∧ F₀ u R n ≤ F u R n := by
  unfold F₀
  split
  · exact ⟨le_rfl,F_nonneg u R n⟩
  · exact ⟨F_nonneg u R n,le_rfl⟩

theorem positive_upper (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1) {w : 𝓢(ℝ,ℂ)} {L : ℝ} (hw : Window w L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R T : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      2 ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) → 1 ≤ G u R 2 →
      pair w X (F₀ u R) (F₀ u R) 0 h ≤
        (X:ℝ)*mass w*crt T (F u R) (F u R) 0 h + C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := GBLin.ShiftSel.shifted u hs hc hz hu w hw.support
  refine ⟨C,hC,?_⟩
  filter_upwards [hc',eventually_ge_atTop 1] with X ha hx
  intro h R T hh hsize hr hrx ht hm hg
  have hshift := ha hh hsize hr hrx ht hm hg
  have hh' := pair_cast hw hx (F u R) (F u R) h (crt T (F u R) (F u R) 0 h)
  have h' : |pair w X (F u R) (F u R) 0 h -
      (X:ℝ)*mass w*crt T (F u R) (F u R) 0 h| ≤ C*(X:ℝ)^(0.999998:ℝ) := by
    refine hh'.trans ?_
    simpa only [crt, add_zero] using hshift
  rw [add_comm]
  refine le_trans ?_ (sub_le_iff_le_add.mp (abs_le.mp h').2)
  unfold pair
  refine sum_le_sum fun n _ => ?_
  have hp := hw.nn ((n:ℝ)/X)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (F₀_bounds _ _ _).2 hp) (F₀_bounds _ _ _).2
    (F₀_bounds _ _ _).1 (mul_nonneg hp (F_nonneg _ _ _))

end GBLin.ShiftWeight

end

end

/- ShiftWeightMove -/
section

/-!
Real smooth cutoff and translation of a weighted pair. The derivative
seminorm argument follows ShiftSumDecay, and the compact-support
conversion follows ShiftDispFourier.
-/

noncomputable section
namespace GBLin.ShiftWeight
open Finset
open scoped ContDiff SchwartzMap

theorem window_exists : ∃ (w : 𝓢(ℝ, ℂ)) (L : ℝ), Window w L := by
  let φ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hc : HasCompactSupport (fun x => (φ x:ℂ)) := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun x => (φ x:ℂ)) := Complex.ofRealCLM.contDiff.comp φ.contDiff
  let w : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hs
  let D := SchwartzMap.seminorm ℝ 0 1 w
  have hD (x : ℝ) : ‖deriv w x‖ ≤ D := by
    simpa only [pow_zero,one_mul,iteratedDeriv_one] using
      SchwartzMap.le_seminorm' ℝ 0 1 w x
  refine ⟨w,max 1 D,le_max_left _ _,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    by_contra! hh
    have hd : φ.rOut ≤ dist x 0 := by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact hh.le
    exact hx (by change (φ x:ℂ) = 0; rw [φ.zero_of_le_dist hd,Complex.ofReal_zero])
  · exact fun x => rfl
  · exact fun x => φ.nonneg' x
  · exact fun _ => φ.le_one
  · intro x hx
    exact φ.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact hx)
  · intro x y
    have hxy : ‖w x - w y‖ ≤ D * |x-y| := by
      rw [← Real.norm_eq_abs]
      exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => w.differentiable z) (fun z _ => hD z) (Set.mem_univ y) (Set.mem_univ x)
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hxy.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

private def extended (X : ℕ) := Icc (-3*(X:ℤ)) (3*X)

private theorem pair_extend {w : 𝓢(ℝ, ℂ)} {L : ℝ} {X : ℕ} {a : ℤ}
    (hw : Window w L) (hx : 1 ≤ X) (ha : a.natAbs ≤ X)
    (f g : ℤ → ℝ) (b : ℤ) :
    pair w X f g a b =
      ∑ n ∈ extended X, (w (((n-a:ℤ):ℝ)/X)).re * f n * g (n+(b-a)) := by
  let U := Icc (-2*(X:ℤ)) (2*X)
  let V := U.image (fun n => n+a)
  let F (n : ℤ) := (w (((n-a:ℤ):ℝ)/X)).re * f n * g (n+(b-a))
  have hv : V ⊆ extended X := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr (by omega)
  calc
    _ = ∑ n ∈ V, F n := by
      unfold V
      rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
      unfold pair
      refine sum_congr rfl fun n _ => ?_
      dsimp only [F]
      rw [add_sub_cancel_right, show n+a+(b-a) = n+b by omega]
    _ = _ := by
      refine sum_subset hv ?_
      intro n _ hn
      have hzero : w (((n-a:ℤ):ℝ)/X) = 0 := by
        by_contra he
        have hbound := hw.support _ he
        rw [abs_div,Nat.abs_cast,div_le_iff₀
          (by exact_mod_cast (show 0 < X from hx)), abs_le] at hbound
        have hl : -2*(X:ℤ) ≤ n-a := by
          rw [neg_mul]
          exact_mod_cast hbound.1
        have hr : n-a ≤ 2*(X:ℤ) := by exact_mod_cast hbound.2
        exact hn (mem_image.mpr ⟨n-a,mem_Icc.mpr ⟨hl,hr⟩,sub_add_cancel n a⟩)
      simp only [F,hzero,Complex.zero_re,zero_mul]

private theorem bulk_shift {X : ℕ} {a : ℤ} (ha : a.natAbs ≤ 2*X) (f : ℤ → ℝ) :
    (∑ n ∈ extended X, f (n+a)^2) ≤ bulk X f := by
  unfold bulk
  refine sum_le_sum_of_injOn (fun n => n+a) (fun _ _ _ _ he => add_right_cancel he) ?_
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  intro n hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
  obtain ⟨hl,hr⟩ := mem_Icc.mp hk
  exact mem_Icc.mpr (by omega)

theorem move {w : 𝓢(ℝ, ℂ)} {L : ℝ} {X : ℕ} {a b : ℤ}
    (hw : Window w L) (hx : 1 ≤ X) (ha : a.natAbs ≤ X) (hb : b.natAbs ≤ X)
    (f g : ℤ → ℝ) :
    |pair w X f g a b - pair w X f g 0 (b-a)| ≤
      L * (a.natAbs:ℝ) / X * (bulk X f + bulk X g) := by
  have h0 : (0:ℤ).natAbs ≤ X := by simp
  have hb' : (b-a).natAbs ≤ 2*X := by omega
  have hL : 0 ≤ L := zero_le_one.trans hw.size
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hx)
  let C := L * (a.natAbs:ℝ) / X
  have hC : 0 ≤ C := by unfold C; positivity
  have hl (n : ℤ) :
      |(w (((n-a:ℤ):ℝ)/X)).re - (w ((n:ℝ)/X)).re| ≤ C := by
    apply le_trans (hw.lip _ _)
    rw [← sub_div,Int.cast_sub,sub_right_comm,sub_self,zero_sub,abs_div,
      abs_neg,abs_of_pos hp,← Int.cast_abs,← Nat.cast_natAbs,← mul_div_assoc]
  rw [pair_extend hw hx ha,pair_extend hw hx h0]
  simp only [sub_zero,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ n ∈ extended X, C * (f n ^ 2 + g (n+(b-a)) ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      rw [← sub_mul,← sub_mul,abs_mul,abs_mul,mul_assoc]
      refine mul_le_mul (hl n) ?_ (by positivity) hC
      nlinarith [sq_nonneg (|f n| - |g (n+(b-a))|),sq_abs (f n),sq_abs (g (n+(b-a)))]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      have hf := bulk_shift (a := 0) (by simp : (0:ℤ).natAbs ≤ 2*X) f
      simp only [add_zero] at hf
      exact mul_le_mul_of_nonneg_left (add_le_add hf (bulk_shift hb' g)) hC

theorem pair_diag {w : 𝓢(ℝ, ℂ)} {L : ℝ} {X : ℕ} {a : ℤ}
    (hw : Window w L) (hx : 1 ≤ X) (ha : a.natAbs ≤ X) (f : ℤ → ℝ) :
    pair w X f f a a ≤ bulk X f := by
  rw [pair_extend hw hx ha,sub_self]
  have hf := bulk_shift (a := 0) (by simp : (0:ℤ).natAbs ≤ 2*X) f
  refine le_trans (sum_le_sum ?_) hf
  intro n _
  rw [add_zero,mul_assoc,← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (hw.le _)

end GBLin.ShiftWeight

end

end

/- ShiftWeightAverage -/
section

/-! Average the correlation inequality over two independent shifts, then
use the unit plateau of the smooth cutoff. A full-period sum is unchanged
by integer translations, including negative ones. -/

noncomputable section
open Finset
open scoped SchwartzMap BigOperators
namespace GBLin.ShiftWeight

private theorem translate {T : ℕ} {h : ℤ → ℝ} (hh : Function.Periodic h (T:ℤ)) (a : ℤ) :
    ∑ i ∈ range T, h ((i:ℤ)+a) = ∑ i ∈ range T, h (i:ℤ) := by
  have step (z : ℤ) : ∑ i ∈ range T, h ((i:ℤ)+(z+1)) = ∑ i ∈ range T, h ((i:ℤ)+z) := by
    have hs := (sum_range_succ' (fun i : ℕ => h ((i:ℤ)+z)) T).symm.trans
      (sum_range_succ _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      zero_add, add_comm (T:ℤ) z, hh z] at hs
    refine (sum_congr rfl ?_).trans (add_right_cancel hs)
    intro i _
    rw [add_assoc, add_comm (1:ℤ) z]
  induction a using Int.induction_on with
  | zero => simp only [add_zero]
  | succ _ ih => exact (step _).trans ih
  | pred i ih =>
    have h := step (-(i:ℤ)-1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

theorem crt_move {T : ℕ} (_hT : 1 ≤ T) {f g : ℤ → ℝ}
    (hf : Function.Periodic f (T:ℤ)) (hg : Function.Periodic g (T:ℤ))
    (a b : ℤ) : crt T f g a b = crt T f g 0 (b-a) := by
  have hp : Function.Periodic (fun n => f n * g (n+(b-a))) (T:ℤ) := by
    intro n
    dsimp only
    rw [hf n, add_right_comm n (T:ℤ) (b-a), hg (n+(b-a))]
  unfold crt
  simp only [add_zero]
  congr 1
  simpa only [add_assoc, add_sub_cancel] using translate hp a

variable {ι : Type} [Fintype ι]

private theorem pair_avg {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X : ℕ}
    (hw : Window w L) (hx : 1 ≤ X) (a : ι → ℤ) (f : ℤ → ℝ) :
    (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
      𝔼 i, 𝔼 j, pair w X f f (a i) (a j) := by
  calc
    _ = ∑ n ∈ Icc (1:ℤ) X, (w ((n:ℝ)/X)).re * (𝔼 i, f (n + a i))^2 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      have h1 : |(n:ℝ)/X| ≤ 1 := by
        have hp : (0:ℝ) < X := by exact_mod_cast hx
        have hn : (0:ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n from by omega)
        rw [abs_of_nonneg (div_nonneg hn hp.le), div_le_one hp]
        exact_mod_cast hu
      rw [hw.one _ h1, one_mul]
    _ ≤ ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), (w ((n:ℝ)/X)).re * (𝔼 i, f (n + a i))^2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (hw.nn _) (sq_nonneg _))
      intro n hn
      rw [mem_Icc] at hn ⊢
      omega
    _ = _ := by
      simp only [pair, expect_sum_comm, sq, expect_mul_expect]
      simp only [mul_expect, mul_assoc]

theorem average_le [Nonempty ι] {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X T : ℕ} {C D : ℝ}
    (hw : Window w L) (hx : 1 ≤ X) (_hT : 1 ≤ T)
    (a : ι → ℤ) (f g : ℤ → ℝ)
    (hp : ∀ i j, pair w X f f (a i) (a j) ≤
      (X:ℝ)*mass w*crt T g g (a i) (a j) + C +
      D*(if a i = a j then (1:ℝ) else 0)) :
    1/(X:ℝ) * (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
      mass w * (1/(T:ℝ) * ∑ j ∈ range T, (𝔼 i, g ((j:ℤ)+a i))^2) +
      C/X + D/X*(𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0) := by
  have hcrt : (𝔼 i, 𝔼 j, crt T g g (a i) (a j)) =
      1/(T:ℝ) * ∑ j ∈ range T, (𝔼 i, g ((j:ℤ)+a i))^2 := by
    simp only [crt, ← expect_div, expect_sum_comm, sq, expect_mul_expect]
    rw [one_div, div_eq_inv_mul]
  have h := (pair_avg hw hx a f).trans
    (expect_le_expect fun i _ => expect_le_expect fun j _ => hp i j)
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, hcrt] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1/X)).trans_eq ?_
  have hX : (X:ℝ) ≠ 0 := by positivity
  field_simp

end GBLin.ShiftWeight

end

end

/- ShiftWeightPair -/
section

/-! An abstract pair estimate for the difference of two functions. The
diagonal is charged only for shifts with equal values. The window-averaging argument follows ShiftWeightAverage. -/

noncomputable section
open Finset
open scoped SchwartzMap BigOperators
namespace GBLin.ShiftWeight

private theorem pair_sub (w : 𝓢(ℝ,ℂ)) (X : ℕ) (f W : ℤ → ℝ) (a b : ℤ) :
    pair w X (f-W) (f-W) a b =
      pair w X f f a b - pair w X f W a b - pair w X f W b a + pair w X W W a b := by
  unfold pair
  simp only [Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem crt_sub (T : ℕ) (f W : ℤ → ℝ) (a b : ℤ) :
    crt T (f-W) (f-W) a b =
      crt T f f a b - crt T f W a b - crt T f W b a + crt T W W a b := by
  unfold crt
  simp only [Pi.sub_apply, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private theorem bulk_sub (X : ℕ) (f W : ℤ → ℝ) :
    bulk X (f-W) ≤ 2 * (bulk X f + bulk X W) := by
  unfold bulk
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [Pi.sub_apply]
  nlinarith only [sq_nonneg (f n + W n)]

theorem pair_estimate {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X T : ℕ}
    {E B A : ℝ} {f F W : ℤ → ℝ}
    (hw : Window w L) (hx : 1 ≤ X) (ht : 1 ≤ T)
    (he : 0 ≤ E) (ha : 0 ≤ A) (ha' : 2*A ≤ (X:ℝ)^(0.281:ℝ))
    (hper : Function.Periodic F (T:ℤ)) (hper' : Function.Periodic W (T:ℤ))
    (hb : bulk X f + bulk X W ≤ B)
    (hff : ∀ h : ℤ, h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      pair w X f f 0 h ≤ (X:ℝ)*mass w*crt T F F 0 h + E)
    (hrest : ∀ h : ℤ, h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      |pair w X f W 0 h - (X:ℝ)*mass w*crt T F W 0 h| ≤ E ∧
      |pair w X W W 0 h - (X:ℝ)*mass w*crt T W W 0 h| ≤ E)
    (a b : ℤ) (hsa : (a.natAbs:ℝ) ≤ A) (hsb : (b.natAbs:ℝ) ≤ A) :
    pair w X (f-W) (f-W) a b ≤
      (X:ℝ)*mass w*(if a = b then 0 else crt T (F-W) (F-W) a b) + 4*(E + L*A/X*(2*B)) +
      2*B*(if a = b then (1:ℝ) else 0) := by
  have hpos : 0 ≤ L := zero_le_one.trans hw.size
  have hf : 0 ≤ bulk X f := sum_nonneg fun _ _ => sq_nonneg _
  have hW : 0 ≤ bulk X W := sum_nonneg fun _ _ => sq_nonneg _
  have hB := (add_nonneg hf hW).trans hb
  have hAX : A ≤ (X:ℝ) := by
    have hh := ha'.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hx) (by norm_num))
    linarith only [ha,hh]
  have hax : a.natAbs ≤ X := by exact_mod_cast hsa.trans hAX
  have hbx : b.natAbs ≤ X := by exact_mod_cast hsb.trans hAX
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte,mul_one,mul_zero,zero_add]
    exact (pair_diag hw hx hax _).trans (((bulk_sub X f W).trans
      (mul_le_mul_of_nonneg_left hb zero_le_two)).trans (le_add_of_nonneg_left (by positivity)))
  have hs : ((b-a).natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) := by
    have hd : (b-a).natAbs ≤ b.natAbs + a.natAbs := by omega
    exact le_trans (by exact_mod_cast hd : ((b-a).natAbs:ℝ) ≤ b.natAbs + a.natAbs)
      ((add_le_add hsb hsa).trans (by rwa [← two_mul]))
  have ht' : ((a-b).natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) := by rwa [show (a-b).natAbs = (b-a).natAbs by omega]
  have step {i j : ℤ} (hi : i.natAbs ≤ X) (hj : j.natAbs ≤ X) (hi' : (i.natAbs:ℝ) ≤ A)
      (y z : ℤ → ℝ) (hy : bulk X y + bulk X z ≤ 2*B) :
      |pair w X y z i j - pair w X y z 0 (j-i)| ≤ L*A/X*(2*B) := by
    refine (move hw hx hi hj y z).trans ?_
    have hy' : 0 ≤ bulk X y + bulk X z := by
      exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    gcongr
  have u₁ := (abs_le.mp (step hax hbx hsa f f (by linarith only [hb,hW]))).2
  have u₂ := (abs_le.mp (step hax hbx hsa f W (by linarith only [hb,hB]))).1
  have u₃ := (abs_le.mp (step hbx hax hsb f W (by linarith only [hb,hB]))).1
  have u₄ := (abs_le.mp (step hax hbx hsa W W (by linarith only [hb,hf]))).2
  have v₁ := hff (b-a) (sub_ne_zero.mpr (Ne.symm hab)) hs
  have v₂ := (abs_le.mp (hrest (b-a) (sub_ne_zero.mpr (Ne.symm hab)) hs).1).1
  have v₃ := (abs_le.mp (hrest (a-b) (sub_ne_zero.mpr hab) ht').1).1
  have v₄ := (abs_le.mp (hrest (b-a) (sub_ne_zero.mpr (Ne.symm hab)) hs).2).2
  rw [ite_eq_right hab,pair_sub,crt_sub,crt_move ht hper hper,crt_move ht hper hper' a b,
    crt_move ht hper hper' b a,crt_move ht hper' hper',ite_eq_right hab,mul_zero,add_zero]
  linarith only [u₁,u₂,u₃,u₄,v₁,v₂,v₃,v₄]

variable {ι : Type} [Fintype ι]

private theorem pair_avg_cut {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X : ℕ}
    (hw : Window w L) (hx : 1 ≤ X) (a : ι → ℤ) (f : ℤ → ℝ) :
    (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
      𝔼 i, 𝔼 j, pair w X f f (a i) (a j) := by
  calc
    _ = ∑ n ∈ Icc (1:ℤ) X, (w ((n:ℝ)/X)).re * (𝔼 i, f (n + a i))^2 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      have h1 : |(n:ℝ)/X| ≤ 1 := by
        have hp : (0:ℝ) < X := by exact_mod_cast hx
        have hn : (0:ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n from by omega)
        rw [abs_of_nonneg (div_nonneg hn hp.le), div_le_one hp]
        exact_mod_cast hu
      rw [hw.one _ h1, one_mul]
    _ ≤ ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), (w ((n:ℝ)/X)).re * (𝔼 i, f (n + a i))^2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (hw.nn _) (sq_nonneg _))
      intro n hn
      rw [mem_Icc] at hn ⊢
      omega
    _ = _ := by
      simp only [pair, expect_sum_comm, sq, expect_mul_expect]
      simp only [mul_expect, mul_assoc]

theorem average_le_cut [Nonempty ι] {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X T : ℕ} {C D : ℝ}
    (hw : Window w L) (hx : 1 ≤ X) (_hT : 1 ≤ T)
    (a : ι → ℤ) (f g : ℤ → ℝ)
    (hp : ∀ i j, pair w X f f (a i) (a j) ≤
      (X:ℝ)*mass w*(if a i = a j then 0 else crt T g g (a i) (a j)) + C +
      D*(if a i = a j then (1:ℝ) else 0)) :
    1/(X:ℝ) * (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
      mass w * (𝔼 i, 𝔼 j, if a i = a j then 0 else crt T g g (a i) (a j)) +
      C/X + D/X*(𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0) := by
  have h := (pair_avg_cut hw hx a f).trans
    (expect_le_expect fun i _ => expect_le_expect fun j _ => hp i j)
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1/X)).trans_eq ?_
  have hX : (X:ℝ) ≠ 0 := by positivity
  field_simp

end GBLin.ShiftWeight

end

end

/- ShiftWeightBulk -/
section

/-! Diagonal square mass from the smooth fourth moment. The zero value is removed
before passing to the absolute-value variable of the arithmetic estimate. -/

noncomputable section
namespace GBLin.ShiftWeight
open Finset Filter GBLin.ShiftSel GBLin.ShiftDisp
open scoped ContDiff

private theorem both_signs (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0) (X : ℕ) :
    (∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ≤ 2 * ∑ k ∈ Icc 1 (5*X), g k := by
  let S := Icc (-5*(X:ℤ)) (5*X)
  have half (T : Finset ℤ) (ht : T ⊆ S)
      (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ n ∈ T, g n.natAbs) ≤ ∑ k ∈ Icc 1 (5*X), g k := by
    have he : Icc 0 (5*X) = insert 0 (Icc 1 (5*X)) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    calc
      _ ≤ ∑ k ∈ Icc 0 (5*X), g k := by
        refine sum_le_sum_of_injOn Int.natAbs hi ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => hg _)
        intro k hk
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hr⟩ := mem_Icc.mp (ht hn)
        exact mem_Icc.mpr (by omega)
      _ = _ := by rw [he,sum_insert (by simp),hz,zero_add]
  rw [← sum_filter_add_sum_filter_not _ (fun n => 0 ≤ n),two_mul]
  refine add_le_add (half _ (filter_subset _ _) ?_) (half _ (filter_subset _ _) ?_)
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega

private theorem selberg_bulk (u : ℝ → ℝ) (R X : ℕ) :
    bulk X (F₀ u R) ≤
      2 * (∑ n ∈ Icc 1 (5*X), |Bsum u R n|^4) / (G u R 2)^2 := by
  let g (n : ℕ) : ℝ := if n = 0 then 0 else |Bsum u R n|^4 / (G u R 2)^2
  have h0 : g 0 = 0 := by simp [g]
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; split <;> positivity
  calc
    _ = ∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs := by
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : n = 0
      · simp [hn,F₀,h0]
      · rw [F₀,ite_eq_right hn,F,div_pow,← pow_mul]
        simp only [g,Int.natAbs_eq_zero,hn,ite_false,Even.pow_abs (by decide : Even 4)]
    _ ≤ _ := (both_signs g hg h0 X).trans_eq (by
      rw [mul_div_assoc,sum_div]
      exact congrArg (fun z : ℝ => 2 * z)
        (sum_congr rfl fun n hn => by
          have hp := (mem_Icc.mp hn).1
          simp [g,Nat.ne_of_gt hp]))

private theorem series_bulk (M X : ℕ) (v : ℕ → ℝ) (hx : 1 ≤ X) :
    bulk X (series M v) ≤ (11 : ℝ) * X * (∑ j ∈ Icc 1 M, |v j|)^2 := by
  have hb (n : ℤ) : |series M v n| ≤ ∑ j ∈ Icc 1 M, |v j| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  calc
    _ ≤ ∑ _ ∈ Icc (-5*(X:ℤ)) (5*X), (∑ j ∈ Icc 1 M, |v j|)^2 := by
      refine sum_le_sum fun n _ => ?_
      nth_rw 1 [← sq_abs (series M v n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb n) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hc : (Icc (-5*(X:ℤ)) (5*X)).card ≤ 11*X := by
        rw [Int.card_Icc]
        omega
      exact_mod_cast hc

private theorem fourth_transfer {X R : ℕ} (u : ℝ → ℝ) (C : ℝ)
    (hx : 5 ≤ X) (hl : 1 ≤ Real.log X)
    (hg : 0.28566 * Real.log X ≤ G u R 2)
    (hc : (∑ n ∈ Icc 1 (5*X), |Bsum u R n|^4) ≤ C * (5*X:ℕ) * Real.log (5*X:ℕ)^3) :
    bulk X (F₀ u R) ≤ 1000 * |C| * X * Real.log X := by
  have hx' : (5:ℝ) ≤ X := by exact_mod_cast hx
  have hlog : 0 < Real.log X := by linarith
  have hp : 0 < G u R 2 := by linarith
  have hxp : 0 < (X:ℝ) := by linarith
  have hlg : Real.log (5*X:ℕ) ≤ 2 * Real.log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hxp.ne',two_mul]
    exact add_le_add_left (Real.log_le_log (by norm_num) hx') _
  apply le_trans (selberg_bulk u R X)
  rw [div_le_iff₀ (by positivity : 0 < G u R 2 ^ 2)]
  calc
    _ ≤ 2 * (C * (5*X:ℕ) * Real.log (5*X:ℕ)^3) := by gcongr
    _ ≤ 2 * (|C| * (5*X:ℕ) * (2 * Real.log X)^3) := by
      have : 0 ≤ Real.log (5*X:ℕ) := Real.log_natCast_nonneg _
      gcongr
      exact le_abs_self _
    _ ≤ 1000 * |C| * X * Real.log X * (0.28566 * Real.log X)^2 := by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      linarith only [show 0 ≤ |C| * X * Real.log X ^ 3 by positivity]
    _ ≤ _ := by gcongr

theorem bulk_bound (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (M : ℕ) (v : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {R : ℕ},
      2 ≤ R → R ≤ X → 0.28566*Real.log X ≤ G u R 2 →
      bulk X (F₀ u R) + bulk X (series M v) ≤ C * X * Real.log X := by
  obtain ⟨C,hC⟩ := fourthMoment u hs hc hz
  let B := (∑ j ∈ Icc 1 M, |v j|)^2
  have hB : 0 ≤ B := sq_nonneg _
  refine ⟨1000*|C| + 11*B + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 5,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with X hx hl
  intro R hr hrx hg
  change (1:ℝ) ≤ Real.log X at hl
  refine le_trans (add_le_add
    (fourth_transfer u C hx hl hg (hC _ R hr (by omega))) (series_bulk M X v (by omega))) ?_
  change 1000*|C| *X*Real.log X + 11*X*B ≤ _
  have hsl := mul_le_mul_of_nonneg_left hl (show 0 ≤ (X:ℝ)*B by positivity)
  linarith only [hsl,show 0 ≤ (X:ℝ) * Real.log X from
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)]

end GBLin.ShiftWeight

end

end

/- ShiftWeightMixed -/
section

/-! Uniform mixed and fixed-weight correlations. Specializing the second
factor of the shifted estimate to the unit divisor removes coprimality.
Only the first coordinate in the mixed correlation is modified at zero. -/

noncomputable section
open GBLin.ShiftSel Finset Filter MeasureTheory
open scoped SchwartzMap
namespace GBLin.ShiftWeight

private theorem pad_series {M Q : ℕ} (hm : M ≤ Q) (ω : ℕ → ℝ) :
    series Q (fun n => if n ≤ M then ω n else 0) = series M ω := by
  funext n
  unfold series
  rw [← sum_subset (s₁ := Icc 1 M) (s₂ := Icc 1 Q) (Icc_subset_Icc_right hm)
    (fun k hk hn => by
      have hx : ¬k ≤ M := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h⟩)
      simp [hx])]
  exact sum_congr rfl fun k hk => by simp [(mem_Icc.mp hk).2]

private theorem sieve_series {R : ℕ} (hR : 2 ≤ R) (u : ℝ → ℝ)
    (hz : ∀ x : ℝ, 1 ≤ x → u x = 0) :
    series (R^2) (fun q => sqCoef u R q / G u R 2) = F u R := by
  funext n
  rw [F, ← series_eq u hR hz n, series, series, sum_div]
  exact sum_congr rfl fun q _ => by split <;> simp

private theorem short_bilinear {R : ℕ} (hR : 2 ≤ R) (α β : ℕ → ℝ)
    (hz : ∀ n, R < n → β n = 0) (P : ℕ → ℕ → ℂ) :
    bilinear (R^2) α β P =
      ShiftSum.restricted P (R^2) R (fun q => α q) (fun a => β a)
        (fun l => if l = 1 then 1 else 0) := by
  have hr : R ≤ R^2 := by nlinarith
  unfold bilinear ShiftSum.restricted
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_subset (s₁ := Icc 1 R) (s₂ := Icc 1 (R^2)) (Icc_subset_Icc_right hr)
    (fun k hk hn => by
      have h : R < k := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h⟩)
      simp [hz k h])]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single 1]
  · simp
  · intro b _ hb
    simp [hb]
  · simp [show 1 ≤ R by omega]

private theorem pair_lift {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X R T : ℕ}
    (hw : Window w L) (hx : 1 ≤ X) (hR : 2 ≤ R) (ht : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 (R^2), d ∣ T) (h : ℤ) (α β : ℕ → ℝ)
    (hz : ∀ n, R < n → β n = 0) :
    |pair w X (series (R^2) α) (series (R^2) β) 0 h -
      (X:ℝ)*mass w*crt T (series (R^2) α) (series (R^2) β) 0 h| ≤
    ‖ShiftSum.restricted (ShiftSum.err w X h) (R^2) R (fun q => α q) (fun a => β a)
        (fun l => if l = 1 then 1 else 0)‖ := by
  rw [← short_bilinear hR α β hz, ShiftSel.lift w hw.support hx ht hm]
  simp only [crt, add_zero]
  exact pair_cast hw hx _ _ _ _

private theorem series_cost (M : ℕ) (ω : ℕ → ℝ) (n : ℤ) :
    |series M ω n| ≤ ∑ k ∈ Icc 1 M, |ω k| := by
  unfold series
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  split <;> simp

private theorem pair_zero {w : 𝓢(ℝ,ℂ)} {L : ℝ} (hw : Window w L)
    (X : ℕ) (u : ℝ → ℝ) (R : ℕ) (W : ℤ → ℝ) (h : ℤ) :
    |pair w X (F₀ u R) W 0 h - pair w X (F u R) W 0 h| = |F u R 0| * |W h| := by
  unfold pair
  rw [← sum_sub_distrib, sum_eq_single 0]
  · simp [F₀, hw.one 0 (by simp), abs_mul]
  · intro n _ hn
    simp [F₀, hn]
  · simp


private theorem mixed_cost {D B K X Q : ℝ} (hd : 0 < D) (hb : 0 < B)
    (hx : 1 ≤ X) (hq : Q ≤ X^(0.5714:ℝ)) :
    Q * (D * X^(0.000001:ℝ)) * B +
        D * X^(0.000001:ℝ) * B * 1 * (K * X^(0.999997:ℝ)) ≤
      D * B * (K + 1) * X^(0.999998:ℝ) := by
  have hx' : 0 < X := by linarith
  have hq' := hq.trans (Real.rpow_le_rpow_of_exponent_le hx
    (by norm_num : (0.5714:ℝ) ≤ 0.999997))
  have he : X^(0.999998:ℝ) = X^(0.000001:ℝ) * X^(0.999997:ℝ) := by
    rw [← Real.rpow_add hx']
    norm_num
  rw [he]
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ D * X^(0.000001:ℝ))) hb.le) _) ?_
  exact le_of_eq (by ring)

theorem mixed (u : ℝ → ℝ) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1) {w : 𝓢(ℝ,ℂ)} {L : ℝ} (hw : Window w L)
    (M : ℕ) (ω : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R T : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      2 ≤ R → M ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) → 1 ≤ G u R 2 →
      let W := series M ω
      |pair w X (F₀ u R) W 0 h - (X:ℝ)*mass w*crt T (F u R) W 0 h| ≤
        C * (X:ℝ)^(0.999998:ℝ) ∧
      |pair w X W W 0 h - (X:ℝ)*mass w*crt T W W 0 h| ≤ C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨D,hD,hcost⟩ := coefficient_cost 0.000001 (by norm_num)
  obtain ⟨K,hK,hk⟩ := ShiftSum.shifted_bound w hw.support
  let B : ℝ := (∑ k ∈ Icc 1 M, |ω k|) + 1
  have hB : 0 < B := by unfold B; positivity
  have hd : 0 < D := zero_lt_one.trans_le hD
  let β (q : ℕ) : ℝ := if q ≤ M then ω q else 0
  have hβ (q : ℕ) (hq : 1 ≤ q) : |β q| ≤ B := by
    unfold β
    split
    · rename_i h
      exact (single_le_sum (f := fun k => |ω k|) (fun _ _ => abs_nonneg _)
        (mem_Icc.mpr ⟨hq,h⟩)).trans (le_add_of_nonneg_right zero_le_one)
    · simpa using hB.le
  refine ⟨(D+B)*B*(K+1), by positivity, ?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hb hX
  intro h R T hh hhx hR hM hxR hT hmul hG
  dsimp only
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hL : ((R^2:ℕ):ℝ) ≤ (X:ℝ)^(0.5714:ℝ) := by
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hxR 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let A := (D+B) * (X:ℝ)^(0.000001:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hβ' : ∀ q ∈ Icc 1 (R^2), |β q| ≤ A := by
    intro q hq
    exact (hβ q (mem_Icc.mp hq).1).trans
      ((le_add_of_nonneg_left hd.le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by norm_num))))
  let α (q : ℕ) : ℝ := sqCoef u R q / G u R 2
  have hα : ∀ q ∈ Icc 1 (R^2), |α q| ≤ A := by
    intro q hq
    unfold α
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hG)]
    refine (div_le_self (abs_nonneg _) hG).trans (((hcost u R hR hu).1 q hq).trans ?_)
    exact mul_le_mul (le_add_of_nonneg_right hB.le) (Real.rpow_le_rpow
      (by positivity) (hxR.trans (Real.rpow_le_self_of_one_le hx (by norm_num)))
      (by norm_num)) (by positivity) (by positivity)
  have hW : series (R^2) β = series M ω := pad_series (by nlinarith) ω
  have hF : series (R^2) α = F u R := sieve_series hR u hz
  have hzero (n : ℕ) (hn : R < n) : β n = 0 :=
    ite_eq_right (not_le_of_gt (lt_of_le_of_lt hM hn))
  have hp (δ : ℕ → ℝ) (hδ : ∀ q ∈ Icc 1 (R^2), |δ q| ≤ A) :
      |pair w X (series (R^2) δ) (series M ω) 0 h -
        (X:ℝ)*mass w*crt T (series (R^2) δ) (series M ω) 0 h| ≤
        A * B * 1 * (K * (X:ℝ)^(0.999997:ℝ)) := by
    rw [← hW]
    refine (pair_lift hw hX hR hT hmul h δ β hzero).trans
      (hb hh hhx hL hxR hA hB.le zero_le_one _ _ _ ?_ ?_ ?_)
    · intro q hq
      simpa using hδ q hq
    · intro q hq
      simpa using hβ q (mem_Icc.mp hq).1
    · intro q _
      split <;> simp
  have h0 : |F u R 0| ≤ ((R^2:ℕ):ℝ)*A := by
    rw [← hF]
    refine (series_cost _ _ _).trans ((sum_le_sum hα).trans ?_)
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hω : |series M ω h| ≤ B :=
    (series_cost _ _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hfinal := mixed_cost (K := K) (add_pos hd hB) hB hx hL
  constructor
  · have hα' := hp α hα
    rw [hF] at hα'
    refine (abs_sub_le _ (pair w X (F u R) (series M ω) 0 h) _).trans
      ((add_le_add ?_ hα').trans hfinal)
    rw [pair_zero hw]
    exact mul_le_mul h0 hω (abs_nonneg _) (by positivity)
  · have hb' := hp β hβ'
    rw [hW] at hb'
    exact hb'.trans ((le_add_of_nonneg_left (by positivity)).trans hfinal)

end GBLin.ShiftWeight

end

end

/- ShiftWeight -/
section

/-! A second-moment comparison, uniform in the number and multiplicities
of the shifts. Only collisions of shifts incur the logarithmic loss.
The comparison with a full period uses the same finite expectation
identity as ShiftWeightAverage. -/

noncomputable section
open Filter Finset GBLin.ShiftSel
open scoped SchwartzMap ContDiff BigOperators
namespace GBLin.ShiftWeight

private theorem save_power {X E B L : ℝ} (hx : 1 ≤ X)
    (he : 0 ≤ E) (hb : 0 ≤ B) (hl : 0 ≤ L) :
    4*(E*X^(0.999998:ℝ) + L*(2*X^(0.2805:ℝ))/X*(2*(B*X*Real.log X)))/X ≤
      4*(E+8*L*B)*X^(-(0.000001:ℝ)) := by
  have hp : 0 < X := zero_lt_one.trans_le hx
  have h₁ : X^(0.999998:ℝ) ≤ X^(0.999999:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h₂ : X^(0.2805:ℝ)*Real.log X ≤ 2*X^(0.999999:ℝ) := by
    calc
      _ ≤ X^(0.2805:ℝ)*(X^(0.5:ℝ)/0.5) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp.le (by norm_num)) (by positivity)
      _ = 2*(X^(0.2805:ℝ)*X^(0.5:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
          zero_le_two
  apply (div_le_iff₀ hp).mpr
  rw [mul_assoc _ (_^(-(0.000001:ℝ))), ← Real.rpow_add_one hp.ne',
    show -(0.000001:ℝ)+1 = 0.999999 by norm_num,
    show L*(2*X^(0.2805:ℝ))/X*(2*(B*X*Real.log X)) =
      4*L*B*(X^(0.2805:ℝ)*Real.log X) by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left h₁ he,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hl hb)]

private theorem shift_range :
    ∀ᶠ X : ℕ in atTop, 2*(2*(X:ℝ)^(0.2805:ℝ)) ≤ (X:ℝ)^(0.281:ℝ) := by
  have hl := (tendsto_rpow_atTop (show (0:ℝ) < 0.0005 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 4)] with X hx h
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  calc
    _ = 4*(X:ℝ)^(0.2805:ℝ) := by ring
    _ ≤ (X:ℝ)^(0.0005:ℝ)*(X:ℝ)^(0.2805:ℝ) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem weight_bound_off (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) (ξ : ℕ → ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {R T : ℕ},
      2 ≤ R → M ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) →
      1 ≤ G u R 2 → 0.28566 * Real.log X ≤ G u R 2 →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℤ),
      (∀ i, ((a i).natAbs:ℝ) ≤ 2 * (X:ℝ)^(0.2805:ℝ)) →
      let f := F₀ u R - series M ξ
      let g := F u R - series M ξ
      1/(X:ℝ) * (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
        K * max 0 (𝔼 i, 𝔼 j, if a i = a j then 0 else crt T g g (a i) (a j)) +
        C * (X:ℝ)^(-(0.000001:ℝ)) +
        C * Real.log X * (𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0) := by
  obtain ⟨w,L,hw⟩ := window_exists
  have hm := mass_nonneg hw
  refine ⟨mass w + 1, by positivity, ?_⟩
  intro M ξ
  obtain ⟨P,hP,hp⟩ := positive_upper u hs hc hz hu hw
  obtain ⟨Q,hQ,hq⟩ := mixed u hz hu hw M ξ
  obtain ⟨B,hB,hb⟩ := bulk_bound u hs hc hz M ξ
  let E := P+Q
  have hE : 0 < E := add_pos hP hQ
  have hL := zero_lt_one.trans_le hw.size
  let C := mass w + 4*(E+8*L*B) + 2*B
  have h₁ : mass w ≤ mass w + 1 := le_add_of_nonneg_right zero_le_one
  have h₂ : 4*(E+8*L*B) ≤ C := by
    unfold C
    exact (le_add_of_nonneg_left hm).trans (le_add_of_nonneg_right (by positivity))
  have h₃ : 2*B ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hp,hq,hb,eventually_ge_atTop 1,shift_range] with X hp' hq' hb' hx hA
  intro R T hr hmr hrx ht hmul hg hglog ι _ _ a ha f g
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hxr := zero_lt_one.trans_le hx'
  have hrx' : R ≤ X := by
    exact_mod_cast hrx.trans (Real.rpow_le_self_of_one_le hx' (by norm_num))
  have hmT : ∀ d ∈ Icc 1 M, d ∣ T := by
    intro d hd
    apply hmul
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨hd₁,hd₂.trans (hmr.trans (Nat.le_self_pow (by decide) R))⟩
  have hpe : P*(X:ℝ)^(0.999998:ℝ) ≤ E*(X:ℝ)^(0.999998:ℝ) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ.le) (by positivity)
  have hqe : Q*(X:ℝ)^(0.999998:ℝ) ≤ E*(X:ℝ)^(0.999998:ℝ) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP.le) (by positivity)
  have hh := pair_estimate hw hx ht
    (show 0 ≤ E*(X:ℝ)^(0.999998:ℝ) by positivity) (by positivity) hA
    (F_period hz hr hmul) (series_period hmT ξ) (hb' hr hrx' hglog)
    (fun _ hh hy => (hp' hh hy hr hrx ht hmul hg).trans (add_le_add_right hpe _))
    (fun _ hh hy => by
      obtain ⟨h, h'⟩ := hq' hh hy hr hmr hrx ht hmul hg
      exact ⟨h.trans hqe,h'.trans hqe⟩)
  refine (average_le_cut hw hx ht a f g (fun i j => hh (a i) (a j) (ha i) (ha j))).trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hm).trans
      (mul_le_mul_of_nonneg_right h₁ (le_max_left _ _))
  · exact (save_power hx' hE.le hB.le hL.le).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
  · refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => by split <;> norm_num)
    rw [show 2*(B*(X:ℝ)*Real.log X)/X = 2*B*Real.log X by field_simp]
    exact mul_le_mul_of_nonneg_right h₃ (Real.log_nonneg hx')

theorem weight_bound (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) (ξ : ℕ → ℝ),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {R T : ℕ},
      2 ≤ R → M ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) →
      1 ≤ G u R 2 → 0.28566 * Real.log X ≤ G u R 2 →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℤ),
      (∀ i, ((a i).natAbs:ℝ) ≤ 2 * (X:ℝ)^(0.2805:ℝ)) →
      let f := F₀ u R - series M ξ
      let g := F u R - series M ξ
      1/(X:ℝ) * (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
        K * (1/(T:ℝ) * ∑ j ∈ range T, (𝔼 i, g ((j:ℤ)+a i))^2) +
        C * (X:ℝ)^(-(0.000001:ℝ)) +
        C * Real.log X * (𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0) := by
  obtain ⟨K,hK,hk⟩ := weight_bound_off u hs hc hz hu
  refine ⟨K,hK,fun M ξ => ?_⟩
  obtain ⟨C,hC,hc'⟩ := hk M ξ
  refine ⟨C,hC,?_⟩
  filter_upwards [hc'] with X hv
  intro R T hr hmr hrx ht hmul hg hglog ι _ _ a ha f g
  refine (hv hr hmr hrx ht hmul hg hglog a ha).trans ?_
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hK.le) le_rfl) le_rfl
  refine max_le (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  have hcrt : (𝔼 i, 𝔼 j, crt T g g (a i) (a j)) =
      1/(T:ℝ) * ∑ j ∈ range T, (𝔼 i, g ((j:ℤ)+a i))^2 := by
    simp only [crt, ← expect_div, expect_sum_comm, sq, expect_mul_expect]
    rw [one_div, div_eq_inv_mul]
  refine le_trans ?_ hcrt.le
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
  by_cases h : a i = a j
  · simp only [h,↓reduceIte]
    exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity)
  · exact (ite_eq_right h).le

abbrev W (M : ℕ) (n : ℤ) : ℝ := LinnikK3Outside.SteppedVariance.model M n.natAbs

theorem model_bound (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {R T : ℕ},
      2 ≤ R → M ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) →
      1 ≤ G u R 2 → 0.28566 * Real.log X ≤ G u R 2 →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℤ),
      (∀ i, ((a i).natAbs:ℝ) ≤ 2 * (X:ℝ)^(0.2805:ℝ)) →
      let f := F₀ u R - W M
      let g := F u R - W M
      1/(X:ℝ) * (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
        K * (1/(T:ℝ) * ∑ j ∈ range T, (𝔼 i, g ((j:ℤ)+a i))^2) +
        C * (X:ℝ)^(-(0.000001:ℝ)) +
        C * Real.log X * (𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0) := by
  obtain ⟨K,hK,h⟩ := weight_bound u hs hc hz hu
  refine ⟨K,hK,fun M => ?_⟩
  have he : series M (modelCoeff M) = W M := funext (series_model M)
  rw [← he]
  exact h M (modelCoeff M)

end GBLin.ShiftWeight

end

end

/- FiberWrapDefs -/
section

/-! The interval comparison used to transfer the two-shift estimate to a fibre. -/

open Finset Filter
open scoped BigOperators
namespace GBLin.Fiber

def RealWeight (u : ℝ → ℝ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, 1 ≤ Y ∧ ∀ D : ℕ, 0 < D → Squarefree D →
    (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) →
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m],
      (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      (2:ℝ)^(d*m) ≤ (N:ℝ)^(0.2805:ℝ) →
      ∀ a ∈ Icc 1 d, ∀ b ∈ Icc 1 d,
      let f := ShiftWeight.F₀ u (cutoffR N) - ShiftSel.series D (ShiftWeight.modelCoeff D)
      1/(N:ℝ) * (∑ n ∈ Icc (1:ℤ) N,
        (𝔼 i : Fin m × Fin m, f (n + (2^a + 2^b - tupleShift d a b i)))^2) ≤ ε

end GBLin.Fiber

end

/- ShiftWeightRealCore -/
section

/-! Transfer an estimate for complete-period means to the interval.
The period is the factorial of the largest square cutoff. -/

noncomputable section
open Filter Finset GBLin.ShiftSel
open scoped ContDiff BigOperators
namespace GBLin.ShiftWeight

private theorem shift_size {N m a b d : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (h : (2:ℝ)^(d*m) ≤ (N:ℝ)^(0.2805:ℝ)) (i : Fin m × Fin m) :
    (((2^a + 2^b - tupleShift d a b i).natAbs : ℕ) : ℝ) ≤ 2 * (N:ℝ)^(0.2805:ℝ) := by
  have step {c : ℕ} (hc : c ≤ d) (t : Fin m) :
      (2:ℤ)^c ≤ 2^(c+d*t.val) ∧ (2:ℤ)^(c+d*t.val) ≤ 2^(d*m) := by
    have hl := Nat.mul_le_mul_left d (show t.val+1 ≤ m from t.isLt)
    rw [mul_add,mul_one] at hl
    exact ⟨pow_le_pow_right₀ (by norm_num) (by omega),
      pow_le_pow_right₀ (by norm_num) (by omega)⟩
  obtain ⟨ha₁,ha₂⟩ := step ha i.1
  obtain ⟨hb₁,hb₂⟩ := step hb i.2
  have he : (2^a + 2^b - tupleShift d a b i).natAbs ≤ 2*2^(d*m) := by
    have p₁ : 0 ≤ (2:ℤ)^a := by positivity
    have p₂ : 0 ≤ (2:ℤ)^b := by positivity
    have e : ((2:ℕ)^(d*m):ℤ) = 2^(d*m) := by norm_cast
    unfold tupleShift
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le_two)
  exact_mod_cast he

private theorem collision {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (a b : ℕ)
    (c : ℤ) :
    (𝔼 i : Fin m × Fin m, 𝔼 j : Fin m × Fin m,
      if c - tupleShift d a b i = c - tupleShift d a b j then (1:ℝ) else 0) ≤
      2 / (m:ℝ)^2 := by
  let : NeZero m := ⟨hm.ne'⟩
  apply expect_le univ_nonempty
  intro i _
  simpa only [sub_right_inj,eq_comm] using tupleShift_atom hd hm a b i

theorem real_weight_of {d : ℕ} (hd : 0 < d)
    (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hz : ∀ x, 1 ≤ x → u x = 0)
    (hp : ∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1)
    (henergy : ∀ ε : ℝ, 0 < ε →
      ∃ Y : ℕ, 1 ≤ Y ∧ ∀ D : ℕ, Squarefree D → (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) →
        ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 0 < T →
        (∀ q ∈ Icc 1 ((Fiber.cutoffR N)^2), q ∣ T) →
        ∀ m : ℕ, 0 < m → (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
        ∀ a b : ℕ, a ≤ d → b ≤ d → ∀ c : ℤ,
      (𝔼 i : Fin m × Fin m, 𝔼 k : Fin m × Fin m,
        if tupleShift d a b i = tupleShift d a b k then (0:ℝ) else
          crt T (F u (Fiber.cutoffR N) - series D (modelCoeff D))
            (F u (Fiber.cutoffR N) - series D (modelCoeff D))
            (c-tupleShift d a b i) (c-tupleShift d a b k)) ≤ ε) :
    Fiber.RealWeight u d := by
  intro ε hε
  obtain ⟨K,hK,hw⟩ := weight_bound_off u hs hc hz fun x => by
    rw [abs_of_nonneg (hu x).1]
    exact (hu x).2
  obtain ⟨Y,hY,he⟩ := henergy (ε/3/K) (by positivity)
  refine ⟨Y,hY,?_⟩
  intro D _ hD hpr
  obtain ⟨C,hC,hc'⟩ := hw D (modelCoeff D)
  have hlim := (tendsto_rpow_atTop (show (0:ℝ) < 0.2857 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : ∀ᶠ N : ℕ in atTop, C * (N:ℝ)^(-(0.000001:ℝ)) ≤ ε/3 := by
    have hlim' := (tendsto_rpow_neg_atTop (show (0:ℝ) < 0.000001 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hlim'.eventually (gt_mem_nhds (by positivity : 0 < ε/3/C))] with N h
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hC).mp h.le)
  filter_upwards [hc',he D hD hpr,hlim.eventually_ge_atTop 2,
    hlim.eventually_ge_atTop D,hsmall,level_gain hu hp,
    Aligned.log_div_square d (show 0 < ε/3/C by positivity)]
    with N hv he' hR hDR hs' hg hlog
  intro m _ hlen hm a ha b hb f
  let R := Fiber.cutoffR N
  let T := Nat.factorial (R^2)
  have ht : 0 < T := Nat.factorial_pos _
  have ht' : ∀ q ∈ Icc 1 (R^2), q ∣ T :=
    fun q hq => Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
  have hr : 2 ≤ R := Nat.le_floor (by simpa using hR)
  have hdR : D ≤ R := Nat.le_floor hDR
  have hr' : (R:ℝ) ≤ (N:ℝ)^(0.2857:ℝ) := Nat.floor_le (by positivity)
  have ha' := (mem_Icc.mp ha).2
  have hb' := (mem_Icc.mp hb).2
  let c : ℤ := 2^a + 2^b
  let s (i : Fin m × Fin m) := c - tupleShift d a b i
  refine (hv hr hdR hr' ht ht' hg.2.2 hg.1 s (shift_size ha' hb' hm)).trans ?_
  have h₁ := he' T ht ht' m (NeZero.pos _) hlen a b ha' hb' c
  have h₂ : C*Real.log N*(𝔼 i, 𝔼 j, if s i = s j then (1:ℝ) else 0) ≤ ε/3 := by
    refine (mul_le_mul_of_nonneg_left (collision hd (NeZero.pos m) a b c)
      (mul_nonneg hC.le (Real.log_natCast_nonneg _))).trans ?_
    rw [show C*Real.log N*(2/(m:ℝ)^2) = 2*Real.log N/(m:ℝ)^2*C by ring]
    exact (le_div_iff₀ hC).mp (hlog m hlen)
  simp only [s,sub_right_inj] at h₂ ⊢
  have h₃ := (le_div_iff₀ hK).mp (max_le (by positivity) h₁)
  rw [mul_comm _ K] at h₃
  exact (add_le_add (add_le_add h₃ hs') h₂).trans_eq (by ring)

end GBLin.ShiftWeight

end

end
