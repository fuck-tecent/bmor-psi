import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftAverage
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.FiberTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ConditionalTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.CutToGrid

/- FiberWrapGrowth -/
section

/-!
Pointwise control at the cyclic boundary. We use the Selberg
coefficient bound and a divisor estimate, each with exponent 1/10.
The resulting squared bound costs N^(2/5).
-/

noncomputable section
open Finset Filter GBLin.ShiftSel LinnikK3Outside.SteppedVariance
namespace GBLin.Fiber.Wrap

private theorem bounded_series {R n : ℕ} {α : ℕ → ℝ} {B : ℝ}
    (hn : 0 < n) (hB : 0 ≤ B) (hα : ∀ q ∈ Icc 1 R, |α q| ≤ B) :
    |series R α n| ≤ (n.divisors.card:ℝ) * B := by
  let s := (Icc 1 R).filter (fun q => q ∣ n)
  have hsub : s ⊆ n.divisors := fun _ h =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hn.ne'⟩
  simp only [series, Int.natCast_dvd_natCast, ← sum_filter]
  calc
    _ ≤ ∑ q ∈ s, |α q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ s, B := sum_le_sum fun _ h => hα _ (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hB

theorem F_growth (u : ℝ → ℝ) (hu : ∀ x, |u x| ≤ 1)
    (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hG : ∀ᶠ N : ℕ in atTop, 1 ≤ G u (cutoffR N) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ N →
      |F u (cutoffR N) n| ≤ C * (N:ℝ)^(0.2:ℝ) := by
  obtain ⟨A,hA,hcoef⟩ := coefficient_cost 0.1 (by norm_num)
  obtain ⟨B,hB,hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.1 (by norm_num)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.2857)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨B*A, by positivity, ?_⟩
  filter_upwards [hG, hpow.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with N hg hp hN n hn hn'
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hR : 2 ≤ cutoffR N := Nat.le_floor (by simpa using hp)
  have hRN : cutoffR N ≤ N := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.2857:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have ha : (cutoffR N:ℝ)^(0.1:ℝ) ≤ (N:ℝ)^(0.1:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hRN) (by norm_num)
  have hb : (n:ℝ)^(0.1:ℝ) ≤ (N:ℝ)^(0.1:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn') (by norm_num)
  rw [F, ← series_eq u hR hz, abs_div, abs_of_nonneg (zero_le_one.trans hg)]
  calc
    _ ≤ |series (cutoffR N ^ 2) (sqCoef u (cutoffR N)) n| :=
      div_le_self (abs_nonneg _) hg
    _ ≤ (n.divisors.card : ℝ) * (A * (cutoffR N:ℝ)^(0.1:ℝ)) :=
      bounded_series hn (by positivity) (hcoef _ _ hR hu).1
    _ ≤ (B * (N:ℝ)^(0.1:ℝ)) * (A * (N:ℝ)^(0.1:ℝ)) :=
      mul_le_mul ((hdiv n hn).trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : (0:ℝ) < N)]
      norm_num

theorem site_le {r M T : ℕ} [NeZero T] (hr : r < M) (t : ZMod T) :
    r + M*t.val ≤ M*T := by
  have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt t.val_lt)
  rw [Nat.mul_succ] at h
  omega

def diff (u : ℝ → ℝ) (M T E r : ℕ) [NeZero T] : ZMod T → ℝ :=
  selSite u M T r - fun t => model E (r + M*t.val)

theorem diff_le {u : ℝ → ℝ} {M T E r : ℕ} [NeZero T] {C : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hrM : r < M)
    (hf : ∀ n : ℕ, 0 < n → n ≤ M*T → |F u (cutoffR (M*T)) n| ≤ C * ((M*T:ℕ):ℝ)^(0.2:ℝ))
    (t : ZMod T) :
    |diff u M T E r t| ≤ (C + (E:ℝ) / E.totient) * ((M*T:ℕ):ℝ)^(0.2:ℝ) := by
  have hn : (1:ℝ) ≤ ((M*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hM (NeZero.pos T)
  rw [diff, Pi.sub_apply, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [selSite, abs_mul, abs_of_nonneg (SiteHigh.normW_range hM).1,
      ← Int.natCast_mul, ← Int.natCast_add]
    exact (mul_le_of_le_one_left (abs_nonneg _) (SiteHigh.normW_range hM).2).trans
      (hf _ (by positivity) (site_le hrM t))
  · refine le_trans (b := (E:ℝ) / E.totient) ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hn (by norm_num)))
    unfold model
    split
    · exact le_of_eq (abs_of_nonneg (by positivity))
    · rw [abs_zero]
      positivity

theorem mul_atTop {M : ℕ} (hM : 0 < M) :
    Tendsto (fun T : ℕ => M*T) atTop atTop :=
  tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id

theorem boundary {M : ℕ} (hM : 0 < M) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∀ L : ℕ, (2:ℝ)^L ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ) →
      2 * (2:ℝ)^L * (B * ((M*T:ℕ):ℝ)^(0.2:ℝ))^2 / T ≤ δ := by
  have hlim : Tendsto (fun T : ℕ => ((M*T:ℕ):ℝ)^(0.3195:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (0.3195 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp (mul_atTop hM))
  filter_upwards [hlim.eventually_ge_atTop ((2*B^2*M) / δ), eventually_gt_atTop 0]
    with T hlarge ht L hpow
  have hn : (0:ℝ) < ((M*T:ℕ):ℝ) := by positivity
  rw [div_le_iff₀ (by positivity : 0 < (T:ℝ))]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M:ℝ))
  calc
    _ ≤ 2 * ((M*T:ℕ):ℝ)^(0.2805:ℝ) * (B * ((M*T:ℕ):ℝ)^(0.2:ℝ))^2 * M := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (sq_nonneg _)) (by positivity)
    _ = ((M*T:ℕ):ℝ)^(0.6805:ℝ) * (2 * B^2 * M) := by
      rw [show (0.6805:ℝ) = 0.2805 + (0.2+0.2) by norm_num,
        Real.rpow_add hn, Real.rpow_add hn]
      ring
    _ ≤ ((M*T:ℕ):ℝ)^(0.6805:ℝ) * (((M*T:ℕ):ℝ)^(0.3195:ℝ) * δ) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hlarge) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hn, show (0.6805:ℝ) + 0.3195 = 1 by norm_num,
        Real.rpow_one, Nat.cast_mul]
      ring

end GBLin.Fiber.Wrap

end

end

/- FiberWheelCRT -/
section

/-!
For each prime the two translated unit indicators exclude either one
or two residues. The complete mean of their product factors by the
Chinese remainder isomorphism for a squarefree modulus.
-/

noncomputable section
open Finset LinnikK3Outside.SteppedVariance
open scoped BigOperators Classical
namespace GBLin.Fiber.Wheel

def w (E : ℕ) (x : ZMod E) : ℝ :=
  if IsUnit x then (E:ℝ) / E.totient else 0

theorem model_eq (E n : ℕ) : model E n = w E n := by
  simp only [model, w, ZMod.isUnit_iff_coprime]

theorem w_nonneg (E : ℕ) (x : ZMod E) : 0 ≤ w E x := by
  unfold w
  split <;> positivity

theorem w_mean (E : ℕ) [NeZero E] : (𝔼 x, w E x) = 1 := by
  have hp := NeZero.pos E
  have ht := Nat.totient_pos.mpr hp
  have hc : (univ.filter (fun x : ZMod E => IsUnit x)).card = E.totient := by
    rw [← ZMod.card_units_eq_totient, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x => x.property.unit
        invFun := fun u => ⟨u.val, u.isUnit⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Units.ext rfl }
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have he : (∑ x, w E x) =
      ∑ _x ∈ univ.filter (fun x : ZMod E => IsUnit x), (E:ℝ)/E.totient := by
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by by_cases h : IsUnit x <;> simp only [w, h, ite_true, ite_false]
  rw [he, sum_const, nsmul_eq_mul, hc]
  field_simp

def corr (E : ℕ) [NeZero E] (z : ℤ) : ℝ :=
  𝔼 x : ZMod E, w E x * w E (x + z)

private theorem w_prod {p E : ℕ} (hc : p.Coprime E) (x : ZMod (p*E)) :
    w (p*E) x =
      w p (ZMod.chineseRemainder hc x).1 * w E (ZMod.chineseRemainder hc x).2 := by
  have h : IsUnit x ↔ IsUnit (ZMod.chineseRemainder hc x).1 ∧
      IsUnit (ZMod.chineseRemainder hc x).2 :=
    (isUnit_map_iff (ZMod.chineseRemainder hc) x).symm.trans Prod.isUnit_iff
  simp only [w, h, Nat.totient_mul hc, Nat.cast_mul]
  split_ifs <;> first | ring1 | tauto

private theorem corr_prod {p E : ℕ} [NeZero p] [NeZero E] (hc : p.Coprime E) (z : ℤ) :
    corr (p*E) z = corr p z * corr E z := by
  unfold corr
  rw [expect_mul_expect, ← expect_product', univ_product_univ]
  refine Fintype.expect_equiv (ZMod.chineseRemainder hc).toEquiv _ _ ?_
  intro x
  simp only [w_prod hc, map_add, map_intCast, Prod.fst_add, Prod.snd_add,
    Prod.fst_intCast, Prod.snd_intCast, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
  ring

def factor (p : ℕ) (z : ℤ) : ℝ :=
  1 + (((3:ℝ)^24 - 1) / p * if p ∣ z.natAbs then 1 else 0)

private theorem corr_prime {p : ℕ} [NeZero p] (hp : p.Prime) (z : ℤ) :
    corr p z ≤ factor p z := by
  let : Fact p.Prime := ⟨hp⟩
  let R := (p:ℝ) / p.totient
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ) - 1 := by linarith
  have ht : R = p / ((p:ℝ)-1) := by
    unfold R
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hw (x : ZMod p) : w p x = if x = 0 then 0 else R := by
    simp only [w, isUnit_iff_ne_zero, ne_eq, ite_not, R]
  by_cases hz : (z : ZMod p) = 0
  · have hd := Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz)
    have hh (x : ZMod p) : w p x * w p (x + z) = R * w p x := by
      rw [hz, add_zero, hw]
      split <;> simp
    rw [factor, ite_eq_left hd, mul_one, corr]
    simp_rw [hh, ← mul_expect, w_mean, mul_one, ht]
    have hp0 : (0:ℝ) < p := by linarith
    calc
      _ ≤ 1 + 2 / (p:ℝ) := by field_simp; nlinarith
      _ ≤ _ := by gcongr; norm_num
  have hd : ¬p ∣ z.natAbs := fun h => hz
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd_left.mpr h))
  have hh (x : ZMod p) :
      w p x * w p (x + z) = R * w p x - if x = -(z : ZMod p) then R^2 else 0 := by
    by_cases hx : x = -(z : ZMod p)
    · subst x
      rw [neg_add_cancel, hw, hw, ite_eq_right (neg_ne_zero.mpr hz)]
      simp [sq]
    · have hn : x + z ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
      rw [hw (x+z), ite_eq_right hn, ite_eq_right hx, sub_zero, mul_comm]
  rw [factor, ite_eq_right hd, mul_zero, add_zero, corr]
  simp_rw [hh, expect_sub_distrib, ← mul_expect, w_mean, mul_one]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_ite_eq', ite_eq_left (mem_univ _), ht]
  have hp0 : (0:ℝ) < p := by linarith
  field_simp
  nlinarith

private theorem corr_product (z : ℤ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (E : ℕ) [NeZero E] (hE : E = ∏ p ∈ S, p) :
    corr E z ≤ ∏ p ∈ S, factor p z := by
  induction S using Finset.induction_on generalizing E with
  | empty =>
    rw [prod_empty] at hE
    subst E
    have hw (x : ZMod 1) : w 1 x = 1 := by
      have h : IsUnit x := Subsingleton.elim (1 : ZMod 1) x ▸ isUnit_one
      rw [w, ite_eq_left h]; simp
    simp [corr, hw]
  | @insert p S hn ih =>
    rw [prod_insert hn] at hE ⊢
    have hp := hs p (mem_insert_self p S)
    have hs' (q : ℕ) (hq : q ∈ S) : q.Prime := hs q (mem_insert_of_mem hq)
    let D := ∏ q ∈ S, q
    have hp' : NeZero p := ⟨hp.ne_zero⟩
    have hD : NeZero D := ⟨(prod_pos fun q hq => (hs' q hq).pos).ne'⟩
    have hc : p.Coprime D := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hn (h.symm ▸ hq))
    subst E
    rw [corr_prod hc]
    have hn' (n : ℕ) [NeZero n] : 0 ≤ corr n z :=
      expect_nonneg fun _ _ => mul_nonneg (w_nonneg _ _) (w_nonneg _ _)
    exact mul_le_mul (corr_prime hp z) (ih hs' D rfl) (hn' D)
      ((hn' p).trans (corr_prime hp z))

theorem corr_le {E : ℕ} [NeZero E] (hs : Squarefree E) (z : ℤ) :
    corr E z ≤ ∏ p ∈ E.primeFactors, factor p z :=
  corr_product z E.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    E (Nat.prod_primeFactors_of_squarefree hs).symm

end GBLin.Fiber.Wheel

end

end

/- FiberWheelOrder -/
section

/-!
A finite expansion of the exceptional primes in a pair of translates.
The argument uses the conditional collision bound in TupleShiftCount.
The complete-modulus error is explicit and depends only on the fixed
wheel and the number of sampled exponents.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace GBLin.Fiber.Wheel

def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, (((3:ℝ)^24-1) / p)

def cost (E : ℕ) : ℝ := ∑ s ∈ E.primeFactors.powerset, weight s

private theorem weight_nn (s : Finset ℕ) : 0 ≤ weight s :=
  prod_nonneg fun _ _ => div_nonneg (by norm_num) (by positivity)

theorem cost_nn (E : ℕ) : 0 ≤ cost E := sum_nonneg fun s _ => weight_nn s

private theorem corr_sum {E : ℕ} [NeZero E] (hs : Squarefree E) (z : ℤ) :
    corr E z ≤ ∑ t ∈ E.primeFactors.powerset,
      weight t * if (∏ p ∈ t, p) ∣ z.natAbs then 1 else 0 := by
  refine (corr_le hs z).trans ?_
  unfold factor
  rw [prod_one_add]
  refine sum_le_sum fun t ht => ?_
  rw [prod_mul_distrib]
  by_cases hd : (∏ p ∈ t, p) ∣ z.natAbs
  · have he (p : ℕ) (hp : p ∈ t) : p ∣ z.natAbs :=
      (dvd_prod_of_mem id hp).trans hd
    rw [ite_eq_left hd, prod_eq_one (f := fun p => if p ∣ z.natAbs then (1:ℝ) else 0)
      (fun p hp => ite_eq_left (he p hp))]
    exact le_rfl
  · obtain ⟨p,hp,hn⟩ : ∃ p ∈ t, ¬ p ∣ z.natAbs := by
      by_contra! h
      apply hd
      rw [← Int.ofNat_dvd_left, Nat.cast_prod]
      refine prod_dvd_of_coprime ?_ (fun p hp => Int.ofNat_dvd_left.mpr (h p hp))
      intro p hp q hq hpq
      have hh (r : ℕ) (hr : r ∈ t) := Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hr)
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hh p hp) (hh q hq)).mpr hpq)
    rw [ite_eq_right hd, prod_eq_zero hp (f := fun p => if p ∣ z.natAbs then (1:ℝ) else 0)
      (ite_eq_right hn), mul_zero, mul_zero]

private theorem corr_average {E m d M : ℕ} [NeZero E] [NeZero m] {η : ℝ}
    (hs : Squarefree E) (hc : E.Coprime M) (h2 : 2 ∣ M)
    (ho : TupleOrder d M (3^24-1) (1+η)) (a b : ℕ) (z : ℤ) :
    (𝔼 i : Fin m × Fin m, corr E (tupleShift d a b i - z)) ≤
      1+η + cost E / m := by
  have hp (p : ℕ) (h : p ∈ E.primeFactors) : p.Prime ∧ ¬ p ∣ M := by
    have hpr := Nat.prime_of_mem_primeFactors h
    exact ⟨hpr, hpr.coprime_iff_not_dvd.mp
      (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h))⟩
  refine le_trans (expect_le_expect fun i _ => corr_sum hs (tupleShift d a b i - z))
    (le_trans ?_ (add_le_add (ho E.primeFactors hp) le_rfl))
  rw [expect_sum_comm, cost, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hq : 0 < ∏ p ∈ t, p := prod_pos fun p h => (hp p (mem_powerset.mp ht h)).1.pos
  have hcop : Nat.Coprime 2 (∏ p ∈ t, p) := by
    refine Nat.Coprime.prod_right fun p h => ?_
    obtain ⟨hp, hn⟩ := hp p (mem_powerset.mp ht h)
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (fun he => hn (he ▸ h2))
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left
    (TupleShift.divisibility (NeZero.pos m) hq hcop d a b z) (weight_nn t)).trans_eq ?_
  rw [mul_add, mul_one_div, mul_one_div]
  rfl

private theorem shifted_corr {E : ℕ} [NeZero E] (u v : ℤ) :
    (𝔼 x : ZMod E, (w E (x-u) - 1) * (w E (x-v) - 1)) = corr E (u-v) - 1 := by
  have he (z : ℤ) : (𝔼 x : ZMod E, w E (x-z)) = 1 :=
    (Fintype.expect_equiv (Equiv.subRight (z:ZMod E)) _ _ (fun _ => rfl)).trans (w_mean E)
  have hprod : (𝔼 x : ZMod E, w E (x-u) * w E (x-v)) = corr E (u-v) := by
    unfold corr
    refine Fintype.expect_equiv (Equiv.subRight (u:ZMod E)) _ _ ?_
    intro x
    change _ = w E (x-u) * w E (x-u+((u-v:ℤ):ZMod E))
    rw [Int.cast_sub, sub_add_sub_cancel]
  simp only [sub_mul, mul_sub, one_mul, mul_one, expect_sub_distrib,
    Fintype.expect_const, he, hprod]
  ring

def centered (E d m a b : ℕ) (x : ZMod E) : ℝ :=
  𝔼 i : Fin m × Fin m, (w E (x - tupleShift d a b i) - 1)

theorem complete {E m d M : ℕ} [NeZero E] [NeZero m] {η : ℝ}
    (hs : Squarefree E) (hc : E.Coprime M) (h2 : 2 ∣ M)
    (ho : TupleOrder d M (3^24-1) (1+η)) (a b : ℕ) :
    (𝔼 x : ZMod E, centered E d m a b x ^ 2) ≤ η + cost E / m := by
  let u := tupleShift (m := m) d a b
  simp only [centered, sq, expect_mul_expect]
  rw [expect_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [expect_comm]
  simp_rw [shifted_corr]
  rw [expect_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  rw [expect_sub_distrib, Fintype.expect_const]
  have h := corr_average (m := m) hs hc h2 ho a b (u i)
  exact (sub_le_sub_right h 1).trans_eq (by ring)

end GBLin.Fiber.Wheel

end

end

/- FiberWheelWrap -/
section

/-!
Compare the cyclic sample on ZMod T with a complete average on ZMod E.
Only the initial interval of length twice the largest shift can wrap
around. On the rest, the two subtractions have their integral values.
-/

noncomputable section
open Finset LinnikK3Outside.SteppedVariance
open scoped BigOperators
namespace GBLin.Fiber.Wheel

variable {T E : ℕ} [NeZero T] [NeZero E]

private theorem folds (f : ZMod E → ℝ) (hf : ∀ x, 0 ≤ f x) (hsize : 4*E ≤ T) :
    (𝔼 t : ZMod T, f t.val) ≤ (5/4) * (𝔼 x, f x) := by
  have he := NeZero.pos E
  have ht := NeZero.pos T
  let F (t : ZMod T) := ((t.val : ZMod E), t.val/E)
  have hv (t : ZMod T) : (F t).1.val + E * (F t).2 = t.val := by
    simp only [F, ZMod.val_natCast, Nat.mod_add_div]
  have hc : (∑ t : ZMod T, f t.val) ≤
      ∑ p ∈ univ ×ˢ range (T/E+1), f (p.1 : ZMod E) := by
    refine sum_le_sum_of_injOn F ?_ ?_ (fun _ _ => le_rfl) (fun p _ _ => hf _)
    · intro t _ u _ h
      apply ZMod.val_injective T
      rw [← hv t, h, hv]
    · intro p hp
      obtain ⟨t, _, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_univ _,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right t.val_lt.le))⟩
  rw [sum_product] at hc
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hc
  have hw : ((T/E+1:ℕ):ℝ) * E ≤ 5/4 * T := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 : ((T/E:ℕ):ℝ) * E ≤ T := by exact_mod_cast Nat.div_mul_le_self T E
    have h2 : 4 * (E:ℝ) ≤ T := by exact_mod_cast hsize
    linarith
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ZMod.card, ZMod.card]
  refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm, mul_right_comm (5/4:ℝ)]
  exact mul_le_mul_of_nonneg_right hw (sum_nonneg fun x _ => hf x)

theorem initial (B : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    (𝔼 t : ZMod T, if t.val < n then B else 0) ≤ n * B / T := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, ← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun t : ZMod T => t.val < n)).card ≤ n := by
    conv_rhs => rw [← card_range n]
    exact card_le_card_of_injOn ZMod.val
      (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ h => ZMod.val_injective _ h)
  gcongr

def loss (E : ℕ) : ℝ := ((E:ℝ) / E.totient + 1)^2

def fiber (T E M r : ℕ) [NeZero T] (t : ZMod T) : ℝ := model E (r+M*t.val)-1

private theorem fiber_bound (E M r : ℕ) (t : ZMod T) :
    |fiber T E M r t| ≤ (E:ℝ) / E.totient + 1 := by
  rw [fiber, model_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_of_nonneg (w_nonneg _ _)]
  apply add_le_add_left
  unfold w
  split
  · exact le_rfl
  · positivity

variable {M d m : ℕ}

theorem shift_pair (hM : 0 < M)
    (hd : ∀ a : Fin d, ∀ i : Fin m, M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (a b : Fin d) (i : Fin m × Fin m) (t : ZMod T) (ht : 2 * 2^(d*m) ≤ t.val)
    (r : ℕ) :
    r + M * (t - shifts T M d m a i.1 - shifts T M d m b i.2).val +
      (2^(a.val+1+d*i.1.val) + 2^(b.val+1+d*i.2.val)) =
      r + M*t.val + 2^(a.val+1) + 2^(b.val+1) := by
  let h := tupleH M d a i.1 + tupleH M d b i.2
  have ha := TuplePeriodic.H_le a i.1 (hd a i.1)
  have hb := TuplePeriodic.H_le b i.2 (hd b i.2)
  have hv : h ≤ t.val := by
    have ha' := (Nat.le_mul_of_pos_right _ hM).trans ha
    have hb' := (Nat.le_mul_of_pos_right _ hM).trans hb
    exact (Nat.add_le_add ha' hb').trans (by rwa [← two_mul])
  have he : t - shifts T M d m a i.1 - shifts T M d m b i.2 =
      ((t.val - h:ℕ) : ZMod T) := by
    rw [Nat.cast_sub hv, ZMod.natCast_zmod_val, sub_sub, show h = _ from rfl, Nat.cast_add]
    rfl
  rw [he, ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt t.val_lt),
    ← TuplePeriodic.H_eq a i.1 (hd a i.1), ← TuplePeriodic.H_eq b i.2 (hd b i.2)]
  have hm := congrArg (fun y => M * y) (Nat.sub_add_cancel hv)
  dsimp only [h] at hm ⊢
  exact by linear_combination (norm := ring) hm

private def offset (E r M : ℕ) (a b : Fin d) (x : ZMod E) : ZMod E :=
  r + (M:ZMod E)*x + 2^(a.val+1) + 2^(b.val+1)

private theorem offset_bijective (hc : E.Coprime M) (r : ℕ) (a b : Fin d) :
    Function.Bijective (offset E r M a b) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  exact ((ZMod.isUnit_iff_coprime _ _).mpr hc.symm).mul_right_inj.mp
    (add_left_cancel (add_right_cancel (add_right_cancel h)))

omit [NeZero E] in
private theorem centered_eq (hM : 0 < M)
    (hd : ∀ a : Fin d, ∀ i : Fin m, M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (a b : Fin d) (t : ZMod T) (ht : 2 * 2^(d*m) ≤ t.val) (r : ℕ) :
    CP.back (shifts T M d m) a (CP.back (shifts T M d m) b (fiber T E M r)) t =
      centered E d m (a.val+1) (b.val+1) (offset E r M a b t.val) := by
  unfold CP.back centered
  rw [← expect_product', univ_product_univ]
  refine expect_congr rfl fun i _ => ?_
  unfold fiber
  rw [model_eq]
  congr 2
  apply eq_sub_of_add_eq
  have he := congrArg (fun n : ℕ => (n : ZMod E)) (shift_pair hM hd a b i t ht r)
  unfold offset tupleShift
  push_cast at he ⊢
  exact he

theorem finite_bound [NeZero m] {η : ℝ}
    (hM : 0 < M) (h2 : 2 ∣ M) (ho : TupleOrder d M (3^24-1) (1+η))
    (hs : Squarefree E) (hc : E.Coprime M) (hsize : 4*E ≤ T)
    (hd : ∀ a : Fin d, ∀ i : Fin m, M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (r : ℕ) (a b : Fin d) :
    CP.sqMean (CP.back (shifts T M d m) a (CP.back (shifts T M d m) b (fiber T E M r))) ≤
      5/4 * (η + cost E / m) + 2 * (2:ℝ)^(d*m) * loss E / T := by
  let n : ℕ := 2 * 2^(d*m)
  let f (x : ZMod E) := centered E d m (a.val+1) (b.val+1) (offset E r M a b x)^2
  have havg : (𝔼 x, f x) ≤ η + cost E / m := by
    refine le_trans (le_of_eq ?_) (complete (m:=m) hs hc h2 ho (a.val+1) (b.val+1))
    exact Fintype.expect_equiv (Equiv.ofBijective _ (offset_bijective hc r a b)) _ _ fun _ => rfl
  have hf (x) : 0 ≤ f x := sq_nonneg _
  have hl : 0 ≤ loss E := sq_nonneg _
  calc
    _ ≤ 𝔼 t : ZMod T, (f t.val + if t.val < n then loss E else 0) := by
      refine expect_le_expect fun t _ => ?_
      by_cases ht : t.val < n
      · rw [ite_eq_left ht]
        refine le_trans ?_ (le_add_of_nonneg_left (hf _))
        unfold CP.back
        refine (CP.sq_expect _).trans (expect_le univ_nonempty fun i _ =>
          (CP.sq_expect _).trans (expect_le univ_nonempty fun j _ => ?_))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (fiber_bound _ _ _ _) _
      · rw [ite_eq_right ht, add_zero, centered_eq hM hd a b t (le_of_not_gt ht) r]
    _ ≤ _ := by
      rw [expect_add_distrib]
      refine add_le_add ((folds f hf hsize).trans (mul_le_mul_of_nonneg_left havg (by norm_num))) ?_
      simpa only [n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using initial (T:=T) _ hl n

end GBLin.Fiber.Wheel

end

end

/- FiberWrapTransfer -/
section

/-!
The real sample on a residue class is a restriction of a sum of
squares. On the interval where subtractions do not wrap, the two
translations agree exactly with the prescribed shifts on the integers.
-/

noncomputable section
open Finset LinnikK3Outside.SteppedVariance
open scoped BigOperators
namespace GBLin.Fiber.Wrap

variable {M T E d m r : ℕ} [NeZero T]

def remainder (u : ℝ → ℝ) (M T E : ℕ) : ℤ → ℝ :=
  ShiftWeight.F₀ u (cutoffR (M*T)) - ShiftSel.series (M*E) (ShiftWeight.modelCoeff (M*E))

def sample (d m a b : ℕ) (f : ℤ → ℝ) (n : ℤ) : ℝ :=
   𝔼 i : Fin m × Fin m, f (n + (2^a + 2^b - tupleShift d a b i))

private theorem on_class (u : ℝ → ℝ) (hM : 0 < M) (hE : 0 < E) (hc : E.Coprime M)
    (hr : 0 < r) (hrc : r.Coprime M) (t : ZMod T) :
    diff u M T E r t = normW M * remainder u M T E ((r+M*t.val:ℕ):ℤ) := by
  have hn : (r + M*t.val).Coprime M := (Nat.coprime_add_mul_left_left _ _ _).mpr hrc
  have hn' : ((r + M*t.val:ℕ):ℤ) ≠ 0 := by positivity
  rw [diff, Pi.sub_apply, selSite, ← Int.natCast_mul, ← Int.natCast_add,
    remainder, Pi.sub_apply, ShiftWeight.F₀, ite_eq_right hn', ShiftWeight.series_model,
    Int.natAbs_natCast, mul_sub, SiteHigh.local_model hM hE hc hn]

private theorem real_sample (u : ℝ → ℝ) (hM : 0 < M) (hE : 0 < E) (hc : E.Coprime M)
    (hr : 0 < r) (hrc : r.Coprime M) (hd : shiftDiv d m M)
    (a b : Fin d) (t : ZMod T) (ht : 2 * 2^(d*m) ≤ t.val) :
    CP.back (shifts T M d m) a (CP.back (shifts T M d m) b (diff u M T E r)) t =
      normW M * sample d m (a.val+1) (b.val+1) (remainder u M T E) ((r+M*t.val:ℕ):ℤ) := by
  unfold CP.back sample
  rw [← expect_product', univ_product_univ, mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [on_class u hM hE hc hr hrc]
  congr 2
  have h := congrArg (fun n : ℕ => (n:ℤ)) (Wheel.shift_pair hM hd a b i t ht r)
  unfold tupleShift
  push_cast at h ⊢
  linear_combination h

private theorem sum_class (hM : 0 < M) (hr : 0 < r) (hrM : r < M) (f : ℤ → ℝ) :
    (𝔼 t : ZMod T, f ((r+M*t.val:ℕ):ℤ)^2) ≤
      (M:ℝ) * (1/((M*T:ℕ):ℝ) * ∑ n ∈ Icc (1:ℤ) (M*T:ℕ), f n ^ 2) := by
  have ht := NeZero.pos T
  have hs : (∑ t : ZMod T, f ((r+M*t.val:ℕ):ℤ)^2) ≤
      ∑ n ∈ Icc (1:ℤ) (M*T:ℕ), f n ^ 2 := by
    refine sum_le_sum_of_injOn (fun t => ((r+M*t.val:ℕ):ℤ)) ?_ ?_
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · intro t _ w _ eq
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hM
        (Nat.add_left_cancel (Int.ofNat_inj.mp eq)))
    · intro n hn
      obtain ⟨t, _, rfl⟩ := mem_image.mp hn
      have hx : 1 ≤ r+M*t.val := Nat.le_add_right_of_le hr
      exact mem_Icc.mpr ⟨by exact_mod_cast hx, by exact_mod_cast site_le hrM t⟩
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans_eq ?_
  simp only [Nat.cast_mul]
  field_simp

theorem transfer {u : ℝ → ℝ} [NeZero m] (hM : 0 < M) (hE : 0 < E) (hc : E.Coprime M)
    (hr : 0 < r) (hrM : r < M) (hrc : r.Coprime M) (hd : shiftDiv d m M)
    (a b : Fin d) {B : ℝ} (hB : ∀ t, |diff u M T E r t| ≤ B) :
    CP.sqMean (CP.back (shifts T M d m) a (CP.back (shifts T M d m) b (diff u M T E r))) ≤
      (M:ℝ) * (1/((M*T:ℕ):ℝ) * ∑ n ∈ Icc (1:ℤ) (M*T:ℕ),
        sample d m (a.val+1) (b.val+1) (remainder u M T E) n ^ 2) +
        2 * (2:ℝ)^(d*m) * B^2 / T := by
  let A := sample d m (a.val+1) (b.val+1) (remainder u M T E)
  let N : ℕ := 2 * 2^(d*m)
  calc
    _ ≤ 𝔼 t : ZMod T, (A ((r+M*t.val:ℕ):ℤ)^2 + if t.val < N then B^2 else 0) := by
      refine expect_le_expect fun t _ => ?_
      by_cases ht : t.val < N
      · rw [ite_eq_left ht]
        refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
        unfold CP.back
        refine (CP.sq_expect _).trans (expect_le univ_nonempty fun i _ =>
          (CP.sq_expect _).trans (expect_le univ_nonempty fun j _ => ?_))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB _) _
      · rw [ite_eq_right ht, add_zero, real_sample u hM hE hc hr hrc hd a b t (le_of_not_gt ht),
          mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (SiteHigh.normW_range hM).1 (SiteHigh.normW_range hM).2)
    _ ≤ _ := by
      rw [expect_add_distrib]
      refine add_le_add (sum_class hM hr hrM A) ?_
      simpa only [N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        using Wheel.initial (T:=T) _ (sq_nonneg B) N

end GBLin.Fiber.Wrap

end

end

/- FiberWrap -/
section

/-! Transfer the real interval mean-square estimate to each reduced fibre. -/

open Finset Filter LinnikK3Outside.SteppedVariance
namespace GBLin.Fiber

theorem wrap_bound (u : ℝ → ℝ) (hu : ∀ x, |u x| ≤ 1)
    (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hG : ∀ᶠ N : ℕ in atTop, 1 ≤ ShiftSel.G u (cutoffR N) 2)
    (M d : ℕ) (hM : 0 < M) (hsM : Squarefree M) (h : RealWeight u d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ E : ℕ, 0 < E → Squarefree E → E.Coprime M →
      (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M*E) →
      ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m] (r : ℕ),
        0 < r → r < M → r.Coprime M → aligned d m M T → shiftDiv d m M →
        CP.TwoWeight (shifts T M d m)
          (selSite u M T r - fun t : ZMod T => model E (r+M*t.val)) ε := by
  obtain ⟨C,_,hg⟩ := Wrap.F_growth u hu hz hG
  obtain ⟨Y,hY,hy⟩ := h (ε^2/2/M) (by positivity)
  refine ⟨Y,hY,?_⟩
  intro E hE hsE hc hpr
  have hs : Squarefree (M*E) := Nat.squarefree_mul_iff.mpr ⟨hc.symm,hsM,hsE⟩
  have hrw := hy _ (Nat.mul_pos hM hE) hs hpr
  filter_upwards [(Wrap.mul_atTop hM).eventually hrw, (Wrap.mul_atTop hM).eventually hg,
    Wrap.boundary hM (C + (E:ℝ) / E.totient) (by positivity : 0 < ε^2/2)]
    with T hav hf hb _ m _ r hr hrM hrc hal hd a b
  have hi (v : Fin d) : v.val+1 ∈ Icc 1 d := mem_Icc.mpr ⟨Nat.succ_pos _, v.isLt⟩
  have hmain := hav m hal.1 hal.2 _ (hi b) _ (hi a)
  have hdiff := Wrap.diff_le (E:=E) (u:=u) hM hr hrM hf
  refine (Wrap.transfer hM hE hc hr hrM hrc hd b a hdiff).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg M))
    (hb _ hal.2)).trans_eq ?_
  field_simp
  ring

end GBLin.Fiber

end

/- FiberWheel -/
section

/-!
The two backwards averages on each fibre approximate the complete
mean of a fixed extra wheel. The error at the cyclic boundary decays
by the upper length condition. The collision error tends to zero by
the lower length condition, with the wheel fixed.
-/

noncomputable section
open Filter LinnikK3Outside.SteppedVariance
namespace GBLin.Fiber

theorem wheel_bound (M d : ℕ) [NeZero d] (hM : 0 < M) (h2 : 2 ∣ M)
    {η : ℝ} (hη : 0 < η) (ho : TupleOrder d M (3^24-1) (1+η))
    (E : ℕ) (he : 0 < E) (hs : Squarefree E) (hc : E.Coprime M) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m] (r : ℕ),
      (∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1)) →
      (Real.log ((M*T:ℕ):ℝ))^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      (2:ℝ)^(d*m) ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ) →
      CP.TwoWeight (shifts T M d m)
        (fun t : ZMod T => model E (r+M*t.val)-1) (Real.sqrt (2*η)) := by
  let : NeZero E := ⟨he.ne'⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (Wheel.cost E / (η/4))
  have hgo : Tendsto (fun T : ℕ => M*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id
  have hlim : Tendsto (fun T : ℕ => ((M*T:ℕ):ℝ)^(0.7195:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (0.7195 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp hgo)
  filter_upwards [eventually_ge_atTop (4*E),
    hgo.eventually (Pressure.Minor.seq_growth (eventually_ge_atTop (d*m₀))),
    hlim.eventually_ge_atTop ((2 * (M:ℝ) * Wheel.loss E) / (η/4))]
    with T hsize hlen hlim' _ m _ r hd hlog hpow
  have ht := NeZero.pos T
  have hmpos := NeZero.pos m
  have hp : 0 < η/4 := by positivity
  have hcost : Wheel.cost E / (m:ℝ) ≤ η/4 := by
    have hlen' : d*m₀ ≤ d*m := hlen _ (Nat.mul_pos (NeZero.pos d) (NeZero.pos m)) hlog
    have hm : m₀ ≤ m := Nat.le_of_mul_le_mul_left hlen' (NeZero.pos d)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m), mul_comm]
    exact (div_le_iff₀ hp).mp (hm₀.le.trans (by exact_mod_cast hm))
  have hn : (0:ℝ) < ((M*T:ℕ):ℝ) := by positivity
  have hl : 0 ≤ Wheel.loss E := sq_nonneg _
  have hend : 2 * (2:ℝ)^(d*m) * Wheel.loss E / T ≤ η/4 := by
    calc
      _ ≤ 2 * ((M*T:ℕ):ℝ)^(0.2805:ℝ) * Wheel.loss E / T := by gcongr
      _ ≤ η/4 := by
        rw [div_le_iff₀ (by positivity : 0 < (T:ℝ))]
        apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
        calc
          _ = ((M*T:ℕ):ℝ)^(0.2805:ℝ) * (2 * (M:ℝ) * Wheel.loss E) := by ring
          _ ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ) * (((M*T:ℕ):ℝ)^(0.7195:ℝ) * (η/4)) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hlim') (by positivity)
          _ = _ := by
            rw [← mul_assoc, ← Real.rpow_add hn, show (0.2805:ℝ) + 0.7195 = 1 by norm_num,
              Real.rpow_one, Nat.cast_mul]
            ring
  intro a b
  rw [Real.sq_sqrt (by positivity)]
  refine (Wheel.finite_bound hM h2 ho hs hc hsize hd r b a).trans ?_
  linarith only [hcost, hend, hη]

end GBLin.Fiber

end

end
