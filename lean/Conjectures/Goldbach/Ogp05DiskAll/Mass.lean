import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Columns

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

/- All product sums use the specified primary generators. -/
def rprod (r : G → ℝ) (q : G) := ∏ p ∈ q.primeFactors, r p
def dmass (r : G → ℝ) (q : G) := rprod r q / N q
def qmass (r : G → ℝ) (q : G) := actualPaddingCoefficient q * dmass r q
def discounts (r : G → ℝ) (P : Finset G) := ∑ p ∈ P, r p / N p
def weightedPad (r : G → ℝ) (P : Finset G) := ∏ p ∈ P, (1 + 4 * r p / N p)

lemma rprod_nonneg {r : G → ℝ} (hr : Fraction r) (q : G) : 0 ≤ rprod r q :=
  prod_nonneg (fun p _ => (hr p).1)

lemma dmass_nn {r : G → ℝ} (hr : Fraction r) (q : G) : 0 ≤ dmass r q :=
  div_nonneg (rprod_nonneg hr _) (N_nn _)

lemma qmass_nn {r : G → ℝ} (hr : Fraction r) (q : G) : 0 ≤ qmass r q :=
  mul_nonneg (actualPaddingCoefficient_nonneg _) (dmass_nn hr _)

lemma discounts_eq (r : G → ℝ) (P : Finset G) :
    discounts r P = primeHarmonicMass P - cost r P := by
  rw [harmonic_eq,cost,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [sub_div,one_div,sub_sub_cancel]

lemma prodG_factors {S : Finset G} (hS : ∀ p ∈ S, IsPrimaryPrime p) :
    (prodG S).primeFactors = S := gPrimeFactors_prod_of_primaryPrimes hS

lemma prodG_nz {S : Finset G} (hS : ∀ p ∈ S, IsPrimaryPrime p) : prodG S ≠ 0 :=
  (canonical_prod hS).ne_zero

lemma prodG_inj {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p) :
    Set.InjOn prodG (↑P.powerset : Set (Finset G)) := by
  intro s hs t ht he
  rw [← prodG_factors (fun p h => hp p (mem_powerset.mp hs h)),he]
  exact prodG_factors (fun p h => hp p (mem_powerset.mp ht h))

lemma qmass_prodG {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p) (r : G → ℝ) :
    qmass r (prodG P) = ∏ p ∈ P, 4 * r p / N p := by
  rw [qmass,dmass,rprod,actualPaddingCoefficient,prodG_factors hp,
    prod_div_distrib,prod_mul_distrib,prod_const,prodG,N_prod,mul_div_assoc]

lemma qmass_sum {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p) (r : G → ℝ) :
    ∑ q ∈ retainedPrimeDivisors P, qmass r q = weightedPad r P := by
  change ∑ q ∈ P.powerset.image prodG, qmass r q = _
  rw [sum_image (prodG_inj hp),weightedPad,prod_one_add]
  exact sum_congr rfl (fun s hs => qmass_prodG (fun p h => hp p (mem_powerset.mp hs h)) r)

lemma qmass_total {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p) :
    ∑ q ∈ retainedPrimeDivisors P, actualPaddingCoefficient q / N q = padMass P := by
  simpa [qmass,dmass,rprod,weightedPad,padMass,div_eq_mul_inv] using qmass_sum hp (fun _ => 1)

lemma prod_moment {P : Finset G} (r w : G → ℝ) (hr : ∀ p ∈ P, 0 ≤ r p) (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∑ s ∈ P.powerset, (∏ p ∈ s, r p) * (∑ p ∈ s, w p) ≤
      (∏ p ∈ P, (1+r p)) * (∑ p ∈ P, r p * w p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hr' : ∀ q ∈ P, 0 ≤ r q := fun q h => hr q (mem_insert_of_mem h)
    have hw' : ∀ q ∈ P, 0 ≤ w q := fun q h => hw q (mem_insert_of_mem h)
    have hpr := hr p (mem_insert_self _ _)
    have hpw := hw p (mem_insert_self _ _)
    have he : (∑ s ∈ P.powerset, (∏ q ∈ insert p s, r q) * (∑ q ∈ insert p s, w q)) =
        r p * w p * (∏ q ∈ P, (1+r q)) +
        r p * ∑ s ∈ P.powerset, (∏ q ∈ s, r q) * (∑ q ∈ s, w q) := by
      rw [prod_one_add,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      have hn : p ∉ s := fun h => hp (mem_powerset.mp hs h)
      rw [prod_insert hn,sum_insert hn]
      ring
    rw [sum_powerset_insert hp,he,prod_insert hp,sum_insert hp]
    have hprod : 0 ≤ ∏ q ∈ P, (1+r q) := prod_nonneg fun q h => add_nonneg zero_le_one (hr' q h)
    have ht := mul_le_mul_of_nonneg_left (ih hr' hw') (add_nonneg zero_le_one hpr)
    linarith only [ht, mul_nonneg (mul_nonneg (sq_nonneg (r p)) hpw) hprod]

lemma qmass_moment {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p)
    {r : G → ℝ} (hr : Fraction r) (w : G → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∑ q ∈ retainedPrimeDivisors P, qmass r q * (∑ p ∈ q.primeFactors, w p) ≤
      weightedPad r P * (4 * ∑ p ∈ P, w p / N p) := by
  change ∑ q ∈ P.powerset.image prodG, qmass r q * (∑ p ∈ q.primeFactors, w p) ≤ _
  rw [sum_image (prodG_inj hp)]
  have hm (p : G) : 0 ≤ 4*r p/N p :=
    div_nonneg (mul_nonneg (by norm_num) (hr p).1) (N_nn _)
  have hs := prod_moment (P:=P) (fun p => 4*r p/N p) w (fun p _ => hm p) hw
  refine le_trans (le_trans ?_ hs) ?_
  · apply sum_le_sum
    intro s h
    have hs' : ∀ p ∈ s, IsPrimaryPrime p := fun p ha => hp p (mem_powerset.mp h ha)
    rw [qmass_prodG hs',prodG_factors hs']
  · apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => add_nonneg zero_le_one (hm _))
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    rw [div_mul_eq_mul_div, ← mul_div_assoc,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hw p h) (hr p).2) (by norm_num)) (N_nn _)

lemma qmass_degree {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p)
    {r : G → ℝ} (hr : Fraction r) :
    ∑ q ∈ retainedPrimeDivisors P, qmass r q * q.primeFactors.card ≤
      weightedPad r P * (4 * primeHarmonicMass P) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,one_div,harmonic_eq] using
    qmass_moment hp hr (fun _ => 1) (fun _ _ => zero_le_one)

lemma logN_prod {q : G} (h : Canonical q) :
    ∑ p ∈ q.primeFactors, log (N p) = log (N q) := by
  rw [← log_prod (fun p hp => (N_pos (prime_of_mem_primeFactors hp).ne_zero).ne'),
    ← N_prod,prod_primeFactors_of_squarefree h]

lemma qmass_log {P : Finset G} (hp : ∀ p ∈ P, IsPrimaryPrime p)
    {r : G → ℝ} (hr : Fraction r) :
    ∑ q ∈ retainedPrimeDivisors P, qmass r q * log (N q) ≤
      weightedPad r P * (4 * logMass P) := by
  refine le_trans ?_ (qmass_moment hp hr (fun p => log (N p))
    (fun p h => log_nonneg (N_ge (hp p h).ne_zero)))
  exact le_of_eq (sum_congr rfl fun q hq => by
    rw [logN_prod (retainedPrimeDivisor_factors P hp q hq).1])

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

lemma weightedPad_one {r : G → ℝ} (hr : Fraction r) (S : Finset G) : 1 ≤ weightedPad r S := by
  apply one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (hr p).1) (N_nn _))

lemma weightedPad_loss {r : G → ℝ} (hr : Fraction r) (S : Finset G) :
    padMass S ≤ exp (4 * cost r S) * weightedPad r S := by
  rw [cost,mul_sum,exp_sum,weightedPad,← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun p _ => add_nonneg zero_le_one (div_nonneg (by norm_num) (N_nn _))
  intro p _
  have hu := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hr p).1) (N_nn p)
  have hc := div_nonneg (sub_nonneg.mpr (hr p).2) (N_nn p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    (add_nonneg zero_le_one hu))
  have he : 4 / N p = 4 * ((1-r p) / N p) + 4 * r p / N p := by ring
  linarith only [he,mul_nonneg hc hu]

namespace Columns
variable {L : ℝ} (c : Columns L)

abbrev TV (r : G → ℝ) := ∏ i, discounts r (c.P i)
abbrev TS (r : G → ℝ) := weightedPad r c.pads
abbrev products := retainedPrimeDivisors c.pads

lemma pads_prime (p : G) (hp : p ∈ c.pads) : IsPrimaryPrime p := supply_prime hp
lemma products_can {q : G} (hq : q ∈ c.products) : Canonical q :=
  (retainedPrimeDivisor_factors _ c.pads_prime q hq).1
lemma products_sub {q : G} (hq : q ∈ c.products) : q.primeFactors ⊆ c.pads :=
  (retainedPrimeDivisor_factors _ c.pads_prime q hq).2

lemma prime (j : Fin c.J) (p : G) (hp : p ∈ c.P j) : IsPrimaryPrime p :=
  c.pool_prime (c.sub j hp)
lemma hinj : Function.Injective c.tuple := primeTuple_injective c.prime c.hdis
lemma val_inj (d : c.Label) : Function.Injective (fun i => (d i).val) := by
  intro i j he
  change (d i).val = (d j).val at he
  by_contra hij
  exact disjoint_left.mp (c.hdis i j (Ne.symm hij)) (d i).property (he.symm ▸ (d j).property)

lemma tuple_factors (d : c.Label) : (c.tuple d).primeFactors = univ.image (fun i => (d i).val) :=
  familyTuple_primeFactors (fun i (p : c.P i) => p.val)
    (fun i p => c.prime i _ p.property) d (c.val_inj d)
lemma tuple_can (d : c.Label) : Canonical (c.tuple d) := by
  rw [Canonical,c.tuple_factors,prod_image (c.val_inj d).injOn]

lemma tuple_card (d : c.Label) : (c.tuple d).primeFactors.card = c.J := by
  rw [c.tuple_factors,card_image_of_injective _ (c.val_inj d),card_univ,Fintype.card_fin]

lemma tuple_sub (d : c.Label) : (c.tuple d).primeFactors ⊆ c.pool := by
  rw [c.tuple_factors]
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact c.sub i (d i).property

lemma tuple_coprime (d : c.Label) {q : G} (hq : q ∈ c.products) :
    IsCoprime (c.tuple d) q :=
  (disjoint_primeFactors (c.tuple_can d).ne_zero (c.products_can hq).ne_zero).mp
    (c.dis.mono (c.tuple_sub d) (c.products_sub hq))

lemma dmass_eq (r : G → ℝ) (d : c.Label) :
    dmass r (c.tuple d) = ∏ i, r (d i).val / N (d i).val := by
  rw [dmass,rprod,c.tuple_factors,prod_image (c.val_inj d).injOn,prod_div_distrib,tuple,N_prod]

lemma dmass_sum (r : G → ℝ) : ∑ d : c.Label, dmass r (c.tuple d) = c.TV r := by
  simp_rw [c.dmass_eq]
  rw [← Fintype.prod_sum (fun (i : Fin c.J) (p : c.P i) => r p.val / N p.val)]
  exact prod_congr rfl (fun i _ => sum_coe_sort (c.P i) (fun p => r p / N p))

lemma tuple_mass : ∑ d : c.Label, (N (c.tuple d))⁻¹ = c.V := by
  simpa only [dmass,rprod,prod_const_one,one_div,TV,V,discounts,harmonic_eq] using c.dmass_sum (fun _ => 1)

lemma V_lower : W^c.J ≤ c.V := by
  have ht : W^c.J = ∏ _i : Fin c.J, W := by simp
  rw [ht]
  exact prod_le_prod₀ (fun _ _ => W_pos.le) (fun i _ => c.mass i)

lemma V_one : 1 ≤ c.V := (one_le_pow₀ W_one).trans c.V_lower
lemma S_one : 1 ≤ c.S := padMass_one _
lemma sumCost {r : G → ℝ} (hr : Fraction r) :
    ∑ i, cost r (c.P i) ≤ cost r (band 1 L) := by
  have hd : ((univ : Finset (Fin c.J)) : Set (Fin c.J)).PairwiseDisjoint c.P :=
    fun i _ j _ h => c.hdis i j (Ne.symm h)
  have hh := cost_mono hr (c.pool_reserve.trans (band_mono le_rfl (reserve_le c.large)))
  rw [cost,pool,sum_biUnion hd] at hh
  exact hh

lemma disc_lower {r : G → ℝ} (hr : Suitable c r) (i : Fin c.J) :
    99/100 ≤ discounts r (c.P i) := by
  rw [discounts_eq]
  linarith [c.mass i,hr.2.2 i,W_one]

lemma TV_pos {r : G → ℝ} (hr : Suitable c r) : 0 < c.TV r :=
  prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (c.disc_lower hr i)

lemma TV_loss {r : G → ℝ} (hr : Suitable c r) :
    c.V ≤ exp (3*b*log L) * c.TV r := by
  have hs : (3/2) * ∑ i, cost r (c.P i) ≤ 3*b*log L := by
    linarith only [(c.sumCost hr.1).trans hr.2.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (c.TV_pos hr).le)
  rw [mul_sum,exp_sum,TV,← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => W_pos.le.trans (c.mass i))
  intro i _
  have ht := c.disc_lower hr i
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    ((by norm_num : (0:ℝ) ≤ 99/100).trans ht))
  have h := mul_le_mul_of_nonneg_left ht (cost_nonneg hr.1 (c.P i))
  linarith only [h,discounts_eq r (c.P i), cost_nonneg hr.1 (c.P i)]

lemma TS_loss {r : G → ℝ} (hr : Suitable c r) :
    c.S ≤ exp (8*b*log L) * c.TS r := by
  apply (weightedPad_loss hr.1 _).trans
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (weightedPad_one hr.1 _))
  apply exp_le_exp.mpr
  linarith only [(cost_mono hr.1 (supply_le (P:=c.pool) (L:=L))).trans hr.2.1]

lemma weighted_lower {r : G → ℝ} (hr : Suitable c r) :
    L ^ (-11*b) * (c.S*c.V) ≤ c.TS r * c.TV r := by
  have ht := mul_le_mul (c.TS_loss hr) (c.TV_loss hr) (zero_le_one.trans c.V_one)
    (mul_nonneg (exp_pos _).le (zero_le_one.trans (weightedPad_one hr.1 _)))
  have hp := zero_lt_one.trans_le c.large
  rw [Real.rpow_def_of_pos hp]
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq ?_
  rw [mul_mul_mul_comm (exp (8*b*log L)), ← mul_assoc,← exp_add,← exp_add,
    show log L * (-11*b) + (8*b*log L+3*b*log L) = 0 by ring,exp_zero,one_mul]

end Columns
