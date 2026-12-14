import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Directed
import Conjectures.Goldbach.Ogp05DiskAll.Mass

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

include c in
lemma positive : 0 < L := zero_lt_one.trans_le c.large

include c in
lemma min_low : padLow L ≤ minLog L :=
  Real.rpow_le_rpow_of_exponent_le c.large (by norm_num)
lemma union_strong : c.pool ∪ c.pads ⊆ band (padLow L) L := by
  apply union_subset
  · exact c.pool_sub.trans (band_mono c.min_low (reserve_le c.large))
  · exact fun _ h => ((mem_supply c.large).mp h).1
lemma upper {p : G} (hp : p ∈ c.pool ∪ c.pads) : N p ≤ exp L :=
  (mem_to (exp_pos _).le |>.mp (mem_filter.mp (c.union_sub hp)).1).2

lemma log_tuple (d : c.Label) :
    log (N (c.tuple d)) ≤ log L * reserveTop L := by
  rw [← logN_prod (c.tuple_can _)]
  refine (sum_le_sum (fun p hp => (mem_band.mp (c.pool_sub (c.tuple_sub d hp))).2.2)).trans ?_
  rw [sum_const,nsmul_eq_mul,c.tuple_card]
  exact mul_le_mul_of_nonneg_right c.logJ (zero_le_one.trans (reserve_one c.large))

structure Regular : Prop where
  jpos : 1 ≤ c.J
  log_small : 1000*log L ≤ L
  low : ∀ p ∈ c.pool ∪ c.pads, 100*log L ≤ log (N p)
  tot : primeHarmonicMass (c.pool ∪ c.pads) ≤ 2 * log L
  mom : logMass c.pads ≤ 2 * L
  dlim : ∀ d : c.Label, log (N (c.tuple d)) ≤ 2 * L

theorem eventually_regular : ∀ᶠ L : ℝ in atTop, ∀ c : Columns L, c.Regular := by
  filter_upwards [col_large.eventually (eventually_ge_atTop 1), ShiftGraph.eventually_log_thousand,
    log_tiny (by norm_num : (0:ℝ) < 100) (by norm_num : (0:ℝ) < 1/100000),
    harmonic_full,logMass_full,log_tiny (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1/250)]
    with L hJ hlog hlo ht hm hu
  intro c
  refine ⟨by rwa [c.count], hlog, ?_, (ShiftGraph.mass_le c.union_sub).trans ht, ?_, ?_⟩
  · exact fun p hp => hlo.trans (mem_band.mp (c.union_strong hp)).2.1.le
  · exact (logMass_mono supply_le (fun _ h => (mem_band.mp h).1)).trans hm
  · intro d
    rw [one_mul] at hu
    refine (c.log_tuple d).trans
      ((mul_le_mul_of_nonneg_right hu (zero_le_one.trans (reserve_one c.large))).trans ?_)
    rw [reserveTop,← Real.rpow_add c.positive, show (1/250 : ℝ) + 249/250 = 1 by norm_num,
      Real.rpow_one]
    linarith [c.positive]

lemma card_pool : ((c.pool ∪ c.pads).card : ℝ) ≤ exp L := by
  have he : exp L ≥ 10000 := by
    have h : 100 ≤ exp (L/2) := by linarith [c.hL,Real.add_one_le_exp (L/2)]
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) h 2
    rw [sq (exp _),← exp_add,add_halves] at h'
    norm_num at h'
    exact h'
  have hs : c.pool ∪ c.pads ⊆ gPrimaryPrimes ⌊exp L⌋₊ :=
    fun _ h => (mem_filter.mp (c.union_sub h)).1
  have hb : gPrimeBall ⌊exp L⌋₊ ⊆ disk (exp L) := by
    rw [disk_eq (exp_pos _).le]
    exact filter_subset ..
  have hc := card_le_card hb
  rw [card_gPrimeBall] at hc
  have hc' : 4 * ((gPrimaryPrimes ⌊exp L⌋₊).card : ℝ) ≤ (disk (exp L)).card := by exact_mod_cast hc
  have hd := (abs_le.mp (disk_count (exp_pos L).le)).2
  have hr : √(exp L) ≤ exp L / 100 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right he (exp_pos L).le]⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans
    (by linarith [mul_le_mul_of_nonneg_right pi_lt_d2.le (exp_pos L).le])

lemma tuple_full_ne (d : c.Label) : c.tuple d ≠ 0 := (c.tuple_can d).ne_zero

lemma pool_small (hc : c.Regular) :
    primeHarmonicMass (c.pool ∪ c.pads) ≤ L^2 :=
  hc.tot.trans (by nlinarith [log_le_self c.positive.le, c.hL])

lemma V_exp : c.V ≤ exp (1010 * c.J) := by
  have hu : 27/25 * W ≤ exp 1010 := by
    have h : 27/25 ≤ exp 10 := by linarith [Real.add_one_le_exp 10]
    exact (mul_le_mul_of_nonneg_right h W_pos.le).trans_eq
      (by unfold W; rw [← exp_add]; norm_num)
  rw [mul_comm,exp_nat_mul]
  have he : exp 1010 ^ c.J = ∏ _i : Fin c.J, exp 1010 := by simp
  rw [he]
  exact prod_le_prod₀ (fun i _ => W_pos.le.trans (c.mass i)) (fun i _ => (c.top i).trans hu)

end Columns

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def eps := exp (-(c.J : ℝ))
def bins := Icc (0:ℤ) ⌊100*L/c.eps⌋
def anchor (j : ℤ) : ℝ := j * c.eps
def scale (X : ℝ) (j : ℤ) := X * exp (c.anchor j)
def binOf (d q : G) := paddingBin c.eps (log (N d)) (log (N q))
def Q := c.products.filter fun q =>
  q.primeFactors.card ≤ ⌊100*log L⌋₊ ∧ log (N q) ≤ 100*L+1
def tuples := univ.image c.tuple
def pairs (j : ℤ) := (c.tuples ×ˢ c.Q).filter fun e => c.binOf e.1 e.2 = j

lemma eps_pos : 0 < c.eps := exp_pos _
lemma eps_one : c.eps ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
lemma eps_inv : c.eps⁻¹ = exp (c.J : ℝ) := by simp [eps,exp_neg]
lemma eps_bound : c.eps ≤ exp 1 * L ^ (-a) := by
  rw [eps,c.count,Real.rpow_def_of_pos c.positive, ← exp_add]
  exact exp_le_exp.mpr (by linarith [col_gt L])
lemma eps_large : L ^ (-a) ≤ c.eps := by
  rw [eps,c.count,Real.rpow_def_of_pos c.positive]
  exact exp_le_exp.mpr (by linarith [col_le c.large])

lemma bins_card :
    (c.bins.card:ℝ) ≤ 101 * L * exp (c.J:ℝ) := by
  have hx : 0 ≤ 100*L/c.eps := by have := c.positive; have := c.eps_pos; positivity
  let n : ℤ := ⌊100*L/c.eps⌋
  have hn : 0 ≤ n := Int.floor_nonneg.mpr hx
  have hcast : ((n+1).toNat:ℝ) = (n:ℝ)+1 := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n+1)
  rw [bins,Int.card_Icc,sub_zero,hcast]
  have he : (n:ℝ) ≤ 100*L*exp (c.J : ℝ) := by
    exact (Int.floor_le (100*L/c.eps)).trans_eq (by rw [div_eq_mul_inv,c.eps_inv])
  have hh := one_le_mul_of_one_le_of_one_le c.large
    (one_le_exp (Nat.cast_nonneg c.J))
  linarith

lemma anchor_nn {j : ℤ} (hj : j ∈ c.bins) : 0 ≤ c.anchor j :=
  mul_nonneg (by exact_mod_cast (mem_Icc.mp hj).1) c.eps_pos.le

lemma anchor_le {j : ℤ} (hj : j ∈ c.bins) : c.anchor j ≤ 100*L := by
  apply (le_div_iff₀ c.eps_pos).mp
  exact (Int.cast_le.mpr (mem_Icc.mp hj).2).trans (Int.floor_le _)

lemma anchor_bounds {d q : G} {j : ℤ} (he : c.binOf d q = j) :
    c.anchor j ≤ log (N q) + log (N d) ∧ log (N q) + log (N d) < c.anchor j + c.eps := by
  subst j
  unfold binOf paddingBin anchor
  exact ⟨(le_div_iff₀ c.eps_pos).mp (Int.floor_le _),
    ((div_lt_iff₀ c.eps_pos).mp (Int.lt_floor_add_one _)).trans_eq (by ring)⟩

lemma Q_sub : c.Q ⊆ c.products := filter_subset ..
lemma Q_ne {q : G} (hq : q ∈ c.Q) : q ≠ 0 := (c.products_can (c.Q_sub hq)).ne_zero
lemma Q_up {q : G} (hq : q ∈ c.Q) : N q ≤ exp (100*L+1) :=
  (log_le_iff_le_exp (N_pos (c.Q_ne hq))).mp (mem_filter.mp hq).2.2

lemma pair_label {d : c.Label} {q : G} (hq : q ∈ c.Q) {j : ℤ} :
    (c.tuple d,q) ∈ c.pairs j ↔ c.binOf (c.tuple d) q = j := by
  rw [pairs,mem_filter,mem_product]
  exact and_iff_right ⟨mem_image_of_mem c.tuple (mem_univ d),hq⟩

lemma of_pair {e : G × G} {j : ℤ} (h : e ∈ c.pairs j) :
    (∃ d : c.Label, c.tuple d = e.1) ∧ e.2 ∈ c.Q ∧ c.binOf e.1 e.2 = j := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨hd,hq⟩ := mem_product.mp h1
  obtain ⟨d,_,he⟩ := mem_image.mp hd
  exact ⟨⟨d,he⟩,hq,h2⟩

lemma pair_prod {e : G × G} {j : ℤ} (h : e ∈ c.pairs j) :
    (e.2 * e.1).primeFactors ∩ c.pool = e.1.primeFactors := by
  obtain ⟨⟨d,hd⟩,hq,_⟩ := c.of_pair h
  rw [← hd,primeFactors_mul (c.Q_ne hq) (c.tuple_full_ne _)]
  ext p
  have hs := c.products_sub (c.Q_sub hq)
  rw [mem_inter,mem_union]
  exact ⟨fun h => h.1.resolve_left fun hp => disjoint_left.mp c.dis h.2 (hs hp),
    fun hp => ⟨Or.inr hp,c.tuple_sub d hp⟩⟩

lemma pair_inj (j : ℤ) :
    Set.InjOn (fun e : G × G => e.2 * e.1) (c.pairs j : Set (G × G)) := by
  intro e he f hf hef
  obtain ⟨d,hd⟩ := (c.of_pair he).1
  obtain ⟨d',hd'⟩ := (c.of_pair hf).1
  have hc : Canonical e.1 := hd ▸ c.tuple_can d
  have hc' : Canonical f.1 := hd' ▸ c.tuple_can d'
  have h1 : e.1.primeFactors = f.1.primeFactors := by
    change e.2 * e.1 = f.2 * f.1 at hef
    rw [← c.pair_prod he,hef,c.pair_prod hf]
  have heq : e.1 = f.1 := by
    rw [← prod_primeFactors_of_squarefree hc, h1,prod_primeFactors_of_squarefree hc']
  change e.2 * e.1 = f.2 * f.1 at hef
  exact Prod.ext heq (mul_right_cancel₀ hc.ne_zero (by rw [hef, heq]))

lemma pair_cap {j : ℤ} (hj : j ∈ c.bins) :
    ((c.pairs j).card : ℝ) ≤ exp (101*L) := by
  let Y := exp (100*L+1)
  have hs : (c.pairs j).image (fun e => e.2 * e.1) ⊆ disk Y := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨d,hd⟩,hq,hb⟩ := c.of_pair he
    have hn : e.1 ≠ 0 := hd ▸ c.tuple_full_ne d
    have hm := (c.anchor_bounds hb).2.le.trans (add_le_add (c.anchor_le hj) c.eps_one)
    rw [← log_mul (N_pos (c.Q_ne hq)).ne' (N_pos hn).ne',← N_mul] at hm
    exact mem_disk.mpr ((log_le_iff_le_exp (N_pos (mul_ne_zero (c.Q_ne hq) hn))).mp hm)
  have hY : 1 ≤ Y := one_le_exp (by linarith [c.hL])
  have h := card_le_card hs
  rw [card_image_of_injOn (c.pair_inj j)] at h
  have h47 : 47 ≤ exp (L-1) := by linarith [c.hL,Real.add_one_le_exp (L-1)]
  refine (Nat.cast_le.mpr h).trans ((disk_le hY).trans ?_)
  exact (mul_le_mul_of_nonneg_right h47 (exp_pos _).le).trans_eq
    (by rw [← exp_add, show L-1+(100*L+1) = 101*L by ring])

end Columns

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def core := c.products.filter fun q =>
  q.primeFactors.card ≤ ⌊100*log L⌋₊ ∧ log (N q) ≤ 98*L

lemma core_sub : c.core ⊆ c.Q := by
  intro q hq
  obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hq,h1,by linarith [c.hL]⟩

lemma core_bin (hc : c.Regular) (d : c.Label) {q : G} (hq : q ∈ c.core) :
    c.binOf (c.tuple d) q ∈ c.bins := by
  have hl := log_nonneg (N_ge (c.tuple_full_ne d))
  have hq0 := log_nonneg (N_ge (c.Q_ne (c.core_sub hq)))
  have hp := c.eps_pos
  apply mem_Icc.mpr
  constructor
  · exact Int.floor_nonneg.mpr (by positivity)
  · exact Int.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(mem_filter.mp hq).2.2,hc.dlim d]) hp.le)

lemma core_mass (hc : c.Regular) {r : G → ℝ} (hr : Fraction r) :
    c.TS r / 2 ≤ ∑ q ∈ c.core, qmass r q := by
  have hl := c.positive
  have hl' := log_pos (show 1 < L by linarith [c.hL])
  have hs := zero_le_one.trans (weightedPad_one hr c.pads)
  have hd : ∑ q ∈ c.products, qmass r q * q.primeFactors.card ≤ c.TS r * (8*log L) := by
    apply (qmass_degree c.pads_prime hr).trans
    apply mul_le_mul_of_nonneg_left _ hs
    linarith only [(ShiftGraph.mass_le (show c.pads ⊆ c.pool ∪ c.pads from subset_union_right)).trans hc.tot]
  have hq : ∑ q ∈ c.products, qmass r q * log (N q) ≤ c.TS r * (8*L) := by
    apply (qmass_log c.pads_prime hr).trans
    exact mul_le_mul_of_nonneg_left (by linarith [hc.mom]) hs
  let good (q : G) := q.primeFactors.card ≤ ⌊100*log L⌋₊ ∧ log (N q) ≤ 98*L
  have bound (q : G) (hq : q ∈ c.products) :
      qmass r q ≤ (if good q then qmass r q else 0) +
        qmass r q * q.primeFactors.card / (100*log L) + qmass r q * log (N q) / (98*L) := by
    have hn := qmass_nn hr q
    have hq0 := log_nonneg (N_ge (c.products_can hq).ne_zero)
    have hd0 : 0 ≤ qmass r q * q.primeFactors.card / (100*log L) := by positivity
    have hl0 : 0 ≤ qmass r q * log (N q) / (98*L) := by positivity
    split_ifs with he
    · exact (le_add_of_nonneg_right hd0).trans (le_add_of_nonneg_right hl0)
    · rw [zero_add]
      by_cases h : (q.primeFactors.card : ℝ) ≤ 100*log L
      · have h1 : 98*L ≤ log (N q) := le_of_not_ge (fun hh => he ⟨Nat.le_floor h,hh⟩)
        exact le_add_of_nonneg_of_le hd0 ((le_div_iff₀ (by positivity)).mpr
          (mul_le_mul_of_nonneg_left h1 hn))
      · exact le_add_of_le_of_nonneg ((le_div_iff₀ (by positivity)).mpr
          (mul_le_mul_of_nonneg_left (le_of_not_ge h) hn)) hl0
  have ht := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_div,← sum_div,
    qmass_sum c.pads_prime] at ht
  have he := ht.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hd
    (by positivity))) (div_le_div_of_nonneg_right hq (by positivity)))
  rw [show c.TS r * (8*log L)/(100*log L) = c.TS r * (8/100) by field_simp,
    show c.TS r * (8*L)/(98*L) = c.TS r * (8/98) by field_simp] at he
  change c.TS r ≤ (∑ q ∈ c.core, qmass r q) + _ + _ at he
  change 0 ≤ c.TS r at hs
  linarith only [he,hs]

def mainMass (r : G → ℝ) :=
  ∑ j ∈ c.bins, ∑ d : c.Label, ∑ q ∈ c.Q,
    if c.binOf (c.tuple d) q = j then qmass r q * dmass r (c.tuple d) else 0

lemma sum_bins (F : ℤ → G → G → ℝ) :
    (∑ j ∈ c.bins, ∑ d : c.Label, ∑ q ∈ c.Q,
      if c.binOf (c.tuple d) q = j then F j (c.tuple d) q else 0) =
    ∑ d : c.Label, ∑ q ∈ c.Q, if c.binOf (c.tuple d) q ∈ c.bins then
      F (c.binOf (c.tuple d) q) (c.tuple d) q else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_ite_eq]

lemma mainMass_lower (hc : c.Regular) {r : G → ℝ} (hr : Suitable c r) :
    L^(-11*b) * (c.S*c.V) / 2 ≤ c.mainMass r := by
  refine le_trans (div_le_div_of_nonneg_right (c.weighted_lower hr) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have he := mul_le_mul_of_nonneg_right (c.core_mass hc hr.1) (c.TV_pos hr).le
  rw [show c.TS r * c.TV r / 2 = c.TS r / 2 * c.TV r by ring]
  apply he.trans
  rw [← c.dmass_sum,mul_sum,mainMass,c.sum_bins (fun _ d q => qmass r q * dmass r d)]
  apply sum_le_sum
  intro d _
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg c.core_sub ?_)
  · refine sum_le_sum ?_
    intro q hq
    rw [ite_eq_left (c.core_bin hc d hq)]
  · intro q _ _
    split
    · exact mul_nonneg (qmass_nn hr.1 _) (dmass_nn hr.1 _)
    · exact le_rfl

end Columns
