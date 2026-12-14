import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Truncation

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def SmallShift (L : ℝ) (h : G) : Prop := h ≠ 0 ∧ N h ≤ L

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma avoid (hc : c.Regular) {h : G} (hh : SmallShift L h)
    {p : G} (hp : p ∈ c.pool ∪ c.pads) : ¬p ∣ h := by
  intro hd
  have hn := (N_dvd hh.1 hd).trans hh.2
  have hlog := log_le_log (N_pos (mem_band.mp (c.union_sub hp)).1.ne_zero) hn
  have hpos := log_pos (by linarith [c.hL] : 1 < L)
  linarith [hc.low p hp]

lemma avoid_prod (hc : c.Regular) {h : G} (hh : SmallShift L h)
    {q : G} (hq : Canonical q) (hp : q.primeFactors ⊆ c.pool ∪ c.pads) :
    IsCoprime q h := by
  apply (disjoint_primeFactors hq.ne_zero hh.1).mp
  exact disjoint_left.mpr fun _ hi hj => c.avoid hc hh (hp hi) (dvd_of_mem_primeFactors hj)

def data (hc : c.Regular) {h : G} (hh : SmallShift L h) (j : ℤ) :
    ProhibitedPrimeFamily h c.J ⌊100 * log L⌋₊ where
  P := c.pool
  Q := c.pads
  pairs := c.pairs j
  primeP := fun _ hp => c.pool_prime hp
  primeQ := c.pads_prime
  disjoint := c.dis
  excluded := fun _ hp => c.avoid hc hh (mem_union_left _ hp)
  tuple_squarefree := by
    intro e he
    obtain ⟨d,hd⟩ := (c.of_pair he).1
    exact hd ▸ c.tuple_can d
  padding_squarefree := fun _ he => c.products_can (c.Q_sub (c.of_pair he).2.1)
  tuple_card := by
    intro e he
    obtain ⟨d,hd⟩ := (c.of_pair he).1
    exact hd ▸ c.tuple_card d
  padding_card := fun _ he => (mem_filter.mp (c.of_pair he).2.1).2.1
  tuple_pool := by
    intro e he
    obtain ⟨d,hd⟩ := (c.of_pair he).1
    exact hd ▸ c.tuple_sub d
  padding_pool := fun _ he => c.products_sub (c.Q_sub (c.of_pair he).2.1)

def graph (hc : c.Regular) {h : G} (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins) :
    ShiftGraph L where
  h := h
  hn := hh.1
  hh := by rw [← N_nat]; exact hh.2.trans (by linarith [Real.add_one_le_exp L])
  J := c.J
  hJ := hc.jpos
  hJL := c.logJ
  data := c.data hc hh j
  P := c.P
  Q := c.Q
  hP := c.sub
  hQ := c.Q_sub
  hdis := c.hdis
  mass := fun i => W_one.trans (c.mass i)
  top := fun i => (c.top i).trans (by linarith [W_pos])
  tot := (ShiftGraph.mass_le (show c.pool ⊆ c.pool ∪ c.pads from subset_union_left)).trans (c.pool_small hc)
  pmass := (ShiftGraph.mass_le (show c.pads ⊆ c.pool ∪ c.pads from subset_union_right)).trans (c.pool_small hc)
  low := by
    intro p hp
    rw [← N_nat]
    exact (mem_filter.mp (c.pool_sub hp)).2.le
  up := fun p hp => by rw [← N_nat]; exact c.upper hp
  cardP := c.card_pool
  cardPairs := c.pair_cap hj
  qlim := fun q hq => by rw [← N_nat]; exact c.Q_up hq
  qmem := fun _ he => (c.of_pair he).2.1
  dlim := fun d => by
    rw [← N_nat]
    exact (log_le_iff_le_exp (N_pos (c.tuple_full_ne d))).mp (hc.dlim d)

lemma scale_large {X : ℝ} (hx : 0 < X) {j : ℤ} (hj : j ∈ c.bins) : X ≤ c.scale X j :=
  le_mul_of_one_le_right hx.le (one_le_exp (c.anchor_nn hj))
lemma scale_pos {X : ℝ} (hx : 0 < X) (j : ℤ) : 0 < c.scale X j := mul_pos hx (exp_pos _)

lemma theta_bound :
    (threshold c.J : ℝ) ≤ exp 600 * exp (-(200 * c.J)) * c.V := by
  rw [threshold_eq]
  have hw : √W = exp 500 := by
    have he : W = exp 500 ^ 2 := by rw [W,sq,←exp_add]; norm_num
    rw [he,sqrt_sq (exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c.V_lower (by positivity))
  rw [liftedBase,hw,paddingCap,W,← exp_add,← exp_nat_mul,← exp_nat_mul,
    ← exp_add,← exp_add,← exp_add,← exp_add]
  exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) c.J])

end Columns

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def summand (h : G) (a : Amplitude) (f g : Fn) (d q n : G) : ℂ :=
  if q ∣ n then ((actualPaddingCoefficient q * ShiftGraph.center d n : ℝ) : ℂ) *
    a d q * f n * g (n + h*q*d) else 0

def expr (h : G) (a : Amplitude) (X : ℝ) (f g : Fn) (j : ℤ) :=
  (∑ d : c.Label, ∑ q ∈ c.Q, if c.binOf (c.tuple d) q = j then
    ∑ n ∈ disk (c.scale X j), summand h a f g (c.tuple d) q n else 0) / (c.scale X j : ℂ)

def clean (hc : c.Regular) {h : G} (hh : SmallShift L h) (a : Amplitude) (X : ℝ) (f g : Fn)
    (j : ℤ) :=
  if hj : j ∈ c.bins then (c.graph hc hh hj).retained a (c.scale X j) f g / (c.scale X j : ℂ)
  else 0

theorem eventually_clean :
    ∀ᶠ L : ℝ in atTop, ∀ (c : Columns L) (hc : c.Regular) (h : G) (hh : SmallShift L h)
      (a : Amplitude), PhaseBound a → ∀ (X : ℝ), exp (L ^ 200000 / 2) ≤ X →
      ∀ f g : Fn, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      ∑ j ∈ c.bins, ‖c.clean hc hh a X f g j‖ ≤
        (101*143*exp 600) * (c.S*c.V) * c.eps := by
  filter_upwards [ShiftGraph.eventually_retained] with L hb
  intro c hc h hh a ha X hx f g hf hg
  have hx0 := (exp_pos _).trans_le hx
  have hL := c.positive
  have ht (j : ℤ) (hj : j ∈ c.bins) : ‖c.clean hc hh a X f g j‖ ≤
      143 * (threshold c.J : ℝ) * c.S / L := by
    have hT := c.scale_pos hx0 j
    rw [clean,dite_eq_left hj,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,
      div_le_div_iff₀ hT hL, mul_comm _ L]
    exact (hb (c.graph hc hh hj) _ (hx.trans (c.scale_large hx0 hj)) a ha f g hf hg).trans_eq
      (by change 143 * (threshold c.J : ℝ) * c.scale X j * c.S = _; ring)
  refine (sum_le_sum ht).trans ?_
  have hs := zero_le_one.trans c.S_one
  have hv := zero_le_one.trans c.V_one
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul c.bins_card (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.theta_bound
      (by norm_num : (0:ℝ) ≤ 143)) hs) hL.le) (by positivity) (by positivity))
  calc
    _ = 101*143*exp 600 * (c.S*c.V) * (exp c.J * exp (-(200*c.J))) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← exp_add,eps]
      exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) c.J])

def TotalBound : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
  ∀ (c : Columns L) (h : G), SmallShift L h → ∀ (a : Amplitude), PhaseBound a →
  ∀ (X : ℝ), exp (L ^ 200000 / 2) ≤ X → ∀ f g : Fn, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
  ∑ j ∈ c.bins, ‖c.expr h a X f g j‖ ≤ C * (c.S*c.V) * c.eps

def DeletionBound : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
  ∀ (c : Columns L) (hc : c.Regular) (h : G) (hh : SmallShift L h)
    (a : Amplitude), PhaseBound a → ∀ (X : ℝ), exp (L ^ 200000 / 2) ≤ X →
  ∀ f g : Fn, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
  ∑ j ∈ c.bins, ‖c.expr h a X f g j - c.clean hc hh a X f g j‖ ≤ C * (c.S*c.V) * c.eps

theorem total_of_deletion (hd : DeletionBound) : TotalBound := by
  obtain ⟨C,hC,hh⟩ := hd
  refine ⟨C+101*143*exp 600, by positivity, ?_⟩
  filter_upwards [eventually_clean,hh,eventually_regular] with L hb hd hr
  intro c h hs a ha X hx f g hf hg
  specialize hr c
  specialize hd c hr h hs a ha X hx f g hf hg
  specialize hb c hr h hs a ha X hx f g hf hg
  rw [add_mul,add_mul]
  refine le_trans ?_ (add_le_add hd hb)
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_le_norm_sub_add _ _

end Columns
