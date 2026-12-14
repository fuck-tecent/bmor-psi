import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Reserve

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

theorem a_pos : 0 < a := by unfold a; have := W_pos; positivity
theorem a_le : a ≤ 1 := by
  unfold a
  rw [div_le_iff₀ (by have := W_pos; positivity)]
  linarith [W_one]

def cols (L : ℝ) : ℕ := ⌊a * log L⌋₊
def minLog (L : ℝ) := L ^ (199/200 : ℝ)
def swing : ℝ := 21/20 * W
def endPt (L : ℝ) (i : ℕ) := minLog L * exp (swing * i)
def candidate (L : ℝ) (i : ℕ) := band (endPt L i) (endPt L (i+1))

lemma col_le {L : ℝ} (hl : 1 ≤ L) : (cols L : ℝ) ≤ a * log L :=
  Nat.floor_le (mul_nonneg a_pos.le (log_nonneg hl))

lemma col_log {L : ℝ} (hl : 1 ≤ L) : (cols L : ℝ) ≤ log L :=
  (col_le hl).trans (mul_le_of_le_one_left (log_nonneg hl) a_le)

lemma col_gt (L : ℝ) : a * log L < (cols L : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma col_large : Tendsto cols atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_log_atTop.const_mul_atTop a_pos)

lemma eventually_half_col : ∀ᶠ L : ℝ in atTop, a * log L / 2 ≤ (cols L : ℝ) := by
  filter_upwards [col_large.eventually (eventually_ge_atTop 1)] with L h
  have : (1:ℝ) ≤ cols L := by exact_mod_cast h
  linarith only [this,col_gt L]

lemma swing_pos : 0 < swing := by have := W_pos; unfold swing; positivity
lemma minLog_large : Tendsto minLog atTop atTop := tendsto_rpow_atTop (by norm_num)
lemma minLog_one {L : ℝ} (hl : 1 ≤ L) : 1 ≤ minLog L := Real.one_le_rpow hl (by norm_num)
lemma endPt_mono {L : ℝ} (hl : 1 ≤ L) : Monotone (endPt L) := by
  intro i j hij
  have := zero_lt_one.trans_le (minLog_one hl)
  have := swing_pos
  unfold endPt
  gcongr
lemma min_endPt {L : ℝ} (hl : 1 ≤ L) (i : ℕ) : minLog L ≤ endPt L i := by
  simpa [endPt] using endPt_mono hl (Nat.zero_le i)

lemma log_endPt {L : ℝ} (hl : 1 ≤ L) (i : ℕ) :
    log (endPt L i) = 199/200 * log L + swing * i := by
  have := zero_lt_one.trans_le (minLog_one hl)
  rw [endPt,log_mul this.ne' (exp_pos _).ne', log_exp,minLog,log_rpow (zero_lt_one.trans_le hl)]

lemma endPt_bound {L : ℝ} (hl : 1 ≤ L) :
    endPt L (2*cols L) ≤ reserveTop L := by
  have hp := zero_lt_one.trans_le ((minLog_one hl).trans (min_endPt hl (2*cols L)))
  apply (log_le_log_iff hp (zero_lt_one.trans_le (reserve_one hl))).mp
  rw [log_endPt hl,reserveTop,Real.log_rpow (zero_lt_one.trans_le hl)]
  push_cast
  have he := mul_le_mul_of_nonneg_left (col_le hl) swing_pos.le
  have hs : swing * (a * log L) = 21/48000 * log L := by
    unfold swing a
    have := W_pos
    field_simp
    <;> ring
  rw [hs] at he
  linarith [log_nonneg hl]

lemma candidate_bound {L : ℝ} (hl : 1 ≤ L) {i : ℕ} (hi : i < 2*cols L) :
    candidate L i ⊆ band (minLog L) (reserveTop L) :=
  band_mono (min_endPt hl i) ((endPt_mono hl (Nat.succ_le_of_lt hi)).trans (endPt_bound hl))

lemma candidate_disjoint {L : ℝ} (hl : 1 ≤ L) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (candidate L i) (candidate L j) := by
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨_,hi1,hi2⟩ := mem_band.mp hi
  obtain ⟨_,hj1,hj2⟩ := mem_band.mp hj
  rcases lt_or_gt_of_ne hne with h|h
  · exact (not_lt.mpr (hi2.trans (endPt_mono hl (Nat.succ_le_of_lt h)))) hj1
  · exact (not_lt.mpr (hj2.trans (endPt_mono hl (Nat.succ_le_of_lt h)))) hi1

lemma candidate_mass :
    ∀ᶠ L : ℝ in atTop, ∀ i, W ≤ primeHarmonicMass (candidate L i) ∧
      primeHarmonicMass (candidate L i) ≤ 27/25 * W := by
  obtain ⟨C,hC,hm⟩ := band_error
  filter_upwards [minLog_large.eventually (eventually_ge_atTop (100*C)),
    eventually_ge_atTop (1:ℝ)] with L h hl
  intro i
  have he := (minLog_one hl).trans (min_endPt hl i)
  have hr : C / endPt L i ≤ 1/100 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le he)]
    linarith [min_endPt hl i]
  have ht := (hm (endPt L i) (endPt L (i+1)) he
    (endPt_mono hl (Nat.le_succ _))).trans hr
  rw [log_endPt hl, log_endPt hl,Nat.cast_add,Nat.cast_one,mul_add,mul_one,swing] at ht
  unfold candidate
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,W_one]

structure Columns (L : ℝ) where
  J : ℕ
  count : J = cols L
  hL : 1000 ≤ L
  P : Fin J → Finset G
  hdis : ∀ i j, j ≠ i → Disjoint (P i) (P j)
  hP : ∀ i, P i ⊆ band (minLog L) (reserveTop L)
  mass : ∀ i, W ≤ primeHarmonicMass (P i)
  top : ∀ i, primeHarmonicMass (P i) ≤ 27/25 * W

namespace Columns
variable {L : ℝ} (c : Columns L)

abbrev pool := univ.biUnion c.P
abbrev pads := supply L c.pool
abbrev Label := (j : Fin c.J) → c.P j
abbrev tuple (d : c.Label) : G := ∏ i, (d i).val
abbrev V := ∏ i, primeHarmonicMass (c.P i)
abbrev S := padMass c.pads

include c in
lemma large : 1 ≤ L := by linarith [c.hL]
lemma logJ : (c.J : ℝ) ≤ log L := by rw [c.count]; exact col_log c.large

lemma sub (i : Fin c.J) : c.P i ⊆ c.pool := subset_biUnion_of_mem _ (mem_univ i)
lemma pool_sub : c.pool ⊆ band (minLog L) (reserveTop L) := biUnion_subset.mpr (fun i _ => c.hP i)
lemma pool_reserve : c.pool ⊆ band 1 (reserveTop L) :=
  c.pool_sub.trans (band_mono (minLog_one c.large) le_rfl)
lemma pool_prime {p : G} (hp : p ∈ c.pool) : IsPrimaryPrime p :=
  (mem_band.mp (c.pool_sub hp)).1

lemma dis : Disjoint c.pool c.pads :=
  disjoint_left.mpr (fun _ h1 h2 => ((mem_supply c.large).mp h2).2 h1)

lemma union_sub : c.pool ∪ c.pads ⊆ band 1 L :=
  union_subset (c.pool_reserve.trans (band_mono le_rfl (reserve_le c.large))) supply_le

lemma pool_mass : primeHarmonicMass c.pool ≤ 9/20000 * log L := by
  have hd : ((univ : Finset (Fin c.J)) : Set (Fin c.J)).PairwiseDisjoint c.P :=
    fun i _ j _ h => c.hdis i j (Ne.symm h)
  rw [harmonic_eq,pool,sum_biUnion hd]
  have hm := sum_le_sum (s:=univ) (fun i _ => c.top i)
  simp only [harmonic_eq,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hm
  apply hm.trans
  rw [c.count]
  have := W_pos
  exact (mul_le_mul_of_nonneg_right (col_le c.large) (by positivity : (0:ℝ) ≤ 27/25 * W)).trans_eq
    (by unfold a; field_simp; ring)

end Columns

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

abbrev Fraction (r : G → ℝ) := ∀ p, r p ∈ Set.Icc (0 : ℝ) 1
def cost (r : G → ℝ) (P : Finset G) := ∑ p ∈ P, (1-r p) / N p

def ratio (f g : G → ℂ) (p : G) : ℝ := ‖f p‖ * ‖g p‖
def loss (L : ℝ) (f : G → ℂ) := cost (fun p => ‖f p‖) (band 1 L)

theorem ratio_frac {f g : Fn} (hf : B f) (hg : B g) : Fraction (ratio f g) := by
  intro p
  exact ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _),
    (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _)).trans (hg.2.1 _)⟩

theorem ratio_cost {f g : Fn} (hf : B f) (hg : B g) {L : ℝ}
    (h1 : loss L f ≤ b * log L) (h2 : loss L g ≤ b * log L) :
    cost (ratio f g) (band 1 L) ≤ 2*b*log L := by
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  unfold loss cost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (N_nn _)
  unfold ratio
  nlinarith [mul_nonneg (sub_nonneg.mpr (hf.2.1 p)) (sub_nonneg.mpr (hg.2.1 p))]

lemma cost_mono {r : G → ℝ} (hr : Fraction r) {P Q : Finset G} (hp : P ⊆ Q) :
    cost r P ≤ cost r Q :=
  sum_le_sum_of_subset_of_nonneg hp (fun p _ _ =>
    div_nonneg (sub_nonneg.mpr (hr p).2) (N_nn _))

lemma cost_nonneg {r : G → ℝ} (hr : Fraction r) (P : Finset G) : 0 ≤ cost r P :=
  sum_nonneg (fun p _ => div_nonneg (sub_nonneg.mpr (hr p).2) (N_nn _))

lemma discard_budget {L : ℝ} (hl : 1 ≤ L) (hj : a * log L / 2 ≤ (cols L:ℝ)) :
    2 * b * log L ≤ (cols L:ℝ) * (W / 100) := by
  have hw := W_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤ W/100))
  have he : b ≤ 1/2000000 := by
    unfold b
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hw' : 1001 ≤ W := by unfold W; linarith [Real.add_one_le_exp 1000]
    linarith
  have hh : a * log L / 2 * (W / 100) = log L/480000 := by
    unfold a
    field_simp
    <;> ring
  rw [hh]
  linarith [mul_le_mul_of_nonneg_right he (log_nonneg hl),log_nonneg hl]

lemma choose_count {L : ℝ} (hl : 1 ≤ L) (hj : a * log L / 2 ≤ (cols L:ℝ))
    {r : G → ℝ} (hr : Fraction r) (hc : cost r (band 1 L) ≤ 2 * b * log L) :
    cols L ≤ ((range (2*cols L)).filter (fun i => cost r (candidate L i) ≤ W/100)).card := by
  let good (i : ℕ) := cost r (candidate L i) ≤ W/100
  let D := (range (2*cols L)).filter (fun i => ¬good i)
  have hd : (D : Set ℕ).PairwiseDisjoint (candidate L) :=
    fun _ _ _ _ hij => candidate_disjoint hl hij
  have he : (D.card : ℝ) * (W/100) ≤ cost r (D.biUnion (candidate L)) := by
    rw [cost,sum_biUnion hd,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => le_of_not_ge (mem_filter.mp hi).2
  have hs : D.biUnion (candidate L) ⊆ band 1 L := by
    apply biUnion_subset.mpr
    exact fun i hi => (candidate_bound hl (mem_range.mp (mem_filter.mp hi).1)).trans
      (band_mono (minLog_one hl) (reserve_le hl))
  have ht := he.trans ((cost_mono hr hs).trans (hc.trans (discard_budget hl hj)))
  have hcard : D.card ≤ cols L := by
    exact_mod_cast le_of_mul_le_mul_right ht (by have := W_pos; positivity)
  have add : ((range (2*cols L)).filter good).card + D.card = 2*cols L :=
    (card_filter_add_card_filter_not good).trans (card_range _)
  change cols L ≤ ((range (2*cols L)).filter good).card
  omega

def Suitable {L : ℝ} (c : Columns L) (r : G → ℝ) : Prop :=
  Fraction r ∧ cost r (band 1 L) ≤ 2*b*log L ∧ ∀ i, cost r (c.P i) ≤ W / 100

theorem eventually_columns :
    ∀ᶠ L : ℝ in atTop, ∀ r : G → ℝ, Fraction r → cost r (band 1 L) ≤ 2*b*log L →
      ∃ c : Columns L, Suitable c r := by
  filter_upwards [candidate_mass, eventually_half_col, eventually_ge_atTop (1000:ℝ)]
    with L hm hj hl
  intro r hr hc
  have hL : 1 ≤ L := by linarith
  let T := (range (2*cols L)).filter fun i => cost r (candidate L i) ≤ W/100
  have ht : Fintype.card (Fin (cols L)) ≤ Fintype.card T := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact choose_count hL hj hr hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  let c : Columns L := {
    J := cols L
    count := rfl
    hL := hl
    P := fun i => candidate L (e i).val
    hdis := fun i j hij => candidate_disjoint hL (fun h => hij
      (e.injective (Subtype.ext h.symm)))
    hP := fun i => candidate_bound hL (mem_range.mp (mem_filter.mp (e i).property).1)
    mass := fun i => (hm _).1
    top := fun i => (hm _).2 }
  exact ⟨c,hr,hc,fun i => (mem_filter.mp (e i).property).2⟩
