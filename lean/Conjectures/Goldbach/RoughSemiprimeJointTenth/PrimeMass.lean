import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

/-! Disjoint boxes, two Mertens estimates, and the prime number theorem. -/

section
/-!
The short factor ranges over disjoint half-open boxes.  We only use a
surjection onto the set of reflected primes, so a diagonal semiprime also
pays for exactly one element of the original set.  The large-factor interval
is enlarged by the ratio of the two ends of a box.
-/

open Filter Finset
open scoped Classical
noncomputable section
namespace JointTenth

def central (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)

def target (N : ℕ) : Finset ℕ :=
  (central N).filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
    N-p = q*r ∧ q^100 ≤ N^21)

def ratio : ℝ := 10001 / 10000
def start (N : ℕ) : ℝ := (N:ℝ) ^ (1/5:ℝ)
def stop (N : ℕ) : ℝ := (N:ℝ) ^ (21/100:ℝ)
def edge (N j : ℕ) : ℝ := start N * ratio^j
def bins (N : ℕ) : ℕ := ⌊Real.logb ratio (stop N / start N)⌋₊ + 1

def small (N j : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun q => q.Prime ∧ edge N j ≤ q ∧ (q:ℝ) < edge N (j+1))

def lowerR (N j : ℕ) := (N:ℝ) / (3 * edge N (j+1))
def upperR (N j : ℕ) := 2 * (N:ℝ) / (3 * edge N j)
def large (N j : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun r => r.Prime ∧ lowerR N j < r ∧ (r:ℝ) ≤ upperR N j)

def hits (N j r : ℕ) : Finset ℕ :=
  (small N j).filter (fun q => r*q < N ∧ (N-r*q).Prime)

def boxPairs (N j : ℕ) := (large N j).sigma (hits N j)
def boxCount (N j : ℕ) : ℝ := ((boxPairs N j).card : ℝ)
def boxMass (N j : ℕ) : ℝ := ((large N j).card : ℝ) * ((small N j).card : ℝ)

theorem ratio_one : 1 < ratio := by norm_num [ratio]
theorem ratio_pos : 0 < ratio := zero_lt_one.trans ratio_one
theorem start_pos {N : ℕ} (h : 0 < N) : 0 < start N :=
  Real.rpow_pos_of_pos (by exact_mod_cast h) _
theorem stop_pos {N : ℕ} (h : 0 < N) : 0 < stop N :=
  Real.rpow_pos_of_pos (by exact_mod_cast h) _
theorem start_le_stop {N : ℕ} (h : 0 < N) : start N ≤ stop N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h : (1:ℝ) ≤ N) (by norm_num)
theorem edge_pos {N : ℕ} (h : 0 < N) (j : ℕ) : 0 < edge N j :=
  mul_pos (start_pos h) (pow_pos ratio_pos _)
theorem edge_succ (N j : ℕ) : edge N (j+1) = edge N j * ratio := by
  rw [edge, edge, pow_succ, mul_assoc]
theorem edge_mono {N : ℕ} (h : 0 < N) : Monotone (edge N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ratio_one.le hij) (start_pos h).le
theorem edge_low {N : ℕ} (h : 0 < N) (j : ℕ) : start N ≤ edge N j := by
  simpa [edge] using edge_mono h (Nat.zero_le j)

theorem edge_high {N j : ℕ} (h : 0 < N) (hj : j < bins N) : edge N j ≤ stop N := by
  have hy : 0 < stop N / start N := div_pos (stop_pos h) (start_pos h)
  have ht : 0 ≤ Real.logb ratio (stop N / start N) := by
    rw [Real.le_logb_iff_rpow_le ratio_one hy, Real.rpow_zero, le_div_iff₀ (start_pos h), one_mul]
    exact start_le_stop h
  have hx : (j:ℝ) ≤ Real.logb ratio (stop N / start N) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans (Nat.floor_le ht)
  rw [Real.le_logb_iff_rpow_le ratio_one hy, Real.rpow_natCast, le_div_iff₀ (start_pos h)] at hx
  rwa [edge, mul_comm]

lemma cover {N : ℕ} (h : 0 < N) {q : ℝ} (ha : start N ≤ q) (hb : q ≤ stop N) :
    ∃ j ∈ range (bins N), edge N j ≤ q ∧ q < edge N (j+1) := by
  have hx : 0 < q := (start_pos h).trans_le ha
  have hy : 0 < q / start N := div_pos hx (start_pos h)
  have ht : 0 ≤ Real.logb ratio (q / start N) := by
    rwa [Real.le_logb_iff_rpow_le ratio_one hy, Real.rpow_zero, le_div_iff₀ (start_pos h), one_mul]
  let j := ⌊Real.logb ratio (q / start N)⌋₊
  have hx₀ : (j:ℝ) ≤ Real.logb ratio (q / start N) := Nat.floor_le ht
  have hx₁ : Real.logb ratio (q / start N) < ((j+1 : ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  rw [Real.le_logb_iff_rpow_le ratio_one hy, Real.rpow_natCast, le_div_iff₀ (start_pos h)] at hx₀
  rw [Real.logb_lt_iff_lt_rpow ratio_one hy, Real.rpow_natCast, div_lt_iff₀ (start_pos h)] at hx₁
  have j0 : edge N j ≤ q := by rwa [edge, mul_comm]
  have jt : (j:ℝ) ≤ Real.logb ratio (stop N / start N) := by
    rw [Real.le_logb_iff_rpow_le ratio_one (div_pos (stop_pos h) (start_pos h)),
      Real.rpow_natCast, le_div_iff₀ (start_pos h)]
    exact hx₀.trans hb
  refine ⟨j, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor jt)), j0, ?_⟩
  rwa [edge, mul_comm]

lemma small_disjoint {N : ℕ} (h : 0 < N) :
    (↑(range (bins N)) : Set ℕ).PairwiseDisjoint (small N) := by
  have aux : ∀ i j : ℕ, i < j → Disjoint (small N i) (small N j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hi hj
    exact ((mem_filter.mp hi).2.2.2.not_ge <|
      (edge_mono h (Nat.succ_le_of_lt hij)).trans (mem_filter.mp hj).2.2.1)
  intro i _ j _ hne
  rcases hne.lt_or_gt with hl | hr
  · exact aux i j hl
  · exact (aux j i hr).symm

lemma first_factor {N p q r : ℕ} (h : 0 < N) (hp : p ∈ central N) (hq : q.Prime)
    (hm : N-p = q*r) (hb : q^100 ≤ N^21) :
    start N < (q : ℝ) ∧ (q : ℝ) ≤ stop N := by
  have hq₀ : 0 ≤ (q:ℝ) := by positivity
  have hmin : (N-p).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le ⟨r,hm⟩
  have hc : N < q^5 :=
    ((mem_filter.mp hp).2.2.2.2.2).trans_le (Nat.pow_le_pow_left hmin 5)
  have hn : 0 ≤ (N:ℝ) := by positivity
  constructor
  · rw [← pow_lt_pow_iff_left₀ (start_pos h).le hq₀ (by decide : 5 ≠ 0)]
    unfold start
    rw [← Real.rpow_mul_natCast hn]
    norm_num
    exact_mod_cast hc
  · rw [← pow_le_pow_iff_left₀ hq₀ (stop_pos h).le (by decide : 100 ≠ 0)]
    unfold stop
    rw [← Real.rpow_mul_natCast hn]
    norm_num
    exact_mod_cast hb

theorem target_count_le {N : ℕ} (h : 0 < N) :
    ((target N).card:ℝ) ≤ ∑ j ∈ range (bins N), boxCount N j := by
  let pool := (range (bins N)).sigma (boxPairs N)
  have hsurj : Set.SurjOn (fun u : Σ _ : ℕ, Σ _ : ℕ, ℕ => N-u.2.1*u.2.2)
      (↑pool) (↑(target N)) := by
    intro p hp
    obtain ⟨hc,q,r,hq,hr,_,hm,hb⟩ := mem_filter.mp hp
    obtain ⟨ha,ht⟩ := first_factor h hc hq hm hb
    obtain ⟨j,hj,hlo,hhi⟩ := cover h ha.le ht
    obtain ⟨hpN,hpP,hpL,hpU,_⟩ := mem_filter.mp hc
    have hpN' := mem_range.mp hpN
    have hpp := hpP.pos
    have hpr : r*q = N-p := by rw [hm, mul_comm]
    have hrl : N < 3*(r*q) := by omega
    have hru : 3*(r*q) ≤ 2*N := by omega
    have hrq : r*q < N := by omega
    have hrN : r ≤ N := (Nat.le_mul_of_pos_right r hq.pos).trans hrq.le
    have hqN : q ≤ N := (Nat.le_mul_of_pos_left q hr.pos).trans hrq.le
    have hrR : 0 < (r:ℝ) := by exact_mod_cast hr.pos
    have hrl' : (N:ℝ) < 3*(r*q:ℝ) := by exact_mod_cast hrl
    have hru' : 3*(r*q:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hru
    have hlarge : r ∈ large N j := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos,hrN⟩, hr, ?_, ?_⟩
      · apply (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3) (edge_pos h (j+1)))).mpr
        nlinarith only [hrl',mul_lt_mul_of_pos_left hhi hrR]
      · apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3) (edge_pos h j))).mpr
        nlinarith only [hru',mul_le_mul_of_nonneg_left hlo hrR.le]
    have hsmall : q ∈ small N j := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hqN⟩,hq,hlo,hhi⟩
    have hq' : q ∈ hits N j r := mem_filter.mpr ⟨hsmall,hrq,by
      rw [hpr, Nat.sub_sub_self hpN'.le]; exact hpP⟩
    refine ⟨⟨j,⟨r,q⟩⟩, mem_sigma.mpr ⟨hj,mem_sigma.mpr ⟨hlarge,hq'⟩⟩, ?_⟩
    exact (congrArg (fun t => N-t) hpr).trans (Nat.sub_sub_self hpN'.le)
  have hcard : (target N).card ≤ pool.card := card_le_card_of_surjOn _ hsurj
  simpa only [pool,card_sigma,Nat.cast_sum,boxCount] using
    (Nat.cast_le.mpr hcard : ((target N).card:ℝ) ≤ (pool.card:ℝ))

end JointTenth

end
end

section
/-!
Uniform bounds on the moving endpoints. The small factor is allowed at
N^(21/100). The right edge of its last box is strictly below N^0.210001.
The affine majorant retains the variation of the complementary logarithm.
-/

noncomputable section
open Finset Filter Real
open scoped Classical
namespace JointTenth

def nu : ℝ := 210001/1000000
def leftExp : ℝ := 1/5
def span : ℝ := (2 - 1 / ratio) / 3
def fee (t : ℝ) := 93205/100000 + (159/100)*t
def power (N : ℕ) (t : ℝ) := (N:ℝ)^t
def loc (N : ℕ) (q : ℝ) := log q / log N
def coverPrimes (N : ℕ) := (range (bins N)).biUnion (small N)

structure Big (N : ℕ) : Prop where
  hn : 4 ≤ N
  hl : 10^8 ≤ log (N:ℝ)

theorem big_eventually : ∀ᶠ N : ℕ in atTop, Big N := by
  filter_upwards [eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (10^8)]
    with N hn hl
  exact ⟨hn,hl⟩

theorem fee_mono : Monotone fee := by intro a b hab; unfold fee; linarith
theorem span_range : 1/3 ≤ span ∧ span ≤ 1 := by norm_num [span,ratio]
theorem span_pos : 0 < span := by linarith [span_range.1]

theorem affine_fee {t : ℝ} (hl : 1/5 ≤ t) (hu : t ≤ 21/100) :
    1 + 1/50000 ≤ (1-t-1/100000)*fee t := by
  unfold fee
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl]

theorem logBand : log (nu / leftExp) < 48796 / 1000000 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := -(10001/200000)) (by norm_num) 5
  rw [show 1 - -(10001/200000:ℝ) = nu / leftExp by norm_num [nu,leftExp]] at h
  have ht := (abs_le.mp h).2
  norm_num [sum_range_succ] at ht
  norm_num [nu,leftExp] at *
  linarith

variable {N j : ℕ}

theorem Big.pos (h : Big N) : 0 < N := by have := h.hn; omega
theorem Big.one (h : Big N) : (1:ℝ) < N := by exact_mod_cast (show 1 < N by have := h.hn; omega)
theorem Big.Xpos (h : Big N) : (0:ℝ) < N := zero_lt_one.trans h.one
theorem Big.Lpos (h : Big N) : 0 < log (N:ℝ) := Real.log_pos h.one

theorem Big.hp (h : Big N) {a b : ℝ} (hab : a ≤ b) :
    power N a ≤ power N b := Real.rpow_le_rpow_of_exponent_le h.one.le hab

theorem Big.four (h : Big N) : 4 ≤ power N (1/1000000) := by
  apply (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos h.Xpos _)).mp
  rw [Real.log_rpow h.Xpos]
  linarith [h.hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem Big.start_four (h : Big N) : 4 ≤ start N :=
  h.four.trans (h.hp (by norm_num : (1:ℝ)/1000000 ≤ 1/5))

theorem Big.edge_lt (h : Big N) (hj : j < bins N) :
    edge N (j+1) < power N nu := by
  have hratio : ratio < power N (1/1000000) :=
    lt_of_lt_of_le (by norm_num [ratio]) h.four
  rw [edge_succ]
  calc
    _ ≤ stop N * ratio := mul_le_mul_of_nonneg_right (edge_high h.pos hj) ratio_pos.le
    _ < stop N * power N (1/1000000) := mul_lt_mul_of_pos_left hratio (stop_pos h.pos)
    _ = power N nu := by
      unfold stop power nu
      rw [← Real.rpow_add h.Xpos]; norm_num

theorem Big.edge_quarter (h : Big N) (hj : j < bins N) :
    edge N (j+1) ≤ (N:ℝ)^(1/4:ℝ) :=
  (h.edge_lt hj).le.trans (h.hp (by norm_num [nu] : nu ≤ (1:ℝ)/4))

theorem Big.edge_tenth (h : Big N) (j : ℕ) : 2*(N:ℝ)^(1/10:ℝ) ≤ edge N j := by
  have hv := h.four.trans (h.hp (by norm_num : (1:ℝ)/1000000 ≤ 1/10))
  refine le_trans ?_ (edge_low h.pos j)
  have hx : start N = (N:ℝ)^(1/10:ℝ) * (N:ℝ)^(1/10:ℝ) := by
    rw [← Real.rpow_add h.Xpos]; norm_num [start]
  rw [hx]
  exact mul_le_mul_of_nonneg_right (by unfold power at hv; linarith) (by positivity)

theorem Big.loc_mem (h : Big N) (hj : j < bins N) :
    1/5 ≤ loc N (edge N j) ∧ loc N (edge N j) ≤ 21/100 := by
  have h₁ := Real.log_le_log (start_pos h.pos) (edge_low h.pos j)
  have h₂ := Real.log_le_log (edge_pos h.pos j) (edge_high h.pos hj)
  rw [start, Real.log_rpow h.Xpos] at h₁
  rw [stop, Real.log_rpow h.Xpos] at h₂
  exact ⟨(le_div_iff₀ h.Lpos).mpr h₁,(div_le_iff₀ h.Lpos).mpr h₂⟩

theorem Big.lower_pos (h : Big N) (j : ℕ) : 0 < lowerR N j :=
  div_pos h.Xpos (mul_pos (by norm_num) (edge_pos h.pos (j+1)))

theorem Big.log_lower (h : Big N) (j : ℕ) :
    (1-loc N (edge N j)-1/100000)*log (N:ℝ) ≤ log (lowerR N j) := by
  have hcost : log (3*ratio) ≤ (1/100000)*log (N:ℝ) := by
    refine (Real.log_le_sub_one_of_pos (mul_pos (by norm_num) ratio_pos)).trans ?_
    unfold ratio; linarith [h.hl]
  rw [lowerR, edge_succ, Real.log_div h.Xpos.ne'
    (mul_pos (by norm_num) (mul_pos (edge_pos h.pos j) ratio_pos)).ne',
    show 3*(edge N j * ratio) = 3*ratio*edge N j by ring,
    Real.log_mul (mul_pos (by norm_num) ratio_pos).ne' (edge_pos h.pos j).ne',
    sub_mul,sub_mul,loc,div_mul_cancel₀ _ h.Lpos.ne']
  linarith

theorem Big.lower_log (h : Big N) (hj : j < bins N) :
    (3/4)*log (N:ℝ) ≤ log (lowerR N j) := by
  refine le_trans ?_ (h.log_lower j)
  exact mul_le_mul_of_nonneg_right (by linarith [(h.loc_mem hj).2]) h.Lpos.le

theorem Big.lower_pow (h : Big N) (hj : j < bins N) :
    (N:ℝ)^(3/4:ℝ) ≤ lowerR N j := by
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos h.Xpos _) (h.lower_pos j)).mp
  rw [Real.log_rpow h.Xpos]
  exact h.lower_log hj

theorem Big.upper_pow (h : Big N) (j : ℕ) :
    upperR N j ≤ (N:ℝ)^(1-1/10:ℝ) := by
  rw [upperR, div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) (edge_pos h.pos j))]
  calc
    _ ≤ (N:ℝ)^(1-1/10:ℝ) * (3*(2*(N:ℝ)^(1/10:ℝ))) := by
      rw [show ∀ x y : ℝ, x*(3*(2*y)) = 6*(x*y) from fun x y => by ring,
        ← Real.rpow_add h.Xpos, sub_add_cancel, Real.rpow_one]
      linarith [h.Xpos]
    _ ≤ _ := by gcongr; exact h.edge_tenth _

theorem Big.width (h : Big N) (j : ℕ) :
    upperR N j - lowerR N j = span * ((N:ℝ)/edge N j) := by
  rw [upperR,lowerR,edge_succ,span]
  have hd := (edge_pos h.pos j).ne'
  have hb := ratio_pos.ne'
  field_simp

theorem Big.ends (h : Big N) (j : ℕ) :
    0 < (N:ℝ)/edge N j ∧ lowerR N j < upperR N j ∧ upperR N j ≤ (N:ℝ)/edge N j := by
  have ht := div_pos h.Xpos (edge_pos h.pos j)
  refine ⟨ht,sub_pos.mp ((h.width j).symm ▸ mul_pos span_pos ht),?_⟩
  rw [upperR]
  have he := edge_pos h.pos j
  field_simp
  linarith [h.Xpos]

theorem Big.covers (h : Big N) {q : ℕ} (hq : q ∈ coverPrimes N) :
    q.Prime ∧ start N ≤ q ∧ (q:ℝ) < power N nu := by
  obtain ⟨i,hi,hqi⟩ := mem_biUnion.mp hq
  obtain ⟨_,hp,hl,hu⟩ := mem_filter.mp hqi
  exact ⟨hp,(edge_low h.pos i).trans hl,hu.trans (h.edge_lt (mem_range.mp hi))⟩

def binCost : ℝ := 1 + 1 / log ratio

lemma binCost_pos : 0 < binCost := by
  have hp := Real.log_pos ratio_one
  unfold binCost
  positivity

theorem Big.bins_le (h : Big N) : (bins N : ℝ) ≤ binCost * log (N:ℝ) := by
  have hy := div_pos (stop_pos h.pos) (start_pos h.pos)
  have ht : 0 ≤ Real.logb ratio (stop N / start N) := by
    rw [Real.le_logb_iff_rpow_le ratio_one hy, Real.rpow_zero, le_div_iff₀ (start_pos h.pos), one_mul]
    exact start_le_stop h.pos
  have hg := Nat.floor_le ht
  rw [bins,Nat.cast_add,Nat.cast_one,binCost,add_mul,one_mul,one_div,← div_eq_inv_mul]
  refine le_trans (add_le_add_left hg _) ?_
  rw [Real.logb,Real.log_div (stop_pos h.pos).ne' (start_pos h.pos).ne',
    stop,start,Real.log_rpow h.Xpos,Real.log_rpow h.Xpos]
  have hl : 1 ≤ log (N:ℝ) := by linarith [h.hl]
  have hpos := Real.log_pos ratio_one
  field_simp
  nlinarith only [hl,hpos,mul_nonneg (sub_nonneg.mpr hl) hpos.le]

end JointTenth

end
end

section
/-!
One estimate for the whole interval. The weight on the small primes is
affine in log q, so Mertens' first and second estimates suffice. The
normalization S is half the usual singular series.
-/

noncomputable section
open Finset Filter Real
open scoped Classical
namespace JointTenth

variable {N j : ℕ}

def rate (N : ℕ) (q : ℕ) : ℝ := fee (loc N q) / q

def PrimeMass (N : ℕ) : Prop :=
  (∑ q ∈ coverPrimes N, (1:ℝ) / q) ≤ 488/10000 ∧
  (∑ q ∈ coverPrimes N, log (q:ℝ) / q) ≤ (10002/1000000) * log (N:ℝ) ∧
  ∀ j < bins N, ((large N j).card:ℝ) ≤
    span * ((N:ℝ) / edge N j) * fee (loc N (edge N j)) / log N

theorem rate_sum (h : Big N) (hm : PrimeMass N) :
    (∑ q ∈ coverPrimes N, rate N q) ≤
      93205/100000 * (488/10000) + (159/100) * (10002/1000000) := by
  have hlog := (div_le_iff₀ h.Lpos).mpr hm.2.1
  calc
    _ = 93205/100000 * (∑ q ∈ coverPrimes N, (1:ℝ)/q) +
        (159/100) * ((∑ q ∈ coverPrimes N, log (q:ℝ)/q) / log N) := by
      rw [sum_div,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro q _
      unfold rate fee loc
      ring
    _ ≤ _ := by gcongr; exact hm.1

theorem point_rate (h : Big N) {q : ℕ} (hq : q ∈ small N j) :
    fee (loc N (edge N j)) / edge N j ≤ ratio * rate N q := by
  obtain ⟨_,hp,hl,hu⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hp.pos
  have he := edge_pos h.pos j
  have hf : fee (loc N (edge N j)) ≤ fee (loc N q) :=
    fee_mono (div_le_div_of_nonneg_right (Real.log_le_log he hl) h.Lpos.le)
  have hfee : 0 ≤ fee (loc N q) := by
    have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hp.pos
    have hx := div_nonneg (Real.log_nonneg hq₁) h.Lpos.le
    unfold fee loc
    positivity
  rw [edge_succ] at hu
  rw [rate,← mul_div_assoc,div_le_div_iff₀ he hq₀]
  calc
    _ ≤ fee (loc N q) * (edge N j * ratio) :=
      (mul_le_mul_of_nonneg_right hf hq₀.le).trans (mul_le_mul_of_nonneg_left hu.le hfee)
    _ = _ := by ring

theorem box_mass_le (h : Big N) (hm : PrimeMass N) (hj : j ∈ range (bins N)) :
    boxMass N j ≤ span * ratio * ((N:ℝ) / log N) * ∑ q ∈ small N j, rate N q := by
  have hsp := span_pos
  have hl := h.Lpos
  rw [boxMass,mul_comm,← nsmul_eq_mul,← sum_const,mul_sum]
  apply sum_le_sum
  intro q hq
  apply le_trans (hm.2.2 j (mem_range.mp hj))
  calc
    _ = (span*((N:ℝ)/log N)) * (fee (loc N (edge N j)) / edge N j) := by ring
    _ ≤ (span*((N:ℝ)/log N)) * (ratio * rate N q) :=
      mul_le_mul_of_nonneg_left (point_rate h hq) (by positivity)
    _ = _ := by ring

theorem mass_le (h : Big N) (hm : PrimeMass N) :
    (∑ j ∈ range (bins N), boxMass N j) ≤
      (20467/1000000) * ((N:ℝ)/log N) := by
  have hL := h.Lpos
  have hs := span_pos
  have hr := ratio_pos
  calc
    _ ≤ ∑ j ∈ range (bins N), span * ratio * ((N:ℝ)/log N) *
          ∑ q ∈ small N j, rate N q := sum_le_sum fun _ hj => box_mass_le h hm hj
    _ = span * ratio * ((N:ℝ)/log N) * ∑ q ∈ coverPrimes N, rate N q := by
      rw [coverPrimes,sum_biUnion (small_disjoint h.pos),mul_sum]
    _ ≤ span * ratio * ((N:ℝ)/log N) *
        (93205/100000 * (488/10000) + (159/100) * (10002/1000000)) :=
      mul_le_mul_of_nonneg_left (rate_sum h hm) (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm (span * ratio) ((N:ℝ)/log N)]
      exact mul_le_mul_of_nonneg_right (by norm_num [span,ratio]) (by positivity)

def unitSize (N : ℕ) (S : ℝ) := S * N / (log (N:ℝ))^2

def BoxEstimate (N : ℕ) (S K : ℝ) : Prop :=
  ∀ j < bins N, boxCount N j ≤
    K * S * boxMass N j / log N + (N:ℝ) / (log (N:ℝ))^4

theorem box_errors (h : Big N) (hL : 400000 * binCost ≤ log (N:ℝ))
    {S : ℝ} (hs : 1/2 ≤ S) :
    (bins N:ℝ) * ((N:ℝ) / (log (N:ℝ))^4) ≤ (5/1000000) * unitSize N S := by
  have hp := h.Lpos
  calc
    _ ≤ (binCost * log N) * ((N:ℝ) / (log (N:ℝ))^4) :=
      mul_le_mul_of_nonneg_right (h.bins_le) (by positivity)
    _ = binCost * ((N:ℝ)/(log (N:ℝ))^3) := by field_simp
    _ ≤ (5/1000000*S*log N) * ((N:ℝ)/(log (N:ℝ))^3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [hL,mul_le_mul_of_nonneg_right hs hp.le]
    _ = (5/1000000) * unitSize N S := by unfold unitSize; field_simp

theorem joint_bound (h : Big N) (hm : PrimeMass N)
    (hL : 400000 * binCost ≤ log (N:ℝ)) {S K : ℝ} (hs : 1/2 ≤ S) (hk : 0 ≤ K)
    (hu : BoxEstimate N S K) :
    ((target N).card:ℝ) ≤ (K * (20467/1000000) + 5/1000000) * unitSize N S := by
  have hsp : 0 < S := by linarith
  have hp := h.Lpos
  apply le_trans (target_count_le h.pos)
  calc
    _ ≤ ∑ j ∈ range (bins N), (K * S * boxMass N j / log N + (N:ℝ)/(log (N:ℝ))^4) :=
      sum_le_sum fun j hj => hu j (mem_range.mp hj)
    _ = K * S * (∑ j ∈ range (bins N), boxMass N j) / log N +
        (bins N:ℝ) * ((N:ℝ)/(log (N:ℝ))^4) := by
      rw [sum_add_distrib,← sum_div,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    _ ≤ K * S * ((20467/1000000)*((N:ℝ)/log N)) / log N +
        (5/1000000) * unitSize N S := by
      apply add_le_add _ (box_errors h hL hs)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mass_le h hm) (by positivity)) hp.le
    _ = _ := by unfold unitSize; ring

theorem ratio_of_bounds (h : Big N) (hm : PrimeMass N)
    (hL : 400000 * binCost ≤ log (N:ℝ)) {S K D : ℝ} (hs : 1/2 ≤ S) (hk : 0 ≤ K)
    (hu : BoxEstimate N S K) (hd : D * unitSize N S ≤ ((central N).card:ℝ))
    {a b : ℕ} (hmargin : (a:ℝ) * (K * (20467/1000000) + 5/1000000) ≤ (b:ℝ)*D) :
    a * (target N).card ≤ b * (central N).card := by
  have hsp : 0 < S := by linarith
  have hh : 0 ≤ unitSize N S := by unfold unitSize; positivity
  have hv : (a:ℝ)*((target N).card:ℝ) ≤ (b:ℝ)*((central N).card:ℝ) :=
    calc
      _ ≤ (a:ℝ)*((K * (20467/1000000) + 5/1000000) * unitSize N S) :=
        mul_le_mul_of_nonneg_left (joint_bound h hm hL hs hk hu) (by positivity)
      _ ≤ (b:ℝ)*(D * unitSize N S) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmargin hh
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  exact_mod_cast hv

end JointTenth

end
end

section
/-!
The two prime moments needed for the affine weight. The estimates at the
two ends are applied once each, irrespective of the number of boxes.
-/

noncomputable section
open Finset Filter Real
open scoped Classical
namespace JointTenth

def pre : ℝ := 1999999 / 10000000
def primePrefix (x : ℝ) : Finset ℕ := (range (⌊x⌋₊ + 1)).filter Nat.Prime

def FirstMertens : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(∑ p ∈ primePrefix x, log (p:ℝ) / p) - log x| ≤ C

def SecondMertens : Prop :=
  ∃ M C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ primePrefix x, (1:ℝ) / p) - (log (log x) + M)| ≤ C / log x

theorem log_cover_up : log (nu / pre) ≤ 48797 / 1000000 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num [leftExp,pre] : (0:ℝ) < leftExp/pre)
  have hd : leftExp / pre - 1 ≤ 1 / 1000000 := by norm_num [leftExp,pre]
  have he : (nu / pre) = (nu / leftExp) * (leftExp / pre) := by norm_num [nu,leftExp,pre]
  rw [he,Real.log_mul (by norm_num [nu,leftExp]) (by norm_num [leftExp,pre])]
  linarith [logBand]

variable {N : ℕ}

lemma primePrefix_mono : Monotone primePrefix := by
  intro x y hxy p hp
  exact mem_filter.mpr ⟨mem_range.mpr
    (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hp).1)
      (Nat.add_le_add_right (Nat.floor_mono hxy) _)),(mem_filter.mp hp).2⟩

lemma Big.pre_four (h : Big N) : 4 ≤ power N pre :=
  h.four.trans (h.hp (by norm_num [pre]))
lemma Big.pre_nu (h : Big N) : power N pre ≤ power N nu := h.hp (by norm_num [nu,pre])

theorem cover_sum_le (h : Big N) (f : ℕ → ℝ) (hf : ∀ p : ℕ, p.Prime → 0 ≤ f p) :
    ∑ p ∈ coverPrimes N, f p ≤
      (∑ p ∈ primePrefix (power N nu), f p) - (∑ p ∈ primePrefix (power N pre), f p) := by
  rw [← sum_sdiff_eq_sub (primePrefix_mono h.pre_nu)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpP,hlo,hhi⟩ := h.covers hp
    have hlt : power N pre < p :=
      (Real.rpow_lt_rpow_of_exponent_lt h.one (by norm_num [pre] : pre < 1/5)).trans_le hlo
    refine mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hhi.le)), hpP⟩, ?_⟩
    intro he
    have hle : p ≤ ⌊power N pre⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp he).1)
    exact hlt.not_ge ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith [h.pre_four])))
  · intro p hp _
    exact hf p (mem_filter.mp (mem_sdiff.mp hp).1).2

theorem log_grows : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem first_bound (hfirst : FirstMertens) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ coverPrimes N, log (q:ℝ)/q)
      ≤ (10002/1000000)*log (N:ℝ) := by
  obtain ⟨C,hC⟩ := hfirst
  filter_upwards [big_eventually, log_grows.eventually_ge_atTop (3000000*C)]
    with N h hL
  have hu := (abs_le.mp (hC (power N nu) (by linarith [h.pre_nu,h.pre_four]))).2
  have hv := (abs_le.mp (hC (power N pre) (by linarith [h.pre_four]))).1
  rw [show log (power N nu) = nu * log N from Real.log_rpow h.Xpos _] at hu
  rw [show log (power N pre) = pre * log N from Real.log_rpow h.Xpos _] at hv
  apply le_trans (cover_sum_le h (fun p => log (p:ℝ)/p) ?_)
  · unfold pre nu at *
    linarith only [hL,h.Lpos,hu,hv]
  · intro p hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.pos)) (by positivity)

lemma mertens_cost (h : Big N) {C t : ℝ}
    (hL : 10000000 * C ≤ log (N:ℝ)) (ht : 1/10 ≤ t) :
    C / log (power N t) ≤ 1/1000000 := by
  have hpos : 0 < t := by linarith
  rw [power,Real.log_rpow h.Xpos,div_le_iff₀ (mul_pos hpos h.Lpos)]
  nlinarith only [hL,mul_le_mul_of_nonneg_right ht h.Lpos.le]

theorem second_bound (hsecond : SecondMertens) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ coverPrimes N, (1:ℝ) / q) ≤ 488/10000 := by
  obtain ⟨M,C,_,hMC⟩ := hsecond
  filter_upwards [big_eventually,log_grows.eventually_ge_atTop (10000000*C)]
    with N h hL
  have hu := (abs_le.mp (hMC (power N nu)
    (by linarith [h.pre_nu,h.pre_four]))).2.trans (mertens_cost h hL (t:=nu) (by norm_num [nu]))
  have hv := (abs_le.mp (hMC (power N pre) (by linarith [h.pre_four]))).1
  have hw := mertens_cost h hL (t:=pre) (by norm_num [pre])
  have hd : log (log (power N nu)) - log (log (power N pre)) ≤ 48797/1000000 := by
    rw [power,power,Real.log_rpow h.Xpos,Real.log_rpow h.Xpos,
      Real.log_mul (by norm_num [nu]) h.Lpos.ne',Real.log_mul (by norm_num [pre]) h.Lpos.ne']
    rw [add_sub_add_right_eq_sub,← Real.log_div (by norm_num [nu]) (by norm_num [pre])]
    exact log_cover_up
  apply le_trans (cover_sum_le h (fun p => (1:ℝ)/p) (fun p _ => by positivity))
  linarith only [hu,hv,hw,hd]

end JointTenth

end
end

section
/-!
An interval form of the ordinary prime estimate with an error uniform
over all moving boxes of the long factor.
-/

open Filter Real Finset MeasureTheory
open scoped Classical
noncomputable section
namespace JointTenth

def piSet (x : ℝ) : Finset ℕ := (Icc 1 ⌊x⌋₊).filter Nat.Prime
lemma pi_mono : Monotone piSet := by
  intro x y hxy p hp
  obtain ⟨h1,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h1).1,
    (mem_Icc.mp h1).2.trans (Nat.floor_mono hxy)⟩, hp⟩

variable {N j : ℕ}

lemma card_large (h : Big N) (j : ℕ) :
    ((large N j).card:ℝ) ≤ ((piSet (upperR N j)).card:ℝ) - ((piSet (lowerR N j)).card:ℝ) := by
  have hsub : large N j ⊆ piSet (upperR N j) \ piSet (lowerR N j) := by
    intro p hp
    obtain ⟨hp',hp,hl,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp').1,Nat.le_floor hu⟩,hp⟩,?_⟩
    intro hm
    have hb := (mem_Icc.mp (mem_filter.mp hm).1).2
    exact hl.not_ge ((Nat.cast_le.mpr hb).trans (Nat.floor_le (h.lower_pos j).le))
  have hle := pi_mono (h.ends j).2.1.le
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)
  rw [card_sdiff_of_subset hle, Nat.cast_sub (card_le_card hle)] at ht
  exact ht

lemma pnt_main {T L t x : ℝ} (ht : 0 < T) (hl : 0 < L)
    (htl : 1/5 ≤ t) (htu : t ≤ 21/100) (hx : (1-t-1/100000)*L ≤ log x) :
    span * T / log x ≤ span*T*(fee t - 1/50000)/L := by
  have hc : 0 < 1-t-1/100000 := by linarith
  have hs := span_pos
  have hf : 1 ≤ (1-t-1/100000) * (fee t - 1/50000) := by
    linarith only [affine_fee htl htu,htl]
  calc
    _ ≤ span*T / ((1-t-1/100000)*L) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hc hl) hx
    _ = span*T * (1/(1-t-1/100000))/L := by field_simp
    _ ≤ _ := by
      have hn : 1/(1-t-1/100000) ≤ fee t - 1/50000 := by
        rw [div_le_iff₀ hc,mul_comm]; exact hf
      gcongr

end JointTenth

end
end

section
open Finset Filter Real
open scoped Classical
noncomputable section
namespace JointTenth

lemma count_piSet (x : ℝ) : (piSet x).card = Nat.primeCounting ⌊x⌋₊ := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  rw [piSet,mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_,h⟩,hp⟩ => ⟨h,hp⟩,fun ⟨h,hp⟩ => ⟨⟨hp.pos,h⟩,hp⟩⟩

def Accurate (x : ℝ) : Prop :=
  (999999/1000000)*(x/log x) ≤ (piSet x).card ∧
    ((piSet x).card:ℝ) ≤ (1000001/1000000)*(x/log x)

lemma accurate : ∀ᶠ x : ℝ in atTop, Accurate x := by
  have hd : ∀ᶠ x : ℝ in atTop, x / log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (div_pos (by linarith) (log_pos hx)).ne'
  have hh := (Asymptotics.isEquivalent_iff_tendsto_one hd).mp Nat.isEquivalent_primeCounting
  filter_upwards [hh.eventually (eventually_lt_nhds (by norm_num : (1:ℝ) < 1000001/1000000)),
    hh.eventually (eventually_gt_nhds (by norm_num : (999999:ℝ)/1000000 < 1)),
    eventually_gt_atTop (1:ℝ)] with x hu hl hx
  have hp := div_pos (by linarith : 0 < x) (log_pos hx)
  rw [Accurate,count_piSet]
  exact ⟨((lt_div_iff₀ hp).mp hl).le,((div_lt_iff₀ hp).mp hu).le⟩

lemma price_difference {x y T L : ℝ} (hp : 0 < x) (hxy : x ≤ y) (hy : y ≤ T)
    (hl : 0 < L) (hx : 3/4*L ≤ log x) (ha : Accurate x) (hb : Accurate y) :
    ((piSet y).card:ℝ) - ((piSet x).card:ℝ) ≤
      (y-x)/log x + (span*T*(1/50000))/L := by
  have h₁ : 0 < log x := by linarith
  have h₂ := Real.log_le_log hp hxy
  have hu := hb.2.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (hp.le.trans hxy) h₁ h₂) (by norm_num))
  have he : (y+x)/1000000/log x ≤ (span*T*(1/50000))/L := by
    have hp' := hp.trans_le (hxy.trans hy)
    calc
      _ ≤ (T+T)/1000000/(3/4*L) := by have := hxy.trans hy; gcongr
      _ = ((2/1000000)/(3/4))*T/L := by field_simp;norm_num
      _ ≤ _ := by
        rw [mul_right_comm span]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [span_range.1]) hp'.le) hl.le
  refine (sub_le_sub hu ha.1).trans ?_
  refine le_trans ?_ (add_le_add (le_refl _) he)
  field_simp
  linarith

theorem long_prime_mass :
    ∀ᶠ N : ℕ in atTop, ∀ j < bins N, ((large N j).card:ℝ) ≤
      span * ((N:ℝ) / edge N j) * fee (loc N (edge N j)) / log N := by
  obtain ⟨x₀,hx⟩ := eventually_atTop.mp accurate
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [big_eventually,ht.eventually_ge_atTop x₀] with N h hv j hj
  have ha : x₀ ≤ lowerR N j := le_trans hv (h.lower_pow hj)
  obtain ⟨hT,hlu,hu⟩ := h.ends j
  have hd := (card_large h j).trans (price_difference (h.lower_pos j) hlu.le hu
    h.Lpos (h.lower_log hj) (hx _ ha) (hx _ (ha.trans hlu.le)))
  rw [h.width] at hd
  have hm := pnt_main hT h.Lpos (h.loc_mem hj).1 (h.loc_mem hj).2 (h.log_lower j)
  exact hd.trans ((add_le_add hm le_rfl).trans_eq (by ring))

theorem prime_mass_proved : ∀ᶠ N : ℕ in atTop, PrimeMass N := by
  have ha : FirstMertens := ⟨_,fun _ hx => ChenMertens.mertens_first hx⟩
  have hb : SecondMertens := ChenMertens.mertens_reciprocal_sum
  filter_upwards [first_bound ha,second_bound hb,long_prime_mass] with N h₁ h₂ h₃
  exact ⟨h₂,h₁,h₃⟩

end JointTenth

end
end
