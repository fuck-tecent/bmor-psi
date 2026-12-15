import Mathlib
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.BoxPrice
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.NumCheck
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.PriceProof
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.ClosePairs
import Conjectures.Goldbach.ExploreRoughGoldbachThreeWayAccountingIdentity

/-!
A signed Buchstab decomposition for the reflected prime window.
For the admissible factorizations of the sieve level we use GRH
distribution estimates. When the level is short we switch to a count
of rough complements.

We first finish the weighted estimate in Compressed.rough_minus_skew.
The accounting argument identifies the exceptional composites and
converts the weights to cardinalities. Compressed.Finish.joint gives
the combined lower bound before we use the assumed window bound.
-/

/-! Combine the signed estimate, the cost at the initial cutoff, and
the cost of the removed skew semiprimes. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
namespace Compressed.Price
open Compressed.Switch (Marked cost)
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ}

variable {a b c r u : ℝ} {s t : ℕ}

open WangSieve

lemma start_price (hg : Sound g m) :
    minusCharge g .initial 311 0.62459 0.21 ≤ -4.356 + 0.0879 := by
  have hh : 4 / (0.62459:ℝ) * charge g .initial 311 ≤ 0.0879 := by
    have hi : ((g 311).e:ℝ) ≤ 1372200000000 := by exact_mod_cast hg.price
    simp only [charge,value]
    linarith
  refine add_le_add ?_ hh
  rw [minus_first (by norm_num) (by norm_num) (by norm_num),
    show ((0.62459:ℝ)-0.21)/0.21 = 2*(1-541/42000) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(541:ℝ)/42000| < 1) 4)).1
  norm_num [sum_range_succ] at h ⊢
  linarith only [h,Real.log_two_gt_d9]

lemma net_lower (hf : ∀ᶠ n : ℕ in atTop, totalFee n ≤ 0.0325) :
    ∀ᶠ L : ℕ in atTop, Even L →
      3.4418 * base L ≤ weigh L (fun m => WuChen.Peel.I L m 0.21) -
        weigh L (Switch.skew L) := by
  obtain ⟨C,hc,hq⟩ := uniform ready 20000
  have hc' : 0 ≤ errorScale C := by unfold errorScale; positivity
  let e := (1:ℝ)/10^18
  have he : 0 < e := by unfold e; positivity
  have hs : ∀ᶠ n in atTop, Bound n [] false 0.21 (errorScale C) (-4.2335) := by
    filter_upwards [hq e he,fit he,fit (show 0 < 20001*e by positivity),
      fit (show 0 < 20001*(20001*e) by positivity),hf] with n q hn hn' hn'' hh
    refine (q.start ready hc hn hn' hn'').relax (by simp) le_rfl ?_
    unfold e
    linarith only [start_price ready,hh]
  have hl := at_root hc' (by norm_num : (-4.2335:ℝ) < -4.2334) hs
  filter_upwards [hl,Switch.skew_total 0.0001 (by norm_num),eventually_gt_atTop 1]
    with L hL hu hp hev
  have hl' := hL hev
  simp only [signed,Bool.false_eq_true,ite_false] at hl'
  linarith only [hl',hu hev,base_pos universal_half hp]

end Compressed.Price

end

/-! Completion of the weighted estimate. -/

noncomputable section
open Finset Filter
open WuChen.Mesh
open scoped Classical
namespace Compressed.Price.Box
variable {S J : Finset ℕ} {n i s t j k x y l u d : ℕ} {a b c r Q : ℝ} {f : Bool}

lemma support (hs : s ∈ outer n) (ht : t ∈ middle n s) (h : 0 < thirdFee n s t) :
    0.12 < top n t ∧ top n t ≤ 0.1561475 := by
  have hex : ∃ i ∈ inner n t, 0 < extra (top n s) (top n t) (top n i) := by
    by_contra! hno
    exact h.not_ge (sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (wt_pos bottom_pos (edge_bottom n) hi).le (hno i hi))
  obtain ⟨i,hi,hp⟩ := hex
  have h₀ := triangle hs ht hi
  refine ⟨(h₀.band ?_).2.1,h₀.b₁⟩
  by_contra! hm
  simp only [extra,ite_eq_right hm.1.not_gt,ite_eq_right hm.2.not_gt,lt_self_iff_false] at hp

lemma second_le (hn : Precise n) (hs : s ∈ outer n)
    (hx : x ∈ Ico 120 210) (hsa : slot x (top n s)) :
    mass x * secondFee n s ≤ realCost (row x) := by
  rw [row_eq,cost_sum]
  refine group hn (mass_pos (mem_Ico.mp hx).1).le _ axis (fun y => axis (y+1)) _
    (fun _ ht => (wt_pos bottom_pos (edge_bottom n) ht).le) ?_ ?_
  · intro y hy
    obtain ⟨ha,hb⟩ := axis_size (mem_Ico.mp hy).1
    exact ⟨ha,hb,cost_nn _⟩
  · intro t ht hf
    obtain ⟨ha,hb⟩ := support hs ht hf
    obtain ⟨y,hy,htb⟩ := yslot ha.le hb
    exact ⟨y,hy,htb,third_le hn hs ht (pair_of_mem hs ht hx hy hsa htb) hsa htb⟩

lemma extra_le (hn : Precise n) : totalFee n ≤ 0.0325 := by
  have hp : realCost (block 120 90) ≤ 0.0325 := by
    have hv : ((block 120 90:ℕ):ℝ) ≤ 32500000000 := by exact_mod_cast total
    unfold realCost
    linarith only [hv]
  refine le_trans ?_ hp
  rw [block_eq,cost_sum,← one_mul (totalFee n)]
  refine group hn zero_le_one _ axis (fun x => axis (x+1)) _
    (fun _ hs => (wt_pos (by norm_num : (0:ℝ) < 0.0801) (Switch.edge_start n) hs).le) ?_ ?_
  · intro x hx
    obtain ⟨ha,hb⟩ := axis_size (mem_Ico.mp hx).1
    exact ⟨ha,hb,cost_nn _⟩
  · intro s hs hf
    have hex : ∃ t ∈ middle n s, 0 < thirdFee n s t := by
      by_contra! hno
      exact hf.not_ge (sum_nonpos fun t ht =>
        mul_nonpos_of_nonneg_of_nonpos (wt_pos bottom_pos (edge_bottom n) ht).le (hno t ht))
    obtain ⟨t,ht,hpos⟩ := hex
    obtain ⟨ha,hba,_⟩ := middle_constraints hs ht
    obtain ⟨x,hx,hsa⟩ := xslot ((support hs ht hpos).1.le.trans hba) ha
    exact ⟨x,hx,hsa,by rw [one_mul]; exact second_le hn hs hx hsa⟩

end Compressed.Price.Box

open WangSieve
namespace Compressed

theorem rough_minus_skew :
    ∀ᶠ L : ℕ in atTop, Even L →
      3.4418 * base L ≤ weigh L (fun m => WuChen.Peel.I L m 0.21) -
        weigh L (Switch.skew L) :=
  Price.net_lower (Price.precise.mono fun _ hn => Price.Box.extra_le hn)

end Compressed

end

section

/-! Apply the three-way accounting identity to a function supported
at a single integer. We only need the support of the exceptional term. -/

noncomputable section
open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Peel (I)
open BB.WinCount (pool mem_pool pool_lt)
open scoped Classical
namespace Compressed.Finish
variable {N m p q r : ℕ} {A B : ℝ}

def window (N : ℕ) (A : ℝ) (m : ℕ) : Prop :=
  ∃ d ∈ Nat.divisors m, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ))/A

structure Range (N : ℕ) (B A : ℝ) : Prop where
  large : 8 ≤ N
  two : 2 ≤ B
  lower : B ≤ A
  sq : A ≤ B^2
  sq' : A^2 ≤ (N:ℝ)
  cube : A^3 ≤ 2*(N:ℝ)

lemma split_nonprime (h : Range N B A) (hm : m ∈ Icc N (2*N-2))
    (hf : ∀ r : ℕ, r.Prime → r ∣ m → B ≤ r)
    (h₀ : ¬ m.Prime) (hw : ¬window N A m) :
    ∃ q : ℕ, q.Prime ∧ (q:ℝ) < A ∧ ∃ r : ℕ, r.Prime ∧ m = q*r := by
  let _ := Classical.propDecidable
  have he := Conjectures.Goldbach.ExploreRoughGoldbachThreeWayAccountingIdentity
    N B A (fun d => if d=m then 1 else 0) h.large h.two h.lower h.sq h.sq' h.cube
  by_contra hno
  have hz : (∑ q ∈ (Icc 2 (2*N)).filter
      (fun q : ℕ => q.Prime ∧ B ≤ (q:ℝ) ∧ (q:ℝ) < A),
      ∑ r ∈ ((Icc 2 (2*N)).filter (fun r : ℕ => r.Prime ∧ (2*(N:ℝ))/A < r)).filter
        (fun r => N ≤ q*r ∧ q*r ≤ 2*N-2), if q*r=m then (1:ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro r hr
    obtain ⟨_,hq,_,ha⟩ := mem_filter.mp hq
    have hr' := (mem_filter.mp (mem_filter.mp hr).1).2.1
    exact ite_eq_right (fun e => hno ⟨q,hq,ha,r,hr',e.symm⟩)
  unfold window at hw
  dsimp only at he
  rw [hz] at he
  simp only [sum_ite_eq',mem_filter,hm,h₀,hw,true_and,and_false,ite_false] at he
  norm_num at he
  obtain ⟨q,hq,hd,hu⟩ := he
  exact hu.not_ge (hf q hq hd)

def small (N : ℕ) := (N:ℝ)^((21:ℝ)/100)
def large (N : ℕ) := (N:ℝ)^((23:ℝ)/100)

lemma parameters : ∀ᶠ N : ℕ in atTop, Range N (small N) (large N) := by
  have ht : ∀ᶠ N : ℕ in atTop, 2 ≤ small N :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 21/100)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [ht,eventually_ge_atTop 8] with N hb hn
  have h₁ : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hp := Nat.cast_nonneg (α:=ℝ) N
  refine ⟨hn,hb,?_,?_,?_,?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (21:ℝ)/100 ≤ 23/100)
  · unfold small large
    rw [← Real.rpow_natCast,← Real.rpow_mul hp]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  · unfold large
    rw [← Real.rpow_natCast,← Real.rpow_mul hp]
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)).trans_eq (Real.rpow_one _)
  · unfold large
    rw [← Real.rpow_natCast,← Real.rpow_mul hp]
    refine le_trans ((Real.rpow_le_rpow_of_exponent_le h₁ ?_).trans_eq (Real.rpow_one _)) ?_
    · norm_num
    · linarith

def pairs (N : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Icc N (2*N-2)).filter (fun m => m.Prime ∧ (2*N-m).Prime)

def composite (N : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Icc N (2*N-2)).filter (fun m =>
    (∀ r : ℕ, r.Prime → r ∣ m → small N ≤ (r:ℝ)) ∧
    ¬m.Prime ∧ window N (large N) m ∧ (2*N-m).Prime)

end Compressed.Finish

end
end

section

/-! Reflection and removal of the logarithmic weight. -/

noncomputable section
open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Peel (I)
open BB.WinCount (pool mem_pool pool_lt)
open scoped Classical
namespace Compressed.Finish
variable {N m p q r : ℕ} {A B : ℝ}

open Compressed.Switch (skew pool_coprime unsieved)

lemma small_le (N : ℕ) : small N ≤ ((2*N:ℕ):ℝ)^(0.21:ℝ) := by
  unfold small
  rw [show (21:ℝ)/100 = 0.21 by norm_num]
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (by omega : N ≤ 2*N)) (by norm_num)

lemma large_le (N : ℕ) : large N ≤ ((2*N:ℕ):ℝ)^(0.23:ℝ) := by
  unfold large
  rw [show (23:ℝ)/100 = 0.23 by norm_num]
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (by omega : N ≤ 2*N)) (by norm_num)

lemma keep_or_skew (h : Range N (small N) (large N)) (hp : p ∈ pool (2*N))
    (hm : m = 2*N-p) (hr : unsieved (((2*N:ℕ):ℝ)^(0.21:ℝ)) m) :
    m ∈ pairs N ∪ composite N ∨ skew (2*N) m = 1 := by
  obtain ⟨⟨_,hp₂⟩,hpr,_⟩ := mem_pool.mp hp
  have hpp := hpr.two_le
  have hmI : m ∈ Icc N (2*N-2) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hm' : (2*N-m).Prime := by rwa [show 2*N-m = p by omega]
  have hu (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : ((2*N:ℕ):ℝ)^(0.21:ℝ) < q :=
    lt_of_not_ge fun hle => hr q hq hle hd
  have hf (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : small N ≤ q :=
    (small_le N).trans (hu q hq hd).le
  by_cases h₀ : m.Prime
  · left
    apply mem_union_left
    simp only [pairs,mem_filter]
    exact ⟨hmI,h₀,hm'⟩
  by_cases hw : window N (large N) m
  · left
    apply mem_union_right
    simp only [composite,mem_filter]
    exact ⟨hmI,hf,h₀,hw,hm'⟩
  right
  obtain ⟨q,hq,ha,r,hr',he⟩ := split_nonprime h hmI hf h₀ hw
  have hd : q ∣ m := ⟨r,he⟩
  have hc : (2*N).Coprime m := hm.symm ▸ pool_coprime hp
  have hn : ¬q ∣ 2*N := hq.coprime_iff_not_dvd.mp (hc.of_dvd_right hd).symm
  have ho := hq.odd_of_ne_two (fun h₂ => hn (h₂.symm ▸ dvd_mul_right 2 N))
  have hb := band_mem.mpr ⟨hq,ho,hn,hu q hq hd,ha.le.trans (large_le N)⟩
  exact ite_eq_left ⟨q,hb,r,hr',he⟩

lemma keep_point (h : Range N (small N) (large N)) (hp : p ∈ pool (2*N)) :
    I (2*N) (2*N-p) 0.21 - skew (2*N) (2*N-p) ≤
      if 2*N-p ∈ pairs N ∪ composite N then 1 else 0 := by
  have hh := Switch.skew_nn (2*N) (2*N-p)
  unfold I sieveSetIndicator
  split
  · rename_i h₁
    have he : Even (2*N) := even_iff_two_dvd.mpr (dvd_mul_right 2 N)
    have hr := Switch.sieve_rough he (pool_coprime hp) h₁
    rcases keep_or_skew h hp rfl hr with hk|hk
    · rw [ite_eq_left hk]
      linarith
    · rw [hk,sub_self]
      split <;> norm_num
  · split <;> linarith

def good (N : ℕ) : Finset ℕ :=
  (pool (2*N)).filter fun p => 2*N-p ∈ pairs N ∪ composite N

lemma count_le (N : ℕ) :
    ((good N).card:ℝ) ≤ ((pairs N).card:ℝ) + ((composite N).card:ℝ) := by
  have hv : (good N).card ≤ (pairs N ∪ composite N).card := by
    refine card_le_card_of_injOn (fun p => 2*N-p) (fun p hp => (mem_filter.mp hp).2) ?_
    intro p hp q hq he
    have h₁ := pool_lt (mem_filter.mp hp).1
    have h₂ := pool_lt (mem_filter.mp hq).1
    change 2*N-p = 2*N-q at he
    omega
  exact_mod_cast hv.trans (card_union_le _ _)

lemma unweight (h : Range N (small N) (large N)) (hv : ratio (2*N) ≤ 2.00005) :
    weigh (2*N) (fun m => I (2*N) m 0.21) - weigh (2*N) (skew (2*N)) ≤
    2.00005 * Real.log ((2*N:ℕ):ℝ) * (((pairs N).card:ℝ) + ((composite N).card:ℝ)) := by
  let L := 2*N
  have hl := Real.log_natCast_nonneg L
  calc
    _ = weigh (2*N) (fun m => I (2*N) m 0.21 - skew (2*N) m) := by
      simp only [weigh,mul_sub,sum_sub_distrib]
    _ ≤ weigh L (fun m => if m ∈ pairs N ∪ composite N then 1 else 0) :=
      weigh_mono fun _ hp => keep_point h hp
    _ = ratio L * ∑ p ∈ good N, Real.log p := by
      simp only [weigh,good,L,sum_filter,mul_ite,mul_one,mul_zero]
    _ ≤ ratio L * ∑ _p ∈ good N, Real.log L := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (ratio_nn L)
      have hh := (mem_filter.mp hp).1
      apply Real.log_le_log
      · exact_mod_cast (mem_pool.mp hh).2.1.pos
      · exact_mod_cast (pool_lt hh).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm ((good N).card:ℝ),← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hv hl) (count_le N)
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hl)

end Compressed.Finish

end
end

section

/-! Comparison with the finite singular series in the statement.
We only need the upper comparison of the local divisor correction.
The Euler product is the one in the Wang sieve density lemma. -/

noncomputable section
open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Peel (I)
open BB.WinCount (pool mem_pool pool_lt)
open scoped Classical
namespace Compressed.Finish
variable {N m p q r : ℕ} {A B : ℝ}

open Dyadic2k.P3star (twinDefect twinFactor twinFactor_multipliable)
open scoped Topology
variable {L P : ℕ}

def cutoff (L : ℕ) := max 3 ⌊Real.log (L:ℝ)⌋₊

def twin (P : ℕ) : ℝ :=
  letI := Classical.propDecidable
  ∏ p ∈ (Icc 3 P).filter Nat.Prime, (1-1/(((p:ℝ)-1)^2))

def localFactor (L P : ℕ) : ℝ :=
  letI := Classical.propDecidable
  ∏ p ∈ (Icc 3 P).filter (fun p => Nat.Prime p ∧ p ∣ L), ((p:ℝ)-1)/((p:ℝ)-2)

def truncated (L : ℕ) : ℝ :=
  2 * twin (cutoff L) * localFactor L (cutoff L)

lemma twin_range (P : ℕ) : twin P = ∏ p ∈ range (P+1), twinFactor p := by
  let _ := Classical.propDecidable
  have hs : (Icc 3 P).filter Nat.Prime =
      (range (P+1)).filter (fun p => p.Prime ∧ 2 < p) := by
    ext p
    simp only [mem_filter,mem_Icc,mem_range]
    constructor
    · rintro ⟨⟨ha,hb⟩,hp⟩
      exact ⟨Nat.lt_succ_of_le hb,hp,ha⟩
    · rintro ⟨ha,hp,hb⟩
      exact ⟨⟨hb,Nat.le_of_lt_succ ha⟩,hp⟩
  change (∏ p ∈ (Icc 3 P).filter Nat.Prime, (1-1/(((p:ℝ)-1)^2))) = _
  rw [hs,prod_filter]
  refine prod_congr rfl fun p _ => ?_
  by_cases h : p.Prime ∧ 2 < p <;> simp [twinFactor,twinDefect,h]

lemma twin_tendsto : Tendsto (fun L => twin (cutoff L)) atTop (𝓝 universal) := by
  have hc : Tendsto cutoff atTop atTop := by
    apply tendsto_atTop_mono (fun L : ℕ => le_max_right 3 ⌊Real.log (L:ℝ)⌋₊)
    exact tendsto_nat_floor_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hr : Tendsto (fun n : ℕ => range (n+1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h => range_mono (Nat.succ_le_succ h)) (fun p => ⟨p,mem_range.mpr (by omega)⟩)
  simp only [twin_range]
  exact twinFactor_multipliable.hasProd.comp (hr.comp hc)

lemma local_le (h : 0 < L) (P : ℕ) :
    0 ≤ localFactor L P ∧ localFactor L P ≤ divisorFactor L := by
  have h₁ (p : ℕ) (hp : 2 < p) : 1 ≤ ((p:ℝ)-1)/((p:ℝ)-2) := by
    have hi : (2:ℝ) < p := by exact_mod_cast hp
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold localFactor divisorFactor
  have ha (p) (hp : p ∈ (Icc 3 P).filter
      (fun p => Nat.Prime p ∧ p ∣ L)) : 2 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hz (p) (hp : p ∈ (Icc 3 P).filter
      (fun p => Nat.Prime p ∧ p ∣ L)) := zero_le_one.trans (h₁ p (ha p hp))
  constructor
  · refine prod_nonneg fun p hp => ?_
    simp only [mem_filter] at hp
    exact hz p (mem_filter.mpr hp)
  · apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      simp only [mem_filter,mem_Icc] at hp
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.2.1,hp.2.2,h.ne'⟩,hp.1.1⟩
    · intro p hp
      simp only [mem_filter] at hp
      exact hz p (mem_filter.mpr hp)
    · intro p hp _
      exact h₁ p (mem_filter.mp hp).2

lemma truncated_le :
    ∀ᶠ L : ℕ in atTop, truncated L ≤ 2*1.0001*sing L := by
  have h : universal < 1.0001*universal := by linarith only [universal_half]
  filter_upwards [twin_tendsto.eventually (gt_mem_nhds h),eventually_gt_atTop 0] with L ht hL
  have hu : twin (cutoff L) ≤ 1.0001*universal := le_of_lt ht
  obtain ⟨h₀,h₁⟩ := local_le hL (cutoff L)
  unfold truncated sing
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    h₁ h₀ (by linarith only [universal_half])).trans_eq (by ring)

end Compressed.Finish

end
end

section

/-! The factor of two in the truncated series matches the use of
the full interval length in the normalization of the weighted estimate. -/

noncomputable section
open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Peel (I)
open BB.WinCount (pool mem_pool pool_lt)
open scoped Classical
namespace Compressed.Finish
variable {N m p q r : ℕ} {A B : ℝ}

lemma doubled : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
  tendsto_atTop_mono (fun N : ℕ => (by omega : N ≤ 2*N)) tendsto_id

lemma log_doubled :
    ∀ᶠ N : ℕ in atTop, Real.log ((2*N:ℕ):ℝ) ≤ 1.0001*Real.log N := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (10000 * Real.log 2),eventually_gt_atTop 0]
    with N h hn
  change 10000*Real.log 2 ≤ Real.log (N:ℝ) at h
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  linarith

lemma convert_scale {s t x y z : ℝ} (hs : 0 < s) (ht : t ≤ 2*1.0001*s)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hl : z ≤ 1.0001*y) :
    2.00005*z*(1.72*t*x/y^2) ≤ 3.4418*(s*(2*x)/z) := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) hz]
  calc
    2.00005*z*(1.72*t*x)*z = 2.00005*1.72*x*z^2*t := by ring
    _ ≤ 2.00005*1.72*x*z^2*(2*1.0001*s) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ 2.00005*1.72*x*(1.0001*y)^2*(2*1.0001*s) := by gcongr
    _ ≤ 3.4418*(s*(2*x))*y^2 := by
      have hc : (2.00005:ℝ)*1.72*1.0001^3 ≤ 3.4418 := by norm_num
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ s*(2*x)))
          (by positivity : 0 ≤ y^2))

lemma scale :
    ∀ᶠ N : ℕ in atTop,
      2.00005 * Real.log ((2*N:ℕ):ℝ) *
        (1.72*truncated (2*N)*(N:ℝ)/(Real.log (N:ℝ))^2) ≤ 3.4418*base (2*N) := by
  filter_upwards [doubled.eventually truncated_le,log_doubled,eventually_gt_atTop 1]
    with N hs hl hn
  have ha : 0 < sing (2*N) := by linarith only [sing_half (2*N)]
  have hb : 1 < (N:ℝ) := by exact_mod_cast hn
  have hc : 1 < ((2*N:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < 2*N)
  have h := convert_scale ha hs (zero_lt_one.trans hb) (Real.log_pos hb) (Real.log_pos hc) hl
  simpa only [base,Nat.cast_mul,Nat.cast_ofNat] using h

end Compressed.Finish

end
end

/-! The unconditional union bound and the deduction from the
assumed estimate on composite integers in the central window. -/

noncomputable section
open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Peel (I)
open BB.WinCount (pool mem_pool pool_lt)
open scoped Classical
namespace Compressed.Finish
variable {N m p q r : ℕ} {A B : ℝ}

theorem joint :
    ∀ᶠ N : ℕ in atTop,
      1.72 * truncated (2*N) * (N:ℝ) / (Real.log (N:ℝ))^2 ≤
        ((pairs N).card:ℝ) + ((composite N).card:ℝ) := by
  filter_upwards [parameters,scale,doubled.eventually rough_minus_skew,
    doubled.eventually ratio_bounds] with N hN hs hl hr
  have he : Even (2*N) := even_iff_two_dvd.mpr (dvd_mul_right 2 N)
  have hh : 1 < ((2*N:ℕ):ℝ) := by exact_mod_cast (by have := hN.large; omega : 1 < 2*N)
  have hp := mul_pos (by norm_num : (0:ℝ) < 2.00005) (Real.log_pos hh)
  exact le_of_mul_le_mul_left (hs.trans ((hl he).trans (unweight hN hr.2.1))) hp

theorem conclude (N₁ : ℕ) (h₁ : 16 ≤ N₁)
    (h : ∀ N : ℕ, N₁ ≤ N → ((composite N).card:ℝ) ≤
      ((17:ℝ)/10) * truncated (2*N) * (N:ℝ) / (Real.log (N:ℝ))^2) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ((1:ℝ)/50) * truncated (2*N) * (N:ℝ) / (Real.log (N:ℝ))^2 ≤
        ((pairs N).card:ℝ) := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp joint
  refine ⟨max N₁ d,h₁.trans (le_max_left _ _),?_⟩
  intro N hN
  obtain ⟨ha,hb⟩ := max_le_iff.mp hN
  have htotal := hd N hb
  have hupper := h N ha
  refine le_trans (le_of_eq ?_) (sub_le_iff_le_add.mpr
    (htotal.trans (add_le_add_right hupper _)))
  ring

end Compressed.Finish

end

theorem Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction : (letI := Classical.propDecidable;
∀ (N₁ : ℕ), 16 ≤ N₁ →
  (∀ (N : ℕ), N₁ ≤ N →
    let B : ℝ := (N : ℝ) ^ ((21 : ℝ) / 100);
    let A : ℝ := (N : ℝ) ^ ((23 : ℝ) / 100);
    let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
    let sing : ℝ :=
      2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)));
    let T_II : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter (fun n : ℕ =>
      (∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ)) ∧
      ¬ Nat.Prime n ∧
      (∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ)) / A) ∧
      Nat.Prime (2 * N - n));
    (T_II.card : ℝ) ≤ ((17 : ℝ) / 10) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N →
      let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      ((1 : ℝ) / 50) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
        (((Finset.Icc N (2 * N - 2)).filter
          (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (2 * N - p))).card : ℝ)) := by
  exact Compressed.Finish.conclude
