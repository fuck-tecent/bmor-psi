import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedRows
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedErrors
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedExpansion.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The stationary and nonstationary terms of the second moment

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure,
Parts 011, 012 and 018 (Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus


theorem artin_row_cancel (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :
    artinRight H N R A ell w - artinRight5 H N R A ell w =
      r4Right H N R A ell w - r5Right H N R A ell w := by
  unfold artinRight artinRight5 r4Right r5Right artinInner artinInner5 r4Inner r5Inner
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split_ifs <;> try rfl
  have hx (x y d : ℕ) : (if x ≡ y [MOD d] then (1:ℂ) else 0) =
      (if x % d = y % d then 1 else 0) := by
    split_ifs <;> first | rfl | contradiction
  simp only [← mul_sub, r5Kernel, ablDispersionRowDiscrepancy, hx, sub_sub_sub_cancel_left]

theorem artin_split (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    artinVariance H M N Q D R A ell ≤
      2*artinVariance5 H M N Q D R A ell + 2*r5VarianceError H M N Q D R A ell := by
  unfold artinVariance artinVariance5 r5VarianceError
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (artin_outer_sub H M N Q D) (fun i _ _ => sq_nonneg _))
    (by norm_num)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← artin_row_cancel]
  let x := artinRight H N R A ell w
  let y := artinRight5 H N R A ell w
  have h : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    calc
      _ = ‖y+(x-y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg x) h 2).trans (by nlinarith [sq_nonneg (‖y‖-‖x-y‖)])

def artinZeroMain (H N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  HBFixedSieve.r5Sum H N Q D fun q d e =>
    (r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell a q d e)).re / ((q:ℝ)*d)

theorem artin_zero_main_le (H N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    artinZeroMain H N Q D R ell a ≤ artinZeroSum H N Q D R ell a := by
  unfold artinZeroMain artinZeroSum HBFixedSieve.r5Sum
  refine sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun e he => ?_
  have hq₀ := (mem_filter.mp (mem_filter.mp hq).1).2.1.pos
  have hd₀ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.1.pos
  obtain ⟨he,hc⟩ := mem_filter.mp he
  exact div_le_div_of_nonneg_right
    (r4_zero_pair_le (Nat.mul_pos hq₀ hd₀) (r4_aux_pos he) hc _ _) (by positivity)

def artinSmoothBlock (H M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  ∑ m ∈ r5MS M, r5Weight M m * ∑ u ∈ range e, ‖artinInner5 H N R A ell e u m q d‖^2

def artinSmooth (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  HBFixedSieve.r5Sum H N Q D (fun q d e => artinSmoothBlock H M N R q d e A ell)

theorem artin_smooth (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    artinVariance5 H M N Q D R A ell ≤ artinSmooth H M N Q D R A ell := by
  simp only [artinVariance5,artinOuter,sum_product,sum_sigma,artinRight5,artinSmooth,HBFixedSieve.r5Sum,sum_filter]
  simp_rw [sum_comm (s := r4MS M) (t := artinBand Q),sum_comm (s := r4MS M) (t := artinDs H D),
    sum_comm (s := range _) (t := artinBand Q),sum_comm (s := range _) (t := artinDs H D)]
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
  split
  · rw [sum_comm]
    have hs : r4MS M ⊆ r5MS M := fun m hm => by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := fun m => r5Weight M m *
      ∑ u ∈ range e, ‖artinInner5 H N R A ell e u m q d‖^2)
      (fun m _ _ => mul_nonneg (r5_weight_nonneg M m) (sum_nonneg fun _ _ => sq_nonneg _)))
    exact le_of_eq (sum_congr rfl fun m hm => by rw [r5_weight_one hm,one_mul])
  · rename_i hn
    have h (r : ℕ) : ¬(q*d*r).Coprime e := fun hc => hn (Nat.coprime_mul_iff_left.mp hc).1
    simp [artinInner5,h]

def artinRemainder (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  artinSmooth H M N Q D R A ell -
    r5Integral * M * artinZeroMain H N Q D R ell (fun n => (A n:ℂ))

theorem artin_inner_coords (H N R q d m e u : ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    artinInner5 H N R A ell e u m q d =
      ∑ x ∈ r4ZeroCoords H N R q d e,
        if x.1 % e=u then r4ZeroTerm ell (fun n => (A n:ℂ)) d x *
          (r5S 1 (q*d) m x - r5P (q*d) m) else 0 := by
  unfold artinInner5 r4ZeroCoords
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r hr => ?_
  have hh : Nat.Coprime 1 (q*d*r) := Nat.coprime_one_left _
  simp only [r5_single (r4_zero_r_range hr).1 hh,r4ZeroTerm]
  split_ifs <;> first | rfl | tauto

theorem artin_gram (H M N R q d e : ℕ) (he : 0 < e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (artinSmoothBlock H M N R q d e A ell:ℂ) =
    r5Pairs H N R q d e A ell (r5Gram 1 M (q*d)) := by
  unfold artinSmoothBlock
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,artin_inner_coords H N R q d _ e _]
  unfold r5Pairs r5Gram
  simp_rw [r5_range_square (r4ZeroCoords H N R q d e) e he (fun x => x.1)]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x.1 % e=y.1 % e
  · simp only [h,ite_true,star_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  · simp [h]

theorem artin_expand_block (k M N R q d e : ℕ) (hq : Odd q) (hd : Odd d) (he : 0 < e)
    (hc : (q*d).Coprime e) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    let H := (2:ℕ)^k
    let F := r5Pairs H N R q d e A ell
    artinSmoothBlock H M N R q d e A ell - r5Integral * M *
      ((r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (A n:ℂ)) q d e)).re /
        ((q:ℝ)*d)) =
    (F (r5GoodJJ 1 M (q*d))).re + (F (r5BadJJ 1 M (q*d))).re +
      2 * (F (fun x _ => r5Mixed 1 M (q*d) x)).re +
      (F (fun _ _ => (r5PPerr M (q*d):ℂ))).re := by
  let H := (2:ℕ)^k
  let F := r5Pairs H N R q d e A ell
  let G := r5Mixed 1 M (q*d)
  have hEq : F (r5Gram 1 M (q*d)) - F (r5Mean M (q*d)) =
      F (r5GoodJJ 1 M (q*d)) + F (r5BadJJ 1 M (q*d)) +
      F (fun x _ => G x) + star (F (fun x _ => G x)) +
      F (fun _ _ => (r5PPerr M (q*d):ℂ)) := by
    dsimp only [F,G]
    rw [r5_pairs_sub,← r5_pairs_adj]
    simp only [r5_identity (Nat.mul_pos hq.pos hd.pos),r5_pairs_add]
  unfold F at hEq
  rw [← artin_gram H M N R q d e he A ell,← r5_mean H M N R q d e hc] at hEq
  have ha := congrArg Complex.re hEq
  rw [← Complex.ofReal_natCast M,← Complex.ofReal_natCast q,← Complex.ofReal_natCast d,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at ha
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re] at ha
  dsimp only [G,H] at ha
  dsimp only [F,G]
  linarith only [ha]

theorem artin_expansion (k M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    let H := (2:ℕ)^k
    artinRemainder H M N Q D R A ell =
      HBFixedSieve.r5GoodCost H M N Q D R A ell + artinBadCost H M N Q D R A ell +
      2 * artinMixedCost H M N Q D R A ell + artinPPcost H M N Q D R A ell := by
  simp only [artinRemainder,artinSmooth,HBFixedSieve.r5GoodCost,artinBadCost,artinMixedCost,artinPPcost,
    artinZeroMain,HBFixedSieve.r5Sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq => sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  exact artin_expand_block k M N R q d e (mem_filter.mp (mem_filter.mp hq).1).2.1
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.1 (r4_aux_pos (mem_filter.mp he).1)
    (mem_filter.mp he).2 A ell

theorem artin_bound_of_four (hj : FixedBound HBFixedSieve.r5GoodCost) (hb : FixedBound artinBadCost)
    (hm : FixedBound artinMixedCost) (hp : FixedBound artinPPcost) : FixedBound artinRemainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro M N B A hw Q D R hs hr ell he
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [artin_expansion]
  linarith only [h₁ M N B A hw Q D R hs hr ell he,h₂ M N B A hw Q D R hs hr ell he,
    h₃ M N B A hw Q D R hs hr ell he,h₄ M N B A hw Q D R hs hr ell he,ht']

end HBFixedSieve
