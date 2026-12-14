import Conjectures.Goldbach.RefinedChenCount17693.WangBaseExpansion
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseExceptions
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseTermination
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseSieve
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseDensity

/- SPDX-License-Identifier: Apache-2.0
Adapted by Tazocin from nnzphy, Goldbach-Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/acd786e73c02e7cfeba4e7cda998230a839c7413/lean/Conjectures/Goldbach/PortWangSieveS1BaseCountLowerPremise/Repair.lean
Use the compatible Suzuki lemmas alongside the required Chen G3 proof.
-/


section

noncomputable section
namespace WangS1.Split
open Finset Goldbach.Dyadic2k.HighModulus

def FlexExpansion (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor J k ν (α i) (β i) ∧ (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i))) ∧
    ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem FlexExpansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor J k ν (α i) (β i) ∧ (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i)))
    (he : ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    FlexExpansion k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,β ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r
  exact (he r).trans (e.sum_comp (fun i => b i * divisorConvolution (α i) (β i) r)).symm

theorem FlexExpansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, FlexExpansion k J ν (a i) (d i)) :
    FlexExpansion k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A B hb hf he using h
  apply FlexExpansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r

theorem FlexExpansion.transfer (h : FlexExpansion k J ν c C) (hle : C ≤ C')
    (he : ∀ n, c' n = c n) : FlexExpansion k J ν c' C' := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  exact ⟨N,b,A,B,hb.trans hle,hf,fun n => (he n).trans (heq n)⟩

theorem FlexExpansion.scale (h : FlexExpansion k J ν c C) (s : ℝ) (hs : |s| = 1) :
    FlexExpansion k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,B,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r
  simp only [heq,mul_sum,mul_assoc]

theorem Expansion.flex (h : Expansion k J ν c C) : FlexExpansion k J ν c C := by
  obtain ⟨N,b,A,B,hb,hf,he⟩ := h
  exact ⟨N,b,A,B,hb,fun i => ⟨(hf i).1,Or.inl (hf i).2⟩,he⟩

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {J M k : ℕ} {x y ν : ℝ} {f g s : ArithmeticFunction ℂ}

def sign2 (v : Bool × Bool) (z : ℂ) := signed (v.1,v.2,false) z

theorem real_pair (z a b : ℂ) :
    (z*(a*b)).re = ∑ v : Bool × Bool, sign2 v z * (comp v.1 a * comp v.2 b) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sign2,signed,unit,comp,
    ite_true,Bool.false_eq_true,ite_false,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

theorem size_fifth {q r : ℕ} (hq : (q : ℝ) ≤ (2^k:ℝ)^x) (hr : (r:ℝ) ≤ (2^k:ℝ)^y)
    (he : x + 5*y ≤ 19998/10000 - 5*ν/2) :
    (q:ℝ) * (r:ℝ)^5 ≤ ((2^k:ℕ):ℝ)^(19998/10000 - 5*ν/2) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) he)
  rw [Real.rpow_add (by positivity),mul_comm 5,Real.rpow_mul (by positivity),
    show (5 : ℝ) = ↑(5:ℕ) by norm_num, Real.rpow_natCast]
  exact mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)

theorem pair_packet (hf : Bounded J f) (hg : Bounded J g)
    (hl : Length k x f) (hr : Length k y g) (hr' : Rough k g)
    (hx : x ≤ hbSplit ν) (hy : y ≤ span ν)
    (hn : 4399/10000 ≤ ν) (he : x+5*y ≤ 19998/10000 - 5*ν/2) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z*(f*g) n).re) (8*‖z‖) := by
  refine FlexExpansion.mk (fun v : Bool × Bool => sign2 v z)
    (fun v => coord v.1 f) (fun v => coord v.2 g) ?_ ?_ ?_
  · refine (sum_le_sum (fun i _ => signed_le (i.1,i.2,false) z)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  · intro v
    refine ⟨⟨fun n => ⟨coord_le _ hf n,coord_le _ hg n⟩,?_⟩,Or.inr ?_⟩
    · intro n
      constructor
      · intro h
        by_contra h'
        exact h.not_ge (Nat.le_floor (by simpa using hl.mono hx n (coord_zero v.1 h')))
      intro h
      by_contra h'
      exact h.not_ge (Nat.le_floor (by simpa using hr.mono hy n (coord_zero v.2 h')))
    exact ⟨hn,fun n h => hr' n (coord_zero _ h),fun q r hq hrr =>
      size_fifth (hl q (coord_zero _ hq)) (hr r (coord_zero _ hrr)) he⟩
  intro n
  rw [convolution_apply,mul_sum,Complex.re_sum]
  simp only [divisorConvolution,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => real_pair _ _ _)

theorem flex_packet {ι : Type*} {v : ι → ℝ} {a : ι → ArithmeticFunction ℂ} {xs : List ι}
    (ha : Rows k v a) (hs : Bounded 0 s) (hl : Length k (1/100000) s)
    (hp : Flexible v ν xs) (hJ : xs.length+1+(xs.length+1)+1 ≤ J) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z * (s * (xs.map a).prod) n).re) (8*‖z‖) := by
  rcases hp with hp | ⟨hn,l,r,hperm,hx,hy,he⟩
  · obtain ⟨f,g,h,ht,hh⟩ := prepare_list ha hs hl hp
    rw [← hh]
    exact (packet ht hJ z).flex
  have hlen : xs.length = l.length + r.length := by simpa using hperm.length_eq
  have hmul : s * (xs.map a).prod = (s * (l.map a).prod) * (r.map a).prod := by
    rw [(hperm.map a).prod_eq,List.map_append,List.prod_append,mul_assoc]
  have hf : Bounded (0+l.length+1) (s * (l.map a).prod) :=
    convolution_norm_le_divisors_pow hs (ha.bound_list l)
  rw [hmul]
  exact pair_packet (hf.mono (by omega)) ((ha.bound_list r).mono (by omega))
    (hl.mul (ha.length_list l)) (ha.length_list r) (ha.rough_list r)
    (by unfold left at hx; linarith) hy hn (by linarith) z

end WangS1.Split

end
end

section

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k J r t : ℕ} {i : Fin 4} {ν : ℝ} {s : ArithmeticFunction ℂ}
  {v : Fin r → ℝ} {u : Fin t → ℝ}
  {g : Fin r → ArithmeticFunction ℂ} {h : Fin t → ArithmeticFunction ℂ}

theorem joined_packet (hg : Rows k v g) (hh : Rows k u h)
    (hv : Head v (List.finRange r) i) (hu : Room u (tailBudget i) (List.finRange t))
    (hs : Bounded 0 s) (hl : Length k (1/100000) s)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hJ : r+t+1+(r+t+1)+1 ≤ J) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z * (s * ((∏ a, g a) * ∏ b, h b)) n).re) (8*‖z‖) := by
  let xs := (List.finRange r).map (Sum.inl : Fin r → Fin r ⊕ Fin t)
  let ys := (List.finRange t).map (Sum.inr : Fin t → Fin r ⊕ Fin t)
  let V := Sum.elim v u
  let G := Sum.elim g h
  have hG : Rows k V G := by
    constructor
    · rintro (a|b)
      · exact hg.bounded a
      exact hh.bounded b
    · rintro (a|b)
      · exact hg.size a
      exact hh.size b
    rintro (a|b)
    · exact hg.rough a
    exact hh.rough b
  have hx : Head V xs i := hv.map rfl
  have hy : Room V (tailBudget i) ys := hu.map rfl
  have hpack := repair_pack hx hy hν hν'
  have hw := flex_packet hG hs hl hpack (J := J) (by simpa [xs,ys]) z
  have he : ((xs++ys).map G).prod = (∏ a, g a) * ∏ b, h b := by
    simp only [xs,ys,List.map_append,List.prod_append,List.map_map,Fin.prod_univ_def]
    rfl
  rwa [he] at hw

def combine (s : ArithmeticFunction ℂ) (a b : ℕ → ℂ) (n : ℕ) :=
  (∑ d ∈ n.divisors, s d * ∑ e ∈ (n/d).divisors, a e * b (n/d/e)).re

theorem combine_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ℕ → ℂ}
    {w : ι → ℂ} {z : κ → ℂ} {f : ι → ArithmeticFunction ℂ} {g : κ → ArithmeticFunction ℂ}
    (ha : ∀ d, a d = ∑ j, w j * f j d) (hb : ∀ d, b d = ∑ j, z j * g j d) (n : ℕ) :
    combine s a b n =
      ∑ c : ι × κ, (w c.1 * z c.2 * (s * (f c.1 * g c.2)) n).re := by
  have hh (d m : ℕ) : a d * b m =
      ∑ c : ι × κ, w c.1 * z c.2 * (f c.1 d * g c.2 m) := by
    rw [ha,hb,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [combine,← Complex.re_sum]
  apply congrArg Complex.re
  symm
  simp_rw [convolution_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [hh,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem combine_series {a b : ℕ → ℂ}
    (ha : Series k r (fun v => Head v (List.finRange r) i) a)
    (hb : Series k t (fun u => Room u (tailBudget i) (List.finRange t)) b)
    (hs : Bounded 0 s) (hl : Length k (1/100000) s)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hJ : r+t+1+(r+t+1)+1 ≤ J) :
    FlexExpansion k J ν (combine s a b)
      (8 * rosserExpansionCost (2^k) r * rosserExpansionCost (2^k) t) := by
  obtain ⟨ι,hι,w,v,g,hw,hg,he⟩ := ha
  obtain ⟨κ,hκ,z,u,h,hz,hh,hd⟩ := hb
  have hp (c : ι × κ) := joined_packet (hg c.1).1 (hh c.2).1 (hg c.1).2 (hh c.2).2
    hs hl hν hν' hJ (w c.1 * z c.2)
  apply (FlexExpansion.sum _ _ hp).transfer
  · rw [Fintype.sum_prod_type,mul_assoc]
    simp_rw [norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw hz (by positivity) (expansion_nonneg k r))
      (by norm_num)
  exact combine_sum (f := fun j => ∏ b, g j b) (g := fun l => ∏ b, h l b) he hd

end WangS1.Split

end
end

section

/-! The exceptional prefixes are constant on a dyadic bin of ordered tuples,
including the tests involving the two smallest entries. -/
noncomputable section
namespace WangS1.Split
open Finset WangSieve Dyadic2k.RI
open scoped Classical

namespace MarkBox
variable {k r n : ℕ} {x y : Fin r → ℕ} {i : Fin 4}
  (hx : StrictAnti x) (hy : StrictAnti y)
  (he : (fun j => bin k (x j)) = (fun j => bin k (y j)))

include hx hy he in
theorem same_even (hn : n+1 < r) (h : evenCut k (topSet x (n+2))) :
    evenCut k (topSet y (n+2)) := by
  obtain ⟨p,q,hpq,hcut⟩ := h
  obtain ⟨rfl,rfl⟩ := finalPair_unique (top_pair (i := n) hx hn) hpq
  refine ⟨_,_,top_pair (i := n) hy hn,?_⟩
  rw [top_erase hx hn,top_sum hx hn.le,he] at hcut
  rw [top_erase hy hn,top_sum hy hn.le]
  have hv : bin k (x ⟨n,by omega⟩) = bin k (y ⟨n,by omega⟩) := congrFun he _
  rwa [hv] at hcut

include hx hy he in
theorem same_nine (hn : n+1 < r) (h : rightNine k (topSet x (n+2))) :
    rightNine k (topSet y (n+2)) := by
  obtain ⟨p,q,hpq,hrest⟩ := h
  obtain ⟨rfl,rfl⟩ := finalPair_unique (top_pair (i := n) hx hn) hpq
  refine ⟨_,_,top_pair (i := n) hy hn,?_⟩
  have hi : n < r := by omega
  rw [top_erase hx hn,top_erase hx hi,top_sum hx hn.le,
    forall_top (x := x) (k := k) (P := rightBand (29/1000)) hi.le,he] at hrest
  rw [top_erase hy hn,top_erase hy hi,top_sum hy hn.le,
    forall_top (x := y) (k := k) (P := rightBand (29/1000)) hi.le]
  have h₁ : bin k (x ⟨n,hi⟩) = bin k (y ⟨n,hi⟩) := congrFun he _
  have h₂ : bin k (x ⟨n+1,hn⟩) = bin k (y ⟨n+1,hn⟩) := congrFun he _
  rwa [h₁,h₂] at hrest

include he in
theorem same_all {f : ℝ → Prop} (h : ∀ p ∈ topSet x n, f (bin k p)) :
    ∀ p ∈ topSet y n, f (bin k p) := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_top.mp hp
  have hv : bin k (x j) = bin k (y j) := congrFun he j
  rw [← hv]
  exact h _ (mem_top.mpr ⟨j,hj,rfl⟩)

include hx hy he in
theorem same_big (hn : n ≤ r) (h : largeSeven k (topSet x n)) :
    largeSeven k (topSet y n) := by
  unfold largeSeven at h ⊢
  rw [top_sum hx hn,he] at h
  rw [top_sum hy hn]
  exact same_all he (f := fun v => 5815/100000 ≤ v ∧ 9994/10000 ≤
    2 * acc (fun j => bin k (y j)) (List.finRange r) n + v) h

include hx hy he in
theorem same_bad_top (hn : n+1 < r)
    (hc : ∀ j, (y j : ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) (h : bad k i (topSet x (n+2))) :
    bad k i (topSet y (n+2)) := by
  obtain ⟨hs,_,hv,hb⟩ := h
  refine ⟨(top_card hy hn).trans ((top_card hx hn).symm.trans hs),?_,same_even hx hy he hn hv,?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_top.mp hp
    exact hc _
  fin_cases i
  · exact same_big hx hy he hn hb
  · exact same_all he (f := leftBand) hb
  · exact same_nine hx hy he hn hb
  · exact same_all he (f := rightBand (27/1000)) hb

theorem tuple_top (x : Fin r → ℕ) : tuplePrimes x = topSet x r := by
  have h : initial r r = univ := by ext j; simp [mem_initial]
  rw [tuplePrimes,topSet,h]

include hx hy he in
theorem same_bad (hc : ∀ j, (y j : ℝ) ≤ (2^k:ℝ)^(9/100:ℝ))
    (h : bad k i (tuplePrimes x)) : bad k i (tuplePrimes y) := by
  rw [tuple_top] at h ⊢
  have hr : r = badDepth i := (top_card hx le_rfl).symm.trans h.1
  have h2 : 2 ≤ r := by rw [hr];fin_cases i <;> decide
  have hn : r-2+1 < r := by omega
  have hi (z : Fin r → ℕ) : topSet z r = topSet z (r-2+2) := by rw [Nat.sub_add_cancel h2]
  rw [hi] at h ⊢
  exact same_bad_top hx hy he hn hc h

end MarkBox
end WangS1.Split

end
end

section

/-! Fourier box indicator for each of the four exceptional prime products.
The loose Rosser cutoff at 2^k is automatic on these products. -/
noncomputable section
namespace WangS1.Split
open Finset WangSieve Dyadic2k.RI
open scoped Classical

variable {k : ℕ} {P : Finset ℕ} {i : Fin 4}

def chosen (k : ℕ) (P : Finset ℕ) (i : Fin 4) : Finset (Fin (badDepth i) → ℕ) :=
  (boxProfiles P (2^k) (badDepth i) (2^k) false).filter fun j =>
    ∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k i (tuplePrimes x)

theorem chosen_sub : chosen k P i ⊆ boxProfiles P (2^k) (badDepth i) (2^k) false :=
  filter_subset _ _

theorem chosen_mem : ∀ j ∈ chosen k P i,
    ∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k i (tuplePrimes x) :=
  fun _ hj => (mem_filter.mp hj).2

namespace MarkBox
theorem level_lt {s : Finset ℕ} {a : ℕ} (hk : 0 < k) (hb : bad k i s)
    (ha : (a:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) : s.prod id * a^2 < 2^k := by
  let H : ℝ := ((2^k:ℕ):ℝ)
  have hH : 1 < H := by
    unfold H
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
  have hs : ((s.prod id:ℕ):ℝ) ≤ H^markExp i :=
    (Nat.cast_le.mpr (bad_prod_le hk hb)).trans (Nat.floor_le (by positivity))
  have ha' : (a:ℝ) ≤ H^(9/100:ℝ) := by simpa [H] using ha
  have hex : markExp i + 9/100 * (2:ℕ) < (1:ℝ) := by fin_cases i <;> norm_num [markExp]
  have h : ((s.prod id:ℕ):ℝ) * (a:ℝ)^2 < H := by
    refine lt_of_le_of_lt (mul_le_mul hs (pow_le_pow_left₀ (Nat.cast_nonneg _) ha' 2)
      (by positivity) (by positivity)) ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
    exact (Real.rpow_lt_rpow_of_exponent_lt hH hex).trans_eq (Real.rpow_one _)
  unfold H at h
  exact_mod_cast h

theorem permitted {d : ℕ} (hk : 0 < k) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hm : marked (bad k) i P d ≠ 0) :
    rosserPermitted P (2^k) false d ∧ d.primeFactors.card = badDepth i := by
  obtain ⟨s,hs,rfl⟩ := marked_support hm
  obtain ⟨hsub,hb⟩ := mem_badSets.mp hs
  have hp (p : ℕ) (hp : p ∈ s) := (hP _ (hsub hp)).1
  have hpf := primeSet_factors hp
  have hpos := primeSet_prod_pos hp
  have ha : ((1:ℕ):ℝ) ≤ (2^k:ℝ)^(9/100:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  refine ⟨⟨(marked_nonzero hP hm).1,by simpa using level_lt hk hb ha,?_⟩,by rw [hpf]; exact hb.1⟩
  change LowerRosserAdmissibleSet (2^k) (s.prod id).primeFactors
  rw [hpf]
  intro p hp' _
  have hd : (s.filter fun q => p ≤ q).prod id ∣ s.prod id :=
    prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hd)) (level_lt hk hb (hb.2.1 p hp'))

theorem flag {r d : ℕ} {j : Fin r → ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hcap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ))
    (hn : rosserBoxCount P j (2^k) false d ≠ 0) :
    (∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k i (tuplePrimes x)) ↔
      marked (bad k) i P d ≠ 0 := by
  unfold rosserBoxCount at hn
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have ht : tupleRosserCut (2^k) false x ∧ (∏ a,x a) = d := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hm (a : Fin r) : x a ∈ P := (mem_filter.mp (Fintype.mem_piFinset.mp hx a)).1
  have hsub : tuplePrimes x ⊆ P := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact hm _
  have he : d = (tuplePrimes x).prod id := by
    rw [← ht.2,tuplePrimes,prod_image ht.1.1.injective.injOn]
    rfl
  rw [he,marked_prod (fun p hp => (hP p hp).1) hsub]
  constructor
  · rintro ⟨y,hy,hay,hb⟩
    have heq := (weight_eq (k := k) hy).trans (weight_eq (k := k) hx).symm
    have hb' := same_bad hay ht.1.1 heq (fun a => hcap _ (hm a)) hb
    rw [ite_eq_left hb']
    exact one_ne_zero
  · intro hne
    exact ⟨x,hx,ht.1.1,Classical.byContradiction fun hn => hne (ite_eq_right hn)⟩

end MarkBox

theorem chosen_eq (hk : 0 < k) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hcap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) (d : ℕ) :
    marked (bad k) i P d =
      (∑ j ∈ chosen k P i, rosserBoxCount P j (2^k) false d).re := by
  have hcap' (p : ℕ) (hp : p ∈ P) : p ≤ 2^k := by
    have h := (hcap p hp).trans ((Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num : (9/100:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast h
  rw [chosen,sum_filter]
  by_cases hm : marked (bad k) i P d = 0
  · rw [hm,sum_eq_zero,Complex.zero_re]
    intro j _
    by_cases he : rosserBoxCount P j (2^k) false d = 0
    · simp [he]
    exact ite_eq_right (fun h => (MarkBox.flag hP hcap he).mp h hm)
  have hcount := rosser_degree_eq_count P (2^k) (badDepth i) d false (fun p hp => (hP p hp).1)
  obtain ⟨hperm,hcard⟩ := MarkBox.permitted hk hP hm
  rw [ite_eq_left hcard,rosser_signed_indicator,ite_eq_left hperm,hcard] at hcount
  have ht : (rosserDegreeCount P (badDepth i) (2^k) false d).re = 1 :=
    mul_left_cancel₀ (show (-1:ℝ)^badDepth i ≠ 0 by simp) (hcount.symm.trans (mul_one _).symm)
  rw [(marked_nonzero hP hm).2.2.2.2,← ht,rosserDegreeCount,
    rosser_group_by_bins P (2^k) (badDepth i) (2^k) d false hcap']
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases he : rosserBoxCount P j (2^k) false d = 0
  · simp [he]
  exact (ite_eq_left ((MarkBox.flag hP hcap he).mpr hm)).symm

end WangS1.Split

end
end

section

/-!
The unrestricted upper Rosser expansion, with the same rank cutoff as
the lower boxes. Uses the tuple count identities of logtrusoul's
SieveRegions and SieveLayers (Apache-2.0).
-/

noncomputable section
namespace WangS1.Split
open Finset Dyadic2k.RI
open scoped Classical

theorem upper_rank {k D R : ℕ} {P : Finset ℕ} {η : ℝ}
    (f : Frame k D P) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (d : ℕ) :
    rosserArithmeticWeight P D true d =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val *
        (∑ j ∈ boxProfiles P (2^k) r.val D true, rosserBoxCount P j D true d).re := by
  have he (r : ℕ) :
      (∑ j ∈ boxProfiles P (2^k) r D true, rosserBoxCount P j D true d) =
        rosserDegreeCount P r D true d :=
    (rosser_group_by_bins P (2^k) r D d true f.cap').symm
  simp_rw [he, ← rosser_degree_eq_count P D _ d true f.prime]
  change mainRosser P D true d = _
  by_cases hd : rosserPermitted P D true d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]

end WangS1.Split

end
end

section

/-! Frames of the four short upper sieves in the correction terms. -/
noncomputable section
namespace WangS1.Split
open Finset Filter WangSieve

theorem repair_level_bound {L k : ℕ} (i : Fin 4) (hu : L ≤ 2^k) :
    (repairLevel i L : ℝ) ≤ (2^k:ℝ)^(3*repairExp i+1/10000) :=
  (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(3*repairExp i+1/10000))).trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu)
      (by linarith [(repairExp_bounds i).1]))

theorem frame_repair {L k : ℕ} (η : ℝ) (i : Fin 4) (h2 : 2 ≤ L) (hu : L ≤ 2^k)
    (hd : 2 ≤ repairLevel i L) : Frame k (repairLevel i L) (repairQ η i L) := by
  have h1 : 1 ≤ L := by omega
  have h : repairLevel i L ≤ lowerLevel L :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1:ℝ) ≤ L)
      (by linarith [(repairExp_bounds i).2]))
  have f := frame_large η h2 hu (hd.trans h)
  have hp := repairQ_sub (η := η) h1 i
  exact ⟨hd, (Nat.cast_le.mpr h).trans f.cost, h.trans f.level_cap,
    fun p h => f.prime p (hp h), fun p h => f.cap p (hp h), fun p h => f.cap' p (hp h)⟩

theorem eventually_repair_level : ∀ᶠ L : ℕ in atTop, ∀ i : Fin 4, 2 ≤ repairLevel i L := by
  refine eventually_all.mpr fun i => ?_
  exact (floor_power_tendsto (show 0 < 3*repairExp i+1/10000 by
    linarith [(repairExp_bounds i).1])).eventually_ge_atTop 2

end WangS1.Split

end
end

section

/-! Real reconstruction and the uniform cost of the product expansion. -/
noncomputable section
namespace WangS1.Split
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k L J R : ℕ} {i : Fin 4} {η ν : ℝ}

theorem combine_ranks {M U : ArithmeticFunction ℝ} {a : ℕ → ℂ} {b : Fin (R+1) → ℕ → ℂ}
    (s : ArithmeticFunction ℝ) (ha : ∀ d, M d = (a d).re)
    (ha' : ∀ d, (a d).im = 0)
    (hb : ∀ d, U d = ∑ r : Fin (R+1), (-1:ℝ)^r.val * (b r d).re) (n : ℕ) :
    (s * (M * U)) n =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * combine (liftSeed s) a (b r) n := by
  simp only [convolution_apply,ha,hb,combine,mul_sum,Complex.re_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro r _
  rw [show liftSeed s d = (s d : ℂ) from rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ha',zero_mul,sub_zero]
  ring

theorem depth_le (i : Fin 4) : badDepth i ≤ 11 := by fin_cases i <;> decide

theorem product_cost {a s x : ℝ} {j : ℕ} (hs : 0 ≤ s) (ha : a ≤ s)
    (hx : 2 ≤ x) (hc : 2 * s ≤ x^j) : 8 * a * s ≤ x^(j+j+1) := by
  have h2 : 0 ≤ 2*s := by positivity
  have hx' := h2.trans hc
  rw [pow_succ',pow_add]
  calc
    _ ≤ 8 * s * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hs
    _ = 2 * ((2*s) * (2*s)) := by ring
    _ ≤ _ := mul_le_mul hx (mul_le_mul hc hc h2 hx') (mul_nonneg h2 h2) (by linarith)

theorem repair_cost {R : ℕ} (hR : 11 ≤ R) :
    ∃ J : ℕ, 11+R+1+(11+R+1)+1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ i : Fin 4,
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) (badDepth i) *
        rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J := by
  obtain ⟨j,hj,hc⟩ := block_cost R
  refine ⟨j+j+1,by omega,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with k hk hk' i
  let C (r : Fin (R+1)) := rosserExpansionCost (2^k) r.val
  have hc' (r : Fin (R+1)) (_ : r ∈ univ) : 0 ≤ C r := expansion_nonneg k r.val
  have hs : 0 ≤ ∑ r, C r := sum_nonneg hc'
  let d : Fin (R+1) := ⟨badDepth i,Nat.lt_succ_of_le ((depth_le i).trans hR)⟩
  have hl : C d ≤ ∑ r, C r := single_le_sum hc' (mem_univ d)
  rw [← mul_sum]
  have h2 : 2 ≤ 1+(k:ℝ) := by linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk']
  exact product_cost hs hl h2 hk

theorem repair_expansion (f : Frame k (lowerLevel L) (largeQ η L))
    (g : Frame k (repairLevel i L) (repairQ η i L))
    (hu : L ≤ 2^k) (hL : 2 ≤ L) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η/2) (hR : ⌈1/(η/2)⌉₊ ≤ R)
    (hp : ∀ p ∈ largeQ η L, ((2^k:ℕ):ℝ)^(η/2) ≤ p)
    (hr : ∀ p ∈ largeQ η L, p ∉ r3Primes (2^k))
    (hJ : 11+R+1+(11+R+1)+1 ≤ J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s)) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    FlexExpansion k J ν (↑(repairWeight η i k L s) : ℕ → ℝ)
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) (badDepth i) *
        rosserExpansionCost (2^k) r.val) := by
  let P := largeQ η L
  let Q := repairQ η i L
  let D := repairLevel i L
  let a (d : ℕ) := ∑ j ∈ chosen k P i, rosserBoxCount P j (2^k) false d
  let b (r : Fin (R+1)) (d : ℕ) :=
    ∑ j ∈ boxProfiles Q (2^k) r.val D true, rosserBoxCount Q j D true d
  have hk' : 0 < k := by omega
  have hsub : Q ⊆ P := repairQ_sub (by omega : 1 ≤ L) i
  have ha : Series k (badDepth i) (fun v => Head v (List.finRange _) i) a := by
    refine series_of_boxes f hk' (hL.trans hu) le_rfl hr chosen_sub ?_
    intro j hj
    obtain ⟨x,hx,ht,hb⟩ := chosen_mem j hj
    rw [← weight_eq hx]
    exact head_of_bad ht hb
  have hb (r : Fin (R+1)) :
      Series k r.val (fun u => Room u (tailBudget i) (List.finRange _)) (b r) := by
    refine series_of_boxes g hk' g.level₂ g.level_cap (fun p h => hr p (hsub h))
      (Subset.refl _) ?_
    have hk'' : (r.val + 2)*100000 ≤ k :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt_succ r.isLt) _)).trans hk
    exact fun j hj => room_box hk'' g.prime (repair_level_bound i hu) hj
  let c (r : Fin (R+1)) (n : ℕ) := (-1:ℝ)^r.val * combine (liftSeed s) a (b r) n
  have h11 := depth_le i
  have he (r : Fin (R+1)) : FlexExpansion k J ν (c r)
      (8 * rosserExpansionCost (2^k) (badDepth i) * rosserExpansionCost (2^k) r.val) :=
    (combine_series ha (hb r) hs hl hν hν' (show badDepth i + r.val + 1 +
      (badDepth i + r.val + 1) + 1 ≤ J by omega)).scale _ (by simp [abs_pow])
  apply (FlexExpansion.sum c _ he).transfer le_rfl
  intro n
  exact combine_ranks (M := repairMark η i k L) (U := repairUpper η i L)
    (a := a) (b := b) s
    (chosen_eq (i := i) hk' (fun p h => band_info h) f.cap)
    (fun d => boxes_real _ _ _ d _)
    (upper_rank g hη hR (fun p h => hp p (hsub h))) n

end WangS1.Split

end
end

section

/-! One exponent suffices for all four repairs and all targets in the
dyadic interval. -/

noncomputable section
namespace WangS1
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus Split

theorem repair_flex_split {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ seed : ArithmeticFunction ℝ, (∀ n, smallLevel L < n → seed n = 0) →
      (∀ n, |seed n| ≤ 1) → ∀ i : Fin 4,
      FlexSplit J k (↑(repairWeight η i k L seed) : ℕ → ℝ) := by
  let R := max 11 ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := repair_cost (show 11 ≤ R from le_max_left _ _)
  refine ⟨J,by omega,?_⟩
  have hη' := half_pos hη
  have hd := ((tendsto_rpow_atTop (show 0 < (54632/100000:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hcost,rough_cut hη',eventually_ge_atTop ((R+2)*100000),
    eventually_on_block hd,eventually_on_block eventually_repair_level]
    with k hc hr hk hd' hrep
  intro L h2 hl hu s hs hb i ν hν hν'
  have hD : 2 ≤ lowerLevel L := Nat.le_floor (by simpa using hd' L hl)
  have hp (p : ℕ) (hm : p ∈ largeQ η L) : ((2^k:ℕ):ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  have hrough (p : ℕ) (hm : p ∈ largeQ η L) (he : p ∈ r3Primes (2^k)) : False :=
    (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  have hs' : Bounded 0 (liftSeed s) := by
    intro n
    change ‖(s n:ℂ)‖ ≤ _
    simpa using hb n
  have hl' : Length k (1/100000) (liftSeed s) := by
    intro n hn
    have he : n ≤ smallLevel L := le_of_not_gt (fun h => hn (by simp [liftSeed,hs _ h]))
    exact (Nat.cast_le.mpr he).trans
      ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  obtain ⟨N,b,A,B,hb',hp',he⟩ := repair_expansion (frame_large η h2 hu hD)
    (frame_repair η i h2 hu (hrep L hl i)) hu h2 hk hη' (le_max_right _ _)
    (fun p hm => (hp p hm).le) hrough hJ s hs' hl' hν hν'
  exact ⟨N,b,A,B,hb'.trans (hc i),hp',fun n _ => he n⟩

end WangS1

end
end
