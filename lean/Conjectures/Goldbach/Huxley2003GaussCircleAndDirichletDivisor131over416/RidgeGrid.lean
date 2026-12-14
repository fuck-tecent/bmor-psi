import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FieldGrid

/-!
Sub1. Simultaneous large values of the two signed root fields.
Put T = X^(1/416), H = floor(T^131).  In windows of index width T^239,
the separation of sqrt(iH/d) is at least |i-j|/(16 T^77), and its spread
is <= T^162. On any active frequency block [a,b] <= [a,2a], one has
T^108 <= 4a and a <= 16 T^154. The Gram bound is by first derivatives at
low differences and second derivatives at high differences. Binary maximal
prefixes and Abel summation retain the N-dependent cutoffs and signed twists.
The joint field exceeds its explicit subpower threshold at fewer than
T^23(1+log(4X)) hot locations in any such window. There are <=9 T^46 windows.
This gives <=9 X^(69/416)(1+log(4X)) residual *locations*, not exceptions
among all integers. Frozen is equivalent to the residual RidgeControl,
which is not proved in this file.
-/

/- RootDerivative3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def rootKernel (a b : ℕ) (u : ℝ) := ∑ k ∈ Icc a b, e (u * Real.sqrt k)

theorem rootKernel_neg (a b : ℕ) (u : ℝ) :
    rootKernel a b (-u) = star (rootKernel a b u) := by
  unfold rootKernel
  rw [star_sum]
  simp_rw [e_neg,neg_mul]

theorem rootKernel_abs (a b : ℕ) (u : ℝ) :
    ‖rootKernel a b u‖ = ‖rootKernel a b |u|‖ := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,rootKernel_neg,norm_star]

theorem rootKernel_trivial {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2*a) (u : ℝ) :
    ‖rootKernel a b u‖ ≤ 2*(a:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
  exact_mod_cast (show b+1-a ≤ 2*a by omega)

theorem root_d1 {u t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => u * Real.sqrt x) (u/(2*Real.sqrt t)) t := by
  simpa only [mul_one_div] using (Real.hasDerivAt_sqrt ht.ne').const_mul u

theorem root_d2 {u t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => u/(2*Real.sqrt x)) (-u/(4*t*Real.sqrt t)) t := by
  have h := ((Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne').const_mul (u/2)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
  · simp only [Pi.inv_apply];ring
  rw [Real.sq_sqrt ht.le]
  ring

theorem rootKernel_low {a b : ℕ} {u : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hu : 0 < u) (hu' : u ≤ Real.sqrt a) :
    ‖rootKernel a b u‖ ≤ 8*Real.sqrt a/u := by
  let f := fun t => u * Real.sqrt t
  let d := fun t => u / (2 * Real.sqrt t)
  let B := Real.sqrt a
  let θ := u/(4*B)
  have ha0 : (0:ℝ) < a := by positivity
  have hB : 0 < B := Real.sqrt_pos.mpr ha0
  have hθ : 0 < θ := by unfold θ;positivity
  have hθ' : θ ≤ 1/2 := by
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    change u ≤ B at hu'
    linarith
  have ht0 (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) b) : 0 < t := ha0.trans_le ht.1
  have hder (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) b) : HasDerivAt f (d t) t := root_d1 (ht0 t ht)
  have hm : AntitoneOn d (Set.Icc (a:ℝ) b) := by
    intro x hx y _ hxy
    exact div_le_div_of_nonneg_left hu.le (mul_pos (by norm_num) (Real.sqrt_pos.mpr (ht0 x hx)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (by norm_num))
  have hbd (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) b) :
      ((0:ℤ):ℝ)+θ ≤ d t ∧ d t ≤ ((0:ℤ):ℝ)+1-θ := by
    have htl : B ≤ Real.sqrt t := Real.sqrt_le_sqrt ht.1
    have hth : Real.sqrt t ≤ 2*B := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      unfold B
      rw [mul_pow,Real.sq_sqrt ha0.le]
      exact ht.2.trans ((by exact_mod_cast hb : (b:ℝ) ≤ 2*a).trans (by linarith))
    push_cast
    simp only [zero_add]
    unfold d
    constructor
    · exact div_le_div_of_nonneg_left hu.le (by have := ht0 t ht; positivity) (by linarith)
    · refine le_trans ?_ (show (1:ℝ)/2 ≤ 1-θ by linarith)
      rw [div_le_iff₀ (by have := ht0 t ht; positivity)]
      change u ≤ B at hu';linarith
  exact (vanDerCorput_first_deriv_mod_one hab hθ hθ' hder (Or.inr hm) hbd).trans_eq
    (by unfold θ;field_simp;unfold B;ring)

set_option maxHeartbeats 450000 in
theorem rootKernel_high {a b : ℕ} {u W : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hu : 0 < u) (hu' : Real.sqrt a ≤ u) (hw : 0 < W) (hcap : u ≤ 16*Real.sqrt a*W^2) :
    ‖rootKernel a b u‖ ≤ 6120*Real.sqrt a*W := by
  let f := fun t => u*Real.sqrt t
  let d := fun t => u/(2*Real.sqrt t)
  let j := fun t => -u/(4*t*Real.sqrt t)
  let B := Real.sqrt a
  let L := u/(16*(a:ℝ)*B)
  have ha0 : (0:ℝ) < a := by positivity
  have hB : 0 < B := Real.sqrt_pos.mpr ha0
  have hL : 0 < L := by unfold L;positivity
  have hbb : (b:ℝ) ≤ 2*a := by exact_mod_cast hb
  have hb0 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have htb (t : ℝ) (ht : t ∈ Set.Icc ((a-1:ℕ):ℝ) b) :
      (a:ℝ)/2 ≤ t ∧ t ≤ 2*a := by
    have hh := ht.1
    rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at hh
    exact ⟨by linarith,ht.2.trans hbb⟩
  have ht0 (t : ℝ) (ht : t ∈ Set.Icc ((a-1:ℕ):ℝ) b) : 0 < t := by
    linarith [(htb _ ht).1]
  have hf (t : ℝ) (ht : t ∈ Set.Icc ((a-1:ℕ):ℝ) b) : HasDerivAt f (d t) t :=
    root_d1 (ht0 _ ht)
  have hd (t : ℝ) (ht : t ∈ Set.Icc ((a-1:ℕ):ℝ) b) : HasDerivAt d (j t) t :=
    root_d2 (ht0 _ ht)
  have hj : ContinuousOn j (Set.Icc ((a-1:ℕ):ℝ) b) := by
    unfold j
    exact continuousOn_const.div (g:=fun t:ℝ => 4*t*Real.sqrt t) (by fun_prop)
      (fun t ht => by have := ht0 t ht;positivity)
  have hbd (t : ℝ) (ht : t ∈ Set.Icc ((a-1:ℕ):ℝ) b) :
      L ≤ |j t| ∧ |j t| ≤ 16 * L := by
    have ht' := ht0 t ht
    obtain ⟨h1,h2⟩ := htb _ ht
    have h3 : B/2 ≤ Real.sqrt t := by
      apply Real.le_sqrt_of_sq_le
      unfold B
      rw [div_pow,Real.sq_sqrt ha0.le]
      linarith
    have h4 : Real.sqrt t ≤ 2*B := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      unfold B
      rw [mul_pow,Real.sq_sqrt ha0.le]
      linarith
    have hn : |j t| = u/(4*t*Real.sqrt t) := by
      unfold j
      rw [abs_div,abs_neg,abs_of_pos hu,abs_of_pos (by positivity)]
    rw [hn]
    constructor
    · apply div_le_div_of_nonneg_left hu.le (by positivity)
      linarith only [mul_le_mul h2 h4 (by positivity : 0 ≤ Real.sqrt t) (by positivity)]
    · rw [show 16*L=u/(a*B) by unfold L;field_simp]
      apply div_le_div_of_nonneg_left hu.le (by positivity)
      linarith only [mul_le_mul h1 h3 (by positivity : 0 ≤ B/2) ht'.le]
  have hh := vanDerCorput_second_deriv (a:=a-1) (b:=b) (by omega) hL
    (by norm_num : (1:ℝ) ≤ 16) hf hd hj hbd
  rw [show Ioc (a-1) b = Icc a b by ext i;simp only [mem_Icc,mem_Ioc];omega,
    Real.rpow_neg hL.le,←Real.sqrt_eq_rpow] at hh
  have hlower : 1 ≤ 16*(a:ℝ)*L := by
    rw [show 16*(a:ℝ)*L=u/B by unfold L;field_simp]
    exact (one_le_div hB).mpr hu'
  have hlow : (Real.sqrt L)⁻¹ ≤ 16*a*Real.sqrt L := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    rw [mul_assoc,←pow_two,Real.sq_sqrt hL.le]
    exact hlower
  have hupper : (a:ℝ)*L ≤ W^2 := by
    rw [show (a:ℝ)*L = u/(16*B) by unfold L;field_simp,div_le_iff₀ (by positivity)]
    exact hcap.trans_eq (by unfold B;ring)
  have hub : (a:ℝ)*Real.sqrt L ≤ B*W := by
    have h : Real.sqrt (a:ℝ)*Real.sqrt L ≤ W := by
      rw [←Real.sqrt_mul ha0.le]
      exact Real.sqrt_le_iff.mpr ⟨hw.le,hupper⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hB.le)
    unfold B
    rw [←mul_assoc,←pow_two,Real.sq_sqrt ha0.le]
  have hl : (b:ℝ)-((a-1:ℕ):ℝ) ≤ 2*a := (sub_le_self _ (by positivity)).trans hbb
  refine hh.trans ?_
  change _ ≤ 6120*B*W
  linarith only [mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg L),hlow,hub]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- PrefixMax2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def front (J : Finset ℕ) (v : ℕ) := J.filter fun i => i < v

def PrefixBudget (K J : Finset ℕ) (f : ℕ → ℕ → ℂ) (R : ℝ) : Prop :=
  ∀ T ⊆ J, (∑ k ∈ K, ‖∑ i ∈ T, f k i‖^2) ≤ T.card*R

theorem PrefixBudget.mono {K J T : Finset ℕ} {f : ℕ → ℕ → ℂ} {R : ℝ}
    (h : PrefixBudget K J f R) (ht : T ⊆ J) : PrefixBudget K T f R :=
  fun S hs => h S (hs.trans ht)

theorem prefix_split {r : ℝ} (hr : 0 ≤ r) (J : Finset ℕ) (m v : ℕ) (f : ℕ → ℂ) :
    let A := front J m
    let B := J.filter fun i => m ≤ i
    r * ‖∑ i ∈ front J v, f i‖^2 ≤
      (r+1) * (‖∑ i ∈ front A v, f i‖^2 + ‖∑ i ∈ front B v, f i‖^2) +
      r*(r+1)*‖∑ i ∈ A, f i‖^2 := by
  intro A B
  by_cases h : v ≤ m
  · have he : front J v = front A v := by
      unfold A front;ext i;by_cases hi:i ∈ J <;> simp [hi]; omega
    rw [he]
    linarith only [sq_nonneg ‖∑ i ∈ front A v, f i‖,
      mul_nonneg (by positivity : 0 ≤ r+1) (sq_nonneg ‖∑ i ∈ front B v, f i‖),
      mul_nonneg (by positivity : 0 ≤ r*(r+1)) (sq_nonneg ‖∑ i ∈ A, f i‖)]
  have he : front J v = A ∪ front B v := by
    unfold A B front;ext i;by_cases hi:i ∈ J <;> simp [hi]; omega
  have hd : Disjoint A (front B v) := by
    unfold A B front
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_filter] at hi hj;omega
  rw [he,sum_union hd]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) hr).trans ?_
  linarith only [sq_nonneg (‖∑ i ∈ front B v, f i‖-r*‖∑ i ∈ A, f i‖),
    mul_nonneg (by positivity : 0 ≤ r+1) (sq_nonneg ‖∑ i ∈ front A v, f i‖)]

theorem binary_prefix {K : Finset ℕ} {f : ℕ → ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (v : ℕ → ℕ) : ∀ L q : ℕ, ∀ J : Finset ℕ, J ⊆ Ico q (q+2^L) →
      PrefixBudget K J f R →
      (∑ k ∈ K, ‖∑ i ∈ front J (v k), f k i‖^2) ≤ ((L:ℝ)+1)^2 * (J.card*R) := by
  intro L
  induction L with
  | zero =>
    intro q J hJ h
    have hx (k : ℕ) : ‖∑ i ∈ front J (v k), f k i‖^2 ≤ ‖∑ i ∈ J, f k i‖^2 := by
      by_cases hv : v k ≤ q
      · have he : front J (v k) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro i hi
          obtain ⟨hi,hv'⟩ := mem_filter.mp hi
          have := (mem_Ico.mp (hJ hi)).1
          omega
        rw [he,sum_empty,norm_zero,zero_pow (by decide)]
        exact sq_nonneg _
      have he : front J (v k) = J := by
        refine filter_true_of_mem ?_
        intro i hi
        have := (mem_Ico.mp (hJ hi)).2
        simp only [pow_zero] at this
        omega
      rw [he]
    simpa using (sum_le_sum (s:=K) fun k _ => hx k).trans (h J (Subset.refl _))
  | succ L ih =>
    intro q J hJ h
    let m := q+2^L
    let A := front J m
    let B := J.filter fun i => m ≤ i
    have hA : A ⊆ J := filter_subset _ _
    have hB : B ⊆ J := filter_subset _ _
    have hA' : A ⊆ Ico q (q+2^L) := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact mem_Ico.mpr ⟨(mem_Ico.mp (hJ hi)).1,h⟩
    have hB' : B ⊆ Ico m (m+2^L) := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      have hi' := (mem_Ico.mp (hJ hi)).2
      rw [pow_succ] at hi'
      exact mem_Ico.mpr ⟨h,by unfold m;omega⟩
    have hc : (A.card:ℝ)+B.card=J.card := by
      have hu : A ∪ B = J := by unfold A B front;ext i;by_cases hi:i ∈ J <;> simp [hi]; omega
      have hd : Disjoint A B := by
        rw [disjoint_left]
        intro i hi hj
        exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2
      exact_mod_cast (card_union_of_disjoint hd).symm.trans (congrArg card hu)
    let r := (L:ℝ)+1
    have hr : 0 < r := by unfold r; positivity
    have hsmall : (∑ k ∈ K, ‖∑ i ∈ front A (v k), f k i‖^2) +
        (∑ k ∈ K, ‖∑ i ∈ front B (v k), f k i‖^2) ≤ r^2 * (J.card*R) := by
      refine (add_le_add (ih q A hA' (h.mono hA)) (ih m B hB' (h.mono hB))).trans_eq ?_
      rw [←hc]
      unfold r;ring
    have hbig : (∑ k ∈ K, ‖∑ i ∈ A, f k i‖^2) ≤ J.card*R :=
      (h A hA).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hA) hR)
    have hh : r*(∑ k ∈ K, ‖∑ i ∈ front J (v k), f k i‖^2) ≤
        (r+1)*((∑ k ∈ K, ‖∑ i ∈ front A (v k), f k i‖^2) +
          (∑ k ∈ K, ‖∑ i ∈ front B (v k), f k i‖^2)) +
        r*(r+1)*(∑ k ∈ K, ‖∑ i ∈ A, f k i‖^2) := by
      rw [← sum_add_distrib,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
      exact sum_le_sum fun k _ => prefix_split hr.le J m (v k) (f k)
    apply le_of_mul_le_mul_left _ hr
    refine (hh.trans (add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
      (mul_le_mul_of_nonneg_left hbig (by positivity)))).trans_eq ?_
    rw [Nat.cast_succ]
    unfold r;ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- WeightedMax2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem exists_front_max (J : Finset ℕ) (f : ℕ → ℂ) :
    ∃ v : ℕ, ∀ t : ℕ, ‖∑ i ∈ front J t, f i‖ ≤ ‖∑ i ∈ front J v, f i‖ := by
  let B := J.sup id + 1
  obtain ⟨v,_,hv⟩ := exists_max_image (Icc 0 B) (fun t => ‖∑ i ∈ front J t, f i‖)
    ⟨0,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  refine ⟨v,fun t => ?_⟩
  have hf : front J t = front J (min t B) := by
    ext i
    simp only [front,mem_filter,lt_min_iff]
    constructor
    · rintro ⟨hi,ht⟩
      exact ⟨hi,ht,Nat.lt_succ_of_le (le_sup (f:=id) hi)⟩
    exact fun h => ⟨h.1,h.2.1⟩
  rw [hf]
  exact hv _ (mem_Icc.mpr ⟨by omega,min_le_right _ _⟩)

def peakIndex (J : Finset ℕ) (f : ℕ → ℂ) : ℕ := (exists_front_max J f).choose
def peak (J : Finset ℕ) (f : ℕ → ℂ) : ℝ := ‖∑ i ∈ front J (peakIndex J f), f i‖

theorem front_bound (J : Finset ℕ) (f : ℕ → ℂ) (v : ℕ) :
    ‖∑ i ∈ front J v, f i‖ ≤ peak J f := (exists_front_max J f).choose_spec v

theorem binary_peak {K J : Finset ℕ} {f : ℕ → ℕ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    {L q : ℕ} (hJ : J ⊆ Ico q (q+2^L)) (h : PrefixBudget K J f R) :
    (∑ k ∈ K, peak J (f k)^2) ≤ ((L:ℝ)+1)^2 * (J.card*R) :=
  binary_prefix hR (fun k => peakIndex J (f k)) L q J hJ h

theorem weighted_front (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B) (S : Finset ℕ)
    (h0 : ‖∑ i ∈ S, f i‖ ≤ B)
    (hs : ∀ v : ℕ, ‖∑ i ∈ front S v, f i‖ ≤ B) :
    ∀ (w : ℕ → ℝ) (C : ℝ), 0 ≤ C → (∀ i ∈ S, 0 ≤ w i ∧ w i ≤ C) →
      (∀ i ∈ S, ∀ j ∈ S, i ≤ j → w j ≤ w i) →
      ‖∑ i ∈ S, (w i:ℂ)*f i‖ ≤ C*B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro w C hC hw hm
    rcases S.eq_empty_or_nonempty with he|hne
    · rw [he,sum_empty,norm_zero];positivity
    let m := S.max' hne
    have hmem : m ∈ S := S.max'_mem hne
    have hmax (i : ℕ) (hi : i ∈ S) : i ≤ m := S.le_max' i hi
    have he : S.erase m = front S m := by
      ext i
      simp only [front,mem_filter,mem_erase]
      constructor
      · rintro ⟨h,hi⟩
        exact ⟨hi,lt_of_le_of_ne (hmax _ hi) h⟩
      exact fun h => ⟨h.2.ne,h.1⟩
    have hv (v : ℕ) : front (S.erase m) v = front S (min m v) := by
      rw [he]
      ext i
      simp only [front,mem_filter,lt_min_iff,and_assoc]
    let t := fun i => w i-w m
    have ht : ∀ i ∈ S.erase m, 0 ≤ t i ∧ t i ≤ C-w m := by
      intro i hi
      have hi' := (mem_erase.mp hi).2
      exact ⟨sub_nonneg.mpr (hm i hi' m hmem (hmax _ hi')),
        by unfold t;exact sub_le_sub (hw _ hi').2 le_rfl⟩
    have ht' : ∀ i ∈ S.erase m, ∀ j ∈ S.erase m, i ≤ j → t j ≤ t i :=
      fun i hi j hj h => sub_le_sub (hm i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 h) le_rfl
    have hr := ih (S.erase m) (erase_ssubset hmem) (by rw [he];exact hs m)
      (fun v => by rw [hv];exact hs _) t (C-w m) (sub_nonneg.mpr (hw m hmem).2) ht ht'
    have heq : (∑ i ∈ S, (w i:ℂ)*f i) =
        ∑ i ∈ S.erase m, (t i:ℂ)*f i + (w m:ℂ)*(∑ i ∈ S, f i) := by
      rw [sum_erase S (show (t m:ℂ)*f m = 0 by simp [t]),mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold t
      push_cast;ring
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add hr ?_).trans_eq (show
      (C-w m)*B+w m*B=C*B by ring))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw m hmem).1]
    exact mul_le_mul_of_nonneg_left h0 (hw m hmem).1

theorem interval_peak (J S : Finset ℕ) (f : ℕ → ℂ) (hS : S ⊆ J)
    (hc : ∀ i ∈ S, ∀ j ∈ J, ∀ l ∈ S, i ≤ j → j ≤ l → j ∈ S) :
    ‖∑ i ∈ S, f i‖ ≤ 2*peak J f := by
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,norm_zero];unfold peak;positivity
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := S.min'_mem hne
  have hb : b ∈ S := S.max'_mem hne
  have hab : a ≤ b := S.min'_le b hb
  have h : front J a ⊆ front J (b+1) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by omega⟩
  have he : S = front J (b+1) \ front J a := by
    ext i
    rw [Finset.mem_sdiff,front,front,mem_filter,mem_filter]
    constructor
    · intro hi
      have h1 := S.min'_le i hi
      have h2 := S.le_max' i hi
      exact ⟨⟨hS hi,Nat.lt_succ_of_le h2⟩,fun h => h.2.not_ge h1⟩
    rintro ⟨⟨hi,h2⟩,h1⟩
    exact hc _ ha i hi _ hb (le_of_not_gt (fun h => h1 ⟨hi,h⟩)) (Nat.le_of_lt_succ h2)
  rw [he,sum_sdiff_eq_sub h,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (front_bound J f _) (front_bound J f _))


theorem interval_weighted_peak (J S : Finset ℕ) (f : ℕ → ℂ) (w : ℕ → ℝ)
    (hS : S ⊆ J)
    (hc : ∀ i ∈ S, ∀ j ∈ J, ∀ l ∈ S, i ≤ j → j ≤ l → j ∈ S)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hm : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → w j ≤ w i) :
    ‖∑ i ∈ S, (w i:ℂ)*f i‖ ≤ 2*peak J f := by
  have h (v : ℕ) : ‖∑ i ∈ front S v, f i‖ ≤ 2*peak J f := by
    refine interval_peak J _ f ((filter_subset _ S).trans hS) ?_
    intro i hi j hj l hl h1 h2
    obtain ⟨hi,_⟩ := mem_filter.mp hi
    obtain ⟨hl,hv⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hc i hi j hj l hl h1 h2,h2.trans_lt hv⟩
  simpa only [one_mul] using weighted_front f (by unfold peak;positivity) S
    (interval_peak J S f hS hc) h w 1 zero_le_one hw hm

theorem flat_peak (s : Sector) (a b n k : ℕ) (J : Finset ℕ) (N : ℕ → ℕ)
    (hpos : ∀ i ∈ J, 0 < N i) (hmono : Monotone N) (f : ℕ → ℂ) :
    ‖∑ i ∈ J, flatWeight s (N i) a b n k*f i‖ ≤ 2*peak J f := by
  classical
  let S := J.filter fun i => validCell s (N i) a b n k
  let w := fun i => taper (cut (N i) a) n
  have hS : S ⊆ J := filter_subset _ _
  have hc : ∀ i ∈ S, ∀ j ∈ J, ∀ l ∈ S, i ≤ j → j ≤ l → j ∈ S := by
    intro i hi j hj l hl h1 h2
    exact mem_filter.mpr ⟨hj,valid_interval s (hpos i (hS hi)) (hmono h1) (hmono h2)
      (mem_filter.mp hi).2 (mem_filter.mp hl).2⟩
  have hw (i : ℕ) (hi : i ∈ S) : 0 ≤ w i ∧ w i ≤ 1 := by
    obtain ⟨⟨h1,h2⟩,_⟩ := mem_live.mp (mem_filter.mp hi).2.2.1
    exact taper_range h1 h2
  have hm (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (h : i ≤ j) : w j ≤ w i := by
    obtain ⟨⟨h1,h2⟩,_⟩ := mem_live.mp (mem_filter.mp hj).2.2.1
    exact taper_mono h1 h2 (cut_anti (hpos i (hS hi)) (hmono h) _)
  have he : (∑ i ∈ J, flatWeight s (N i) a b n k*f i) =
      -rootTwist s n (cellDecode n k).1 * ∑ i ∈ S, (w i:ℂ)*f i := by
    unfold S
    rw [sum_filter,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : validCell s (N i) a b n k
    · rw [ite_eq_left h,flatWeight_on s h]
      unfold w;ring
    simp [flatWeight,h]
  rw [he,norm_mul,norm_neg]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rootTwist_le _ _ _)).trans
    (interval_weighted_peak J S f w hS hc hw hm)

def fieldCoeff (s : Sector) (N a b k : ℕ) := ∑ n ∈ k.divisors, flatWeight s N a b n k

theorem field_peak (s : Sector) (a b k : ℕ) (J : Finset ℕ) (N : ℕ → ℕ)
    (hpos : ∀ i ∈ J, 0 < N i) (hmono : Monotone N) (f : ℕ → ℂ) :
    ‖∑ i ∈ J, fieldCoeff s (N i) a b k*f i‖ ≤
      (k.divisors.card:ℝ)*(2*peak J f) := by
  unfold fieldCoeff
  simp_rw [sum_mul]
  rw [sum_comm]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    flat_peak s a b n k J N hpos hmono f)).trans_eq (by simp [nsmul_eq_mul]))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Scale2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def rootScale (X : ℕ) : ℝ := (X:ℝ)^((1:ℝ)/416)
def gridN (X i : ℕ) := i*mesh X
def rootCoord (s : Sector) (N : ℕ) := Real.sqrt N/Real.sqrt (den s)
def logShelf (X : ℕ) := 1+Real.log (4*X)

theorem rootScale_pow (X r : ℕ) :
    rootScale X ^ r = (X:ℝ)^((r:ℝ)/416) := by
  unfold rootScale
  rw [←Real.rpow_mul_natCast (by positivity)]
  congr 1;ring

theorem scale_props {X : ℕ} (hX : 16 ≤ X) :
    1 ≤ rootScale X ∧ rootScale X^416 = X ∧ rootScale X^131 = U X ∧
    rootScale X^208 = Real.sqrt X ∧ rootScale X^104 = (X:ℝ)^((1:ℝ)/4) ∧
    rootScale X^154 = (X:ℝ)^((77:ℝ)/208) ∧ rootScale X^108 = (X:ℝ)^((27:ℝ)/104) := by
  refine ⟨Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num),
    ?_,?_,?_,?_,?_,?_⟩ <;> rw [rootScale_pow] <;> norm_num [U,Real.sqrt_eq_rpow]

theorem logShelf_ge {X : ℕ} (hX : 16 ≤ X) : 1 ≤ logShelf X := by
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

theorem gridN_mono (X : ℕ) : Monotone (gridN X) :=
  fun _ _ h => Nat.mul_le_mul_right _ h

theorem gridN_in {X i : ℕ} (hX : 16 ≤ X) (hi : i ∈ hotGrid X) :
    2 ≤ gridN X i ∧ X ≤ 2*gridN X i ∧ gridN X i ≤ 4*X ∧ 1 ≤ i ∧ i ≤ 4*X := by
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
  have ht := (mesh_bounds hX).1
  have hi0 : 1 ≤ i := by
    by_contra! h
    rw [show i=0 by omega,zero_mul] at h1;omega
  exact ⟨by unfold gridN;omega,h1,h2,hi0,(Nat.le_mul_of_pos_right _ ht).trans h2⟩

theorem scale_grid {X i : ℕ} (hX : 16 ≤ X) (hi : i ∈ hotGrid X) :
    rootScale X^208/2 ≤ Real.sqrt (gridN X i) ∧
    Real.sqrt (gridN X i) ≤ 2*rootScale X^208 ∧
    (gridN X i:ℝ)^((1:ℝ)/4) ≤ 4*rootScale X^104 ∧
    rootScale X^108 ≤ 2*(gridN X i:ℝ)^((27:ℝ)/104) ∧
    (gridN X i:ℝ)^((77:ℝ)/208) ≤ 4*rootScale X^154 := by
  obtain ⟨_,_,_,h208,h104,h154,h108⟩ := scale_props hX
  obtain ⟨_,h1,h2,_⟩ := gridN_in hX hi
  have hx : (X:ℝ) ≤ 2*gridN X i := by exact_mod_cast h1
  have hy : (gridN X i:ℝ) ≤ 4*X := by exact_mod_cast h2
  rw [h208,h104,h154,h108]
  have up (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      (gridN X i:ℝ)^r ≤ 4*(X:ℝ)^r := by
    refine (Real.rpow_le_rpow (by positivity) hy hr).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hr') (by positivity)
  refine ⟨?_,?_,up _ (by norm_num) (by norm_num),?_,up _ (by norm_num) (by norm_num)⟩
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt (by positivity)]
    linarith
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)];linarith
  · refine (Real.rpow_le_rpow (by positivity) hx (by norm_num : (0:ℝ) ≤ 27/104)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

theorem scale_coord_diff (s : Sector) {X i j : ℕ} (hX : 16 ≤ X)
    (hi : i ∈ hotGrid X) (hj : j ∈ hotGrid X) :
    let δ := |rootCoord s (gridN X i)-rootCoord s (gridN X j)|
    |(i:ℝ)-j| ≤ 16*rootScale X^77*δ ∧
      (|(i:ℝ)-j| ≤ rootScale X^239 → δ ≤ rootScale X^162) := by
  let T := rootScale X
  let x := Real.sqrt (gridN X i)
  let y := Real.sqrt (gridN X j)
  let d := Real.sqrt (den s)
  intro δ
  have hT : 0 < T := zero_lt_one.trans_le (scale_props hX).1
  obtain ⟨h1,h2,_⟩ := scale_grid hX hi
  obtain ⟨h3,h4,_⟩ := scale_grid hX hj
  have ht : T^208 ≤ x+y := by unfold x y T;linarith only [h1,h3]
  have ht' : x+y ≤ 4*T^208 := by unfold x y T;linarith only [h2,h4]
  have hd : 1 ≤ d := by
    apply Real.le_sqrt_of_sq_le
    simpa using (den_bounds s).1
  have hd' : d ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,(den_bounds s).2.trans (by norm_num)⟩
  have hd0 : 0 < d := by linarith
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hδ : 0 ≤ δ := abs_nonneg _
  have he : δ*(d*(x+y)) = |(i:ℝ)-j| *mesh X := by
    change |x/d-y/d| *(d*(x+y)) = _
    rw [←sub_div,abs_div,abs_of_pos hd0,←mul_assoc,div_mul_cancel₀ _ hd0.ne']
    rw [←abs_of_nonneg (add_nonneg hx hy),←abs_mul,←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (mesh X)),
      ←abs_mul]
    congr 1
    rw [show (x-y)*(x+y) = x^2-y^2 by ring]
    unfold x y
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    unfold gridN
    push_cast;ring
  have hup : δ*T^208 ≤ |(i:ℝ)-j| *mesh X := by
    rw [←he]
    exact mul_le_mul_of_nonneg_left (ht.trans (le_mul_of_one_le_left (by positivity) hd)) hδ
  have hdown : |(i:ℝ)-j| *mesh X ≤ δ*(8*T^208) := by
    rw [←he]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hd' ht' (by positivity) (by norm_num)).trans_eq
      (by ring)) hδ
  obtain ⟨_,_,hH,hH'⟩ := mesh_bounds hX
  rw [←(scale_props hX).2.2.1] at hH hH'
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < T^131)
    calc
      _ ≤ |(i:ℝ)-j| *(2*mesh X) := mul_le_mul_of_nonneg_left hH' (abs_nonneg _)
      _ ≤ 2*(δ*(8*T^208)) := by linarith only [hdown]
      _ = _ := by unfold T;ring
  intro h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < T^208)
  exact (hup.trans (mul_le_mul h hH (by positivity) (by positivity))).trans_eq
    (by unfold T;ring)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ScalePair2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def inverseGap (i j : ℕ) : ℝ :=
  if i=j then 1 else 1/|(i:ℝ)-j|

theorem inverseGap_nn (i j : ℕ) : 0 ≤ inverseGap i j := by
  unfold inverseGap;split <;> positivity

theorem inverseGap_row {X i : ℕ} (hX : 16 ≤ X) (hi : i ∈ hotGrid X)
    {J : Finset ℕ} (hJ : J ⊆ hotGrid X) :
    ∑ j ∈ J, inverseGap i j ≤ 3*logShelf X := by
  let L := J.filter (fun j => j < i)
  let H := J.filter (fun j => i < j)
  let D := J.filter (fun j => j = i)
  have he : (∑ j ∈ J, inverseGap i j) =
      (∑ j ∈ L, inverseGap i j) + (∑ j ∈ H, inverseGap i j) + ∑ j ∈ D, inverseGap i j := by
    unfold L H D
    rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with h|h|h
    · simp [h,h.not_gt,h.ne]
    · subst j;simp
    simp [h,h.not_gt,h.ne']
  have hsum : ∑ j ∈ Icc 1 (4*X), 1/(j:ℝ) ≤ logShelf X := by
    simpa [logShelf] using sum_Icc_inv_le (4*X) (by omega)
  have hL : (∑ j ∈ L, inverseGap i j) ≤ logShelf X := by
    have hin : Set.InjOn (fun j => i-j) ↑L := by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he;omega
    have hs : L.image (fun j => i-j) ⊆ Icc 1 (4*X) := by
      intro d hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      have hj' := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le i j).trans (gridN_in hX hi).2.2.2.2⟩
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => by positivity)).trans hsum)
    rw [sum_image hin]
    refine sum_le_sum fun j hj => ?_
    have h := (mem_filter.mp hj).2
    rw [inverseGap,ite_eq_right h.ne',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),
      Nat.cast_sub h.le]
  have hH : (∑ j ∈ H, inverseGap i j) ≤ logShelf X := by
    have hin : Set.InjOn (fun j => j-i) ↑H := by
      intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he;omega
    have hs : H.image (fun j => j-i) ⊆ Icc 1 (4*X) := by
      intro d hd
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le j i).trans (gridN_in hX (hJ hj)).2.2.2.2⟩
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => by positivity)).trans hsum)
    rw [sum_image hin]
    refine sum_le_sum fun j hj => ?_
    have h := (mem_filter.mp hj).2
    rw [inverseGap,ite_eq_right h.ne,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),Nat.cast_sub h.le]
  have hD : (∑ j ∈ D, inverseGap i j) ≤ 1 := by
    have hs : D ⊆ {i} := fun j hj => mem_singleton.mpr (mem_filter.mp hj).2
    exact (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => inverseGap_nn i j)).trans_eq
      (by simp [inverseGap])
  rw [he];linarith only [hL,hH,hD,logShelf_ge hX]

def narrow (X : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ hotGrid X ∧ ∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ rootScale X^239

theorem narrow.mono {X : ℕ} {J S : Finset ℕ} (h : narrow X J) (hs : S ⊆ J) :
    narrow X S := ⟨hs.trans h.1,fun i hi j hj => h.2 i (hs hi) j (hs hj)⟩

def activeScale (X a : ℕ) :=
  rootScale X^108 ≤ 4*(a:ℝ) ∧ (a:ℝ) ≤ 16*rootScale X^154

set_option maxRecDepth 2000 in
theorem scale_pair (s : Sector) {X a b i j : ℕ} {J : Finset ℕ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : narrow X J) (hi : i ∈ J) (hj : j ∈ J) :
    ‖rootKernel a b (rootCoord s (gridN X i)-rootCoord s (gridN X j))‖ ≤
      8192*Real.sqrt a*(rootScale X^54 + rootScale X^77*inverseGap i j) := by
  let T := rootScale X
  let B := Real.sqrt a
  let u := |rootCoord s (gridN X i)-rootCoord s (gridN X j)|
  have h1 : 1 ≤ T := (scale_props hX).1
  have hT : 0<T := zero_lt_one.trans_le h1
  have ha0 : (0:ℝ)<a := by positivity
  have hB : 0<B := Real.sqrt_pos.mpr ha0
  have hB2 : B^2 = a := Real.sq_sqrt ha0.le
  have hBmax : B ≤ 4*T^77 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hs.2.trans_eq ?_⟩
    unfold T;ring
  have hBmin : T^54 ≤ 2*B := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hB2]
    change (T^54) ^ (2:ℕ) ≤ _
    exact (show (T^54)^2 = rootScale X^108 by unfold T;ring).le.trans
      (hs.1.trans_eq (by ring))
  change _ ≤ 8192*B*(T^54+T^77*inverseGap i j)
  by_cases he : i=j
  · rw [inverseGap,ite_eq_left he,mul_one]
    refine (rootKernel_trivial ha hb _).trans ?_
    rw [← hB2]
    linarith only [mul_le_mul_of_nonneg_left hBmax hB.le,
      show 0 ≤ B*T^54 by positivity,show 0 ≤ B*T^77 by positivity]
  have hdiff : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))
  obtain ⟨hd,hup⟩ := scale_coord_diff s hX (hJ.1 hi) (hJ.1 hj)
  have hd' : |(i:ℝ)-j| ≤ 16*T^77*u := hd
  have hu : 0 < u := by
    have hh : 0 < 16*T^77*u := hdiff.trans_le hd'
    exact pos_of_mul_pos_right (a:=16*T^77) hh (by positivity)
  have hu' : u ≤ T^162 := hup (hJ.2 i hi j hj)
  rw [rootKernel_abs]
  change ‖rootKernel a b u‖ ≤ _
  have hg := inverseGap_nn i j
  by_cases hlu : u ≤ B
  · refine (rootKernel_low ha hab hb hu hlu).trans ?_
    rw [inverseGap,ite_eq_right he]
    have hfrac : 8*B/u ≤ 128*B*(T^77*(1/|(i:ℝ)-j|)) := by
      rw [mul_one_div,←mul_div_assoc,div_le_div_iff₀ hu hdiff]
      linarith only [mul_le_mul_of_nonneg_left hd' hB.le]
    change 8*B/u ≤ _
    refine hfrac.trans ?_
    linarith only [show 0 ≤ B*T^54 by positivity,
      show 0 ≤ B*(T^77*(1/|(i:ℝ)-j|)) by positivity]
  by_cases ha2 : 2 ≤ a
  · have hcap : u ≤ 16*B*(T^54)^2 := by
      have h : T^54 ≤ 16*B := by linarith
      refine hu'.trans ?_
      rw [show T^162 = T^54*(T^54)^2 by ring]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    refine (rootKernel_high ha2 hab hb hu (le_of_not_ge hlu)
      (by positivity : 0<T^54) hcap).trans ?_
    change 6120*B*T^54 ≤ _
    linarith only [show 0 ≤ B*T^54 by positivity,show 0 ≤ B*T^77*inverseGap i j by positivity]
  refine (rootKernel_trivial ha hb u).trans ?_
  have heq : a=1 := by omega
  have hB1 : B = 1 := by unfold B;simp [heq]
  rw [heq,Nat.cast_one,hB1]
  linarith only [one_le_pow₀ h1 (n:=54),show 0 ≤ T^77*inverseGap i j by positivity]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Gram2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def gridWave (s : Sector) (X : ℕ) (w : ℕ → ℂ) (k i : ℕ) :=
  w i * e (rootCoord s (gridN X i)*Real.sqrt k)

def gramCost (X R : ℕ) :=
  rootScale X^54*(R:ℝ)+3*rootScale X^77*logShelf X

theorem gramCost_nonneg {X : ℕ} (hX : 16 ≤ X) (R : ℕ) : 0 ≤ gramCost X R := by
  have ht := (scale_props hX).1
  have hl := logShelf_ge hX
  unfold gramCost;positivity

theorem grid_product (s : Sector) (X a b i j : ℕ) (w : ℕ → ℂ) :
    (∑ k ∈ Icc a b, gridWave s X w k i * star (gridWave s X w k j)) =
    w i * star (w j) *
      rootKernel a b (rootCoord s (gridN X i)-rootCoord s (gridN X j)) := by
  unfold rootKernel gridWave
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [star_mul',e_neg,sub_mul,sub_eq_add_neg,e_add]
  ring

theorem norm_square_expand (K S : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ K, ‖∑ i ∈ S, f k i‖^2) =
      (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ K, f k i * star (f k j)).re := by
  have he (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    rw [Complex.sq_norm]
    change _ = (z * (starRingEnd ℂ) z).re
    rw [Complex.mul_conj,Complex.ofReal_re]
  simp_rw [he,star_sum,sum_mul,mul_sum]
  rw [← Complex.re_sum,sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_comm

theorem grid_budget (s : Sector) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : narrow X J) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) :
    PrefixBudget (Icc a b) J (gridWave s X w) (8192*Real.sqrt a*gramCost X J.card) := by
  intro S hS
  have hT := (scale_props hX).1
  rw [norm_square_expand]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ S, 8192*Real.sqrt a*gramCost X J.card := by
      refine sum_le_sum fun i hi => ?_
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ S, 8192*Real.sqrt a*(rootScale X^54+
            rootScale X^77*inverseGap i j) := by
          refine sum_le_sum fun j hj => ?_
          rw [grid_product,norm_mul,norm_mul,norm_star]
          have h : ‖w i‖*‖w j‖ ≤ 1 :=
            (mul_le_mul (hw i (hS hi)) (hw j (hS hj)) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul _)
          exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
            (scale_pair s hX ha hab hb hs hJ (hS hi) (hS hj))
        _ ≤ _ := by
          rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hgap := inverseGap_row hX (hJ.1 (hS hi)) (hS.trans hJ.1)
          unfold gramCost
          rw [mul_comm (S.card:ℝ),show 3*rootScale X^77*logShelf X =
            rootScale X^77*(3*logShelf X) by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hS)
            (by positivity)) (mul_le_mul_of_nonneg_left hgap (by positivity))
    _ = _ := by simp [nsmul_eq_mul]

def gramHeight (X : ℕ) := Nat.log 2 (4*X)+1

theorem narrow_peaks (s : Sector) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : narrow X J) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) :
    (∑ k ∈ Icc a b, peak J (gridWave s X w k)^2) ≤
      ((gramHeight X:ℝ)+1)^2 * (J.card*(8192*Real.sqrt a*gramCost X J.card)) := by
  have hc : J ⊆ Ico 0 (0+2^(gramHeight X)) := by
    intro i hi
    rw [zero_add]
    exact mem_Ico.mpr ⟨Nat.zero_le _,((gridN_in hX (hJ.1 hi)).2.2.2.2).trans_lt
      (Nat.lt_pow_succ_log_self (by norm_num : 1<2) (4*X))⟩
  have hg := gramCost_nonneg hX J.card
  exact binary_peak (by positivity) hc (grid_budget s hX ha hab hb hs hJ hw)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- DenseBin2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def denseSlice (X : ℕ) (J : Finset ℕ) : Prop :=
  narrow X J ∧ rootScale X^23*logShelf X ≤ J.card

theorem dense_cost {X : ℕ} {J : Finset ℕ} (hX : 16 ≤ X) (hJ : denseSlice X J) :
    gramCost X J.card ≤ 4*rootScale X^54*J.card := by
  have ht := (scale_props hX).1
  have h := mul_le_mul_of_nonneg_left hJ.2 (by positivity : 0 ≤ 3*rootScale X^54)
  unfold gramCost
  linarith only [h]

theorem neg34_sq_bound {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2*a) :
    (∑ k ∈ Icc a b, (neg34 k)^2) ≤ 2/Real.sqrt a := by
  have ha0 : (0:ℝ) < a := by positivity
  have h : (a:ℝ)^((3:ℝ)/4)>0 := by positivity
  have he : ((a:ℝ)^((3:ℝ)/4))^2 = a*Real.sqrt a := by
    rw [←Real.rpow_mul_natCast ha0.le,Real.sqrt_eq_rpow]
    rw [show (3:ℝ)/4*↑(2:ℕ)=1/2+1 by norm_num,Real.rpow_add_one ha0.ne',mul_comm]
  calc
    _ ≤ ∑ _k ∈ Icc a b, 1/((a:ℝ)^((3:ℝ)/4))^2 := by
      refine sum_le_sum fun k hk => ?_
      rw [neg34,div_pow,one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ h.le (Real.rpow_le_rpow ha0.le
          (by exact_mod_cast (mem_Icc.mp hk).1) (by norm_num)) 2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      have hc : ((b+1-a:ℕ):ℝ) ≤ 2*a := by
        exact_mod_cast (show b+1-a ≤ 2*a by omega)
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
      rw [he]
      field_simp

theorem dense_peak_sum (s : Sector) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a)
    (hs : activeScale X a) (hJ : denseSlice X J) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) :
    (∑ k ∈ Icc a b, neg34 k*peak J (gridWave s X w k)) ≤
      256*((gramHeight X:ℝ)+1)*rootScale X^27*J.card := by
  have ht := (scale_props hX).1
  have hg := gramCost_nonneg hX J.card
  have hsa : 0 < Real.sqrt a := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ neg34 (fun k => peak J (gridWave s X w k))).trans ?_
  have h := narrow_peaks s hX ha hab hb hs hJ.1 hw
  have hp := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (dense_cost hX hJ) (by positivity)) (by positivity)) (by positivity))
  refine (mul_le_mul (neg34_sq_bound ha hb) hp (sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)).trans_eq ?_
  field_simp
  ring

def endK (X : ℕ) := ⌊16*rootScale X^154⌋₊

theorem endK_bounds {X : ℕ} (hX : 16 ≤ X) :
    (endK X:ℝ) ≤ 16*rootScale X^154 ∧ endK X ≤ 16*X := by
  have ht := (scale_props hX).1
  have h1 : (endK X:ℝ) ≤ 16*rootScale X^154 := Nat.floor_le (by positivity)
  have h2 := pow_le_pow_right₀ ht (by decide : 154 ≤ 416)
  rw [(scale_props hX).2.1] at h2
  exact ⟨h1,by exact_mod_cast h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))⟩

set_option maxRecDepth 3000 in
theorem rootRange_bound {X i k : ℕ} (hX : 16 ≤ X) (hi : i ∈ hotGrid X)
    (hk : k ∈ rootRange (gridN X i)) :
    k ∈ Icc 1 (endK X) ∧ rootScale X^108 < 2*(k:ℝ) := by
  obtain ⟨_,_,_,hlo,hhi⟩ := scale_grid hX hi
  obtain ⟨hk',h⟩ := mem_filter.mp hk
  obtain ⟨ha,hb⟩ := mem_Icc.mp hk'
  have h2 : 4*(gridN X i:ℝ)^((77:ℝ)/208) ≤ 16*rootScale X^154 := by linarith only [hhi]
  exact ⟨mem_Icc.mpr ⟨ha,hb.trans (Nat.floor_mono h2)⟩,
    hlo.trans_lt (mul_lt_mul_of_pos_left h (by norm_num))⟩

def dualAtom (s : Sector) (X A B : ℕ) (J : Finset ℕ) (w : ℕ → ℂ) (k : ℕ) : ℂ :=
  (neg34 k:ℂ) * ∑ i ∈ J, fieldCoeff s (gridN X i) A B k * gridWave s X w k i

theorem fieldCoeff_off (s : Sector) {N k : ℕ} (a b : ℕ) (hk : k ∉ rootRange N) :
    fieldCoeff s N a b k = 0 := by
  refine sum_eq_zero fun n hn => ?_
  exact ite_eq_right (fun h : validCell s N a b n k => hk h.1)

def gramFactor (X R : ℕ) (D : ℝ) :=
  512*D*((gramHeight X:ℝ)+1)*rootScale X^27*(R:ℝ)

set_option maxRecDepth 3000 in
theorem dense_bin (s : Sector) (A B : ℕ) {X a b : ℕ} {J : Finset ℕ} {w : ℕ → ℂ}
    {D : ℝ} (hX : 16 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hb' : b ≤ endK X)
    (hJ : denseSlice X J) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1) (hD : tauMajorant (8*X) D) :
    (∑ k ∈ Icc a b, ‖dualAtom s X A B J w k‖) ≤ gramFactor X J.card D := by
  have ht := (scale_props hX).1
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hpos (i : ℕ) (hi : i ∈ J) : 0 < gridN X i :=
    lt_of_lt_of_le (by norm_num) (gridN_in hX (hJ.1.1 hi)).1
  have hhi : (a:ℝ) ≤ 16*rootScale X^154 :=
    (Nat.cast_le.mpr (hab.trans hb')).trans (endK_bounds hX).1
  by_cases h : rootScale X^108 ≤ 4*(a:ℝ)
  swap
  · have hz (k : ℕ) (hk : k ∈ Icc a b) : ‖dualAtom s X A B J w k‖ = 0 := by
      have h0 (i : ℕ) (hi : i ∈ J) : k ∉ rootRange (gridN X i) := by
        intro hk'
        have h1 := (rootRange_bound hX (hJ.1.1 hi) hk').2
        have h2 : (k:ℝ) ≤ 2*a := by exact_mod_cast (mem_Icc.mp hk).2.trans hb
        exact h (by linarith only [h1,h2])
      have h3 : (∑ i ∈ J, fieldCoeff s (gridN X i) A B k * gridWave s X w k i) = 0 :=
        sum_eq_zero fun i hi => by rw [fieldCoeff_off s _ _ (h0 i hi),zero_mul]
      rw [dualAtom,h3,mul_zero,norm_zero]
    rw [sum_eq_zero hz]
    unfold gramFactor;positivity
  calc
    _ ≤ ∑ k ∈ Icc a b, (2*D)*(neg34 k*peak J (gridWave s X w k)) := by
      refine sum_le_sum fun k hk => ?_
      have hk0 : k ≤ 2*(8*X) := by
        have h1 := (mem_Icc.mp hk).2.trans (hb'.trans (endK_bounds hX).2)
        omega
      have hp : 0 ≤ peak J (gridWave s X w k) := norm_nonneg _
      have hm := (field_peak s A B k J (gridN X) hpos (gridN_mono X) (gridWave s X w k)).trans
        (mul_le_mul_of_nonneg_right (hD.2 k hk0) (by positivity))
      rw [dualAtom,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (neg34_nn k)]
      exact (mul_le_mul_of_nonneg_left hm (neg34_nn k)).trans_eq (by ring)
    _ ≤ _ := by
      rw [←mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (dense_peak_sum s hX ha hab hb ⟨h,hhi⟩ hJ hw) (by positivity)).trans_eq ?_
      unfold gramFactor;ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RidgeCount2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def envelope (s : Sector) (N : ℕ) : ℂ :=
  (((64 / den s)^((1:ℝ)/4) * (N:ℝ)^((1:ℝ)/4):ℝ):ℂ) * fresnel (stretch N)

theorem radial_split (s : Sector) (N k : ℕ) :
    radBase s N k = (neg34 k:ℂ)*envelope s N*e (rootCoord s N*Real.sqrt k) := by
  have hp : Real.sqrt ((N:ℝ)*k/den s) = rootCoord s N*Real.sqrt k := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    unfold rootCoord
    ring
  rw [radBase,hp]
  unfold neg34 envelope radScale
  push_cast;ring

def phaseCeiling (X : ℕ) := 48 * rootScale X^104

theorem envelope_bound (s : Sector) {X i : ℕ} (hX : 16 ≤ X) (hi : i ∈ hotGrid X) :
    ‖envelope s (gridN X i)‖ ≤ phaseCeiling X := by
  have h := radBase_le s (gridN X i) 1
  rw [radial_split,norm_mul,norm_mul,norm_e,show neg34 1 = 1 by simp [neg34]] at h
  simp only [Complex.ofReal_one,norm_one,one_mul,mul_one,Nat.cast_one,Real.one_rpow,div_one] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (scale_grid hX hi).2.2.1 (by norm_num)).trans_eq
    (by unfold phaseCeiling;ring))

def phaseSigner (z : ℂ) := star z/(‖z‖:ℂ)

theorem phaseSigner_norm (z : ℂ) : ‖phaseSigner z‖ ≤ 1 := by
  rw [phaseSigner,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  by_cases h : z=0
  · simp [h]
  rw [div_self (norm_ne_zero_iff.mpr h)]

theorem phaseSigner_value (z : ℂ) : phaseSigner z*z = (‖z‖:ℂ) := by
  by_cases h : z=0
  · simp [h]
  have hn : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  rw [phaseSigner,div_mul_eq_mul_div,mul_comm]
  change z*(starRingEnd ℂ) z/_=_
  rw [Complex.mul_conj',pow_two,mul_div_cancel_right₀ _ hn]

def fieldSigner (s : Sector) (X A B i : ℕ) : ℂ :=
  phaseSigner (fieldWave s (gridN X i) A B) * envelope s (gridN X i)/(phaseCeiling X:ℂ)

set_option maxRecDepth 3000 in
theorem fieldSigner_norm (s : Sector) (A B : ℕ) {X i : ℕ} (hX : 16 ≤ X)
    (hi : i ∈ hotGrid X) : ‖fieldSigner s X A B i‖ ≤ 1 := by
  have ht := (scale_props hX).1
  have hp : 0 < phaseCeiling X := by unfold phaseCeiling;positivity
  rw [fieldSigner,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    div_le_one hp]
  exact (mul_le_of_le_one_left (norm_nonneg _) (phaseSigner_norm _)).trans
    (envelope_bound s hX hi)

theorem field_linear (s : Sector) (A B : ℕ) {X i : ℕ} (hX : 16 ≤ X)
    (hi : i ∈ hotGrid X) :
    (‖fieldWave s (gridN X i) A B‖:ℂ) =
      (phaseCeiling X:ℂ) * ∑ k ∈ Icc 1 (endK X), (neg34 k:ℂ) *
        (fieldCoeff s (gridN X i) A B k * gridWave s X (fieldSigner s X A B) k i) := by
  let N := gridN X i
  let c := phaseSigner (fieldWave s N A B)
  have ht := (scale_props hX).1
  have hp : (phaseCeiling X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by unfold phaseCeiling;positivity)
  have h0 : fieldWave s N A B =
      ∑ k ∈ Icc 1 (endK X), radBase s N k * fieldCoeff s N A B k := by
    refine sum_subset (fun k hk => (rootRange_bound hX hi hk).1) ?_
    exact fun k _ hk => by change radBase s N k * fieldCoeff s N A B k = 0;rw [fieldCoeff_off s A B hk,mul_zero]
  rw [←phaseSigner_value]
  change c*fieldWave s N A B = _
  rw [h0,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [radial_split,gridWave,fieldSigner]
  change c*((neg34 k:ℂ)*envelope s N*e (rootCoord s N*Real.sqrt k)*fieldCoeff s N A B k) =
    (phaseCeiling X:ℂ)*((neg34 k:ℂ)*(fieldCoeff s N A B k*
    (c*envelope s N/(phaseCeiling X:ℂ)*e (rootCoord s N*Real.sqrt k))))
  field_simp

theorem field_linear_sum (s : Sector) (A B : ℕ) {X : ℕ} {J : Finset ℕ}
    (hX : 16 ≤ X) (hJ : J ⊆ hotGrid X) :
    (∑ i ∈ J, ‖fieldWave s (gridN X i) A B‖) ≤
      phaseCeiling X * ∑ k ∈ Icc 1 (endK X), ‖dualAtom s X A B J (fieldSigner s X A B) k‖ := by
  have ht := (scale_props hX).1
  have hp : 0 ≤ phaseCeiling X := by unfold phaseCeiling;positivity
  have h : ((∑ i ∈ J, ‖fieldWave s (gridN X i) A B‖:ℝ):ℂ) =
      (phaseCeiling X:ℂ) * ∑ k ∈ Icc 1 (endK X), dualAtom s X A B J (fieldSigner s X A B) k := by
    rw [Complex.ofReal_sum,sum_congr rfl (fun i hi => field_linear s A B hX (hJ hi)),
      ← mul_sum,sum_comm]
    congr 1
    exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
  have hh := congrArg (fun z:ℂ => ‖z‖) h
  rw [norm_mul,Complex.norm_real (phaseCeiling X),Real.norm_eq_abs,abs_of_nonneg hp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at hh
  exact hh.le.trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp)

def layerCount (X : ℕ) : ℝ := (Nat.log 2 (16*X):ℝ)+1
def oneFieldCost (X : ℕ) (D : ℝ) : ℝ :=
  24576*D*((gramHeight X:ℝ)+1)*layerCount X*U X

theorem dense_field (s : Sector) (A B : ℕ) {X : ℕ} {J : Finset ℕ} {D : ℝ}
    (hX : 16 ≤ X) (hJ : denseSlice X J) (hD : tauMajorant (8*X) D) :
    (∑ i ∈ J, ‖fieldWave s (gridN X i) A B‖) ≤ oneFieldCost X D*J.card := by
  let f := fun k => ‖dualAtom s X A B J (fieldSigner s X A B) k‖
  let C := gramFactor X J.card D
  have ht := (scale_props hX).1
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hc : 0 ≤ C := by unfold C gramFactor;positivity
  have hbin (i b : ℕ) (he : b = endK X/2^i) (hb : 1 ≤ b) :
      |∑ k ∈ Icc (b/2+1) b, f k| ≤ C := by
    have hb' : b ≤ endK X := he.le.trans (Nat.div_le_self _ _)
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    exact dense_bin s A B hX (by omega) (by omega) (by omega) hb' hJ
      (fun i hi => fieldSigner_norm s A B hX (hJ.1.1 hi)) hD
  have hsum := canonical_blocks f hc (endK X) (endK X) ⟨0,by simp⟩ hbin
  have hL : (Nat.log 2 (endK X):ℝ)+1 ≤ layerCount X := add_le_add
    (by exact_mod_cast Nat.log_mono_right (b:=2) (endK_bounds hX).2) le_rfl
  have h1 := ((le_abs_self _).trans hsum).trans (mul_le_mul_of_nonneg_left hL hc)
  refine ((field_linear_sum s A B hX hJ.1.1).trans (mul_le_mul_of_nonneg_left h1
    (by unfold phaseCeiling;positivity))).trans_eq ?_
  unfold phaseCeiling C gramFactor oneFieldCost
  rw [←(scale_props hX).2.2.1]
  ring


theorem dense_panel (s : Sector) {X : ℕ} {J : Finset ℕ} {D : ℝ}
    (hX : 16 ≤ X) (hJ : denseSlice X J) (hD : tauMajorant (8*X) D) :
    (∑ i ∈ J, |fixedPanel s X (gridN X i)|) ≤ layerCount X*oneFieldCost X D*J.card := by
  have hc : ((commonBlocks X).card:ℝ) ≤ layerCount X := by
    have ht : (4*X).sqrt ≤ 16*X := (Nat.sqrt_le_self _).trans (by omega)
    unfold commonBlocks layerCount
    exact_mod_cast (skeleton_card _).trans (Nat.add_le_add_right (Nat.log_mono_right ht) 1)
  have hd : 0 ≤ D := le_trans (by norm_num) hD.1
  have hf : 0 ≤ oneFieldCost X D := by unfold oneFieldCost layerCount U;positivity
  calc
    _ ≤ ∑ i ∈ J, ∑ b ∈ commonBlocks X, ‖fieldWave s (gridN X i) (b/2+1) b‖ := by
      refine sum_le_sum fun i _ => ?_
      unfold fixedPanel panel
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => Complex.abs_im_le_norm _)
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum (fun b _ => dense_field s (b/2+1) b hX hJ hD)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

def cliff (X : ℕ) (D : ℝ) := 18*layerCount X*oneFieldCost X D

theorem dense_both {X : ℕ} {J : Finset ℕ} {D : ℝ}
    (hX : 16 ≤ X) (hJ : denseSlice X J) (hD : tauMajorant (8*X) D) :
    (∑ i ∈ J, bothFields X (gridN X i)) ≤ cliff X D * J.card := by
  let W := fun (s : Sector) i => |fixedPanel s X (gridN X i)|
  have hdom (i : ℕ) : bothFields X (gridN X i) ≤
      4*(W 1 i + W 3 i + W 4 i + W 2 i)+2*W 0 i := by
    have h0 := abs_nonneg (fixedPanel 0 X (gridN X i))
    have h1 := le_abs_self (fixedPanel 1 X (gridN X i))
    have h1' := neg_le_abs (fixedPanel 1 X (gridN X i))
    have h3 := le_abs_self (fixedPanel 3 X (gridN X i))
    have h3' := neg_le_abs (fixedPanel 3 X (gridN X i))
    have h2 := le_abs_self (fixedPanel 2 X (gridN X i))
    have h2' := neg_le_abs (fixedPanel 2 X (gridN X i))
    have h4 := le_abs_self (fixedPanel 4 X (gridN X i))
    have h4' := neg_le_abs (fixedPanel 4 X (gridN X i))
    unfold bothFields circleField divisorField W
    apply max_le
    · rw [abs_le];constructor <;> linarith
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  refine (sum_le_sum (fun i (_:i∈J) => hdom i)).trans ?_
  simp only [sum_add_distrib,←mul_sum]
  unfold W cliff
  linarith only [dense_panel 0 hX hJ hD,dense_panel 1 hX hJ hD,dense_panel 2 hX hJ hD,
    dense_panel 3 hX hJ hD,dense_panel 4 hX hJ hD]

def shelfDivisor (X : ℕ) : ℝ := (((Icc 0 (16*X)).sup (fun k => k.divisors.card):ℕ):ℝ)+16

theorem shelfDivisor_spec (X : ℕ) : tauMajorant (8*X) (shelfDivisor X) := by
  unfold shelfDivisor
  refine ⟨le_add_of_nonneg_left (by positivity),fun k hk => ?_⟩
  have h : k ∈ Icc 0 (16*X) := mem_Icc.mpr ⟨by omega,by omega⟩
  exact le_trans (Nat.cast_le.mpr (le_sup (f:=fun m => m.divisors.card) h))
    (le_add_of_nonneg_right (by norm_num))

def ridge (X : ℕ) := (hotGrid X).filter fun i =>
  cliff X (shelfDivisor X) < bothFields X (gridN X i)

theorem narrow_ridge {X : ℕ} {J : Finset ℕ} (hX : 16 ≤ X)
    (hJ : J ⊆ ridge X) (h : narrow X J) :
    (J.card:ℝ) < rootScale X^23*logShelf X := by
  by_contra! hc
  have hh : denseSlice X J := ⟨h,hc⟩
  have ht := (scale_props hX).1
  have hl := logShelf_ge hX
  have hj : 0 < (J.card:ℝ) := lt_of_lt_of_le (by positivity) hc
  have hn : J.Nonempty := card_pos.mp (by exact_mod_cast hj)
  have hlt : (∑ _i ∈ J, cliff X (shelfDivisor X)) < ∑ i ∈ J, bothFields X (gridN X i) :=
    sum_lt_sum_of_nonempty hn fun i hi => (mem_filter.mp (hJ hi)).2
  rw [sum_const,nsmul_eq_mul,mul_comm] at hlt
  exact (not_lt.mpr (dense_both hX hh (shelfDivisor_spec X))) hlt


def ridgeSlice (X i : ℕ) := ⌊(i:ℝ)/rootScale X^239⌋₊
def sliceLimit (X : ℕ) := ⌊8*rootScale X^46⌋₊

theorem sliceBound {X i : ℕ} (hX : 16 ≤ X) (hi : i ∈ hotGrid X) :
    ridgeSlice X i ≤ sliceLimit X := by
  have ht := (scale_props hX).1
  have hmesh := (mesh_bounds hX).2.2.2
  rw [← (scale_props hX).2.2.1] at hmesh
  have hN : (i:ℝ)*mesh X ≤ 4*X := by
    exact_mod_cast (show i*mesh X ≤ 4*X from (gridN_in hX hi).2.2.1)
  have h : (i:ℝ) ≤ 8*rootScale X^285 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<rootScale X^131)
    calc
      _ ≤ (i:ℝ)*(2*mesh X) := mul_le_mul_of_nonneg_left hmesh (by positivity)
      _ ≤ 8*X := by linarith only [hN]
      _ = _ := by rw [←(scale_props hX).2.1];ring
  refine Nat.floor_mono ((div_le_iff₀ (by positivity : 0<rootScale X^239)).mpr ?_)
  exact h.trans_eq (by ring)

set_option maxRecDepth 3000 in
theorem sliceNarrow {X i j : ℕ} (hX : 16 ≤ X) (h : ridgeSlice X i = ridgeSlice X j) :
    |(i:ℝ)-j| ≤ rootScale X^239 := by
  have ht := (scale_props hX).1
  have hpos : 0 < rootScale X^239 := by positivity
  have hi := (Nat.lt_floor_add_one ((i:ℝ)/rootScale X^239))
  have hj := (Nat.lt_floor_add_one ((j:ℝ)/rootScale X^239))
  have hi' := Nat.floor_le (by positivity : 0 ≤ (i:ℝ)/rootScale X^239)
  have hj' := Nat.floor_le (by positivity : 0 ≤ (j:ℝ)/rootScale X^239)
  unfold ridgeSlice at h
  rw [h] at hi hi'
  rw [div_lt_iff₀ hpos] at hi hj
  rw [le_div_iff₀ hpos] at hi' hj'
  rw [abs_le]
  constructor <;> linarith only [hi,hj,hi',hj']

theorem ridge_count {X : ℕ} (hX : 16 ≤ X) :
    ((ridge X).card:ℝ) ≤ 9*(X:ℝ)^((69:ℝ)/416)*(1+Real.log (4*X)) := by
  let P := Icc 0 (sliceLimit X)
  let R := fun z => (ridge X).filter (fun i => ridgeSlice X i = z)
  have ht := (scale_props hX).1
  have hl := logShelf_ge hX
  have hs : ridge X ⊆ hotGrid X := filter_subset _ _
  have hc (z : ℕ) : ((R z).card:ℝ) ≤ rootScale X^23 * logShelf X := by
    have h1 : R z ⊆ ridge X := filter_subset _ _
    refine (narrow_ridge hX h1 ⟨h1.trans hs,?_⟩).le
    intro i hi j hj
    exact sliceNarrow hX ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hp : (P.card:ℝ) ≤ 9*rootScale X^46 := by
    unfold P
    rw [Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    have h0 : (sliceLimit X:ℝ) ≤ 8*rootScale X^46 := Nat.floor_le (by positivity)
    linarith only [one_le_pow₀ ht (n:=46),h0]
  have hr : ((ridge X).card:ℝ) = ∑ z ∈ P, ((R z).card:ℝ) := by
    have h := sum_fiberwise_of_maps_to (s:=ridge X) (t:=P) (g:=ridgeSlice X)
      (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _,sliceBound hX (hs hi)⟩) (fun _ => (1:ℝ))
    simpa [R] using h.symm
  rw [hr]
  refine (sum_le_sum (fun z (_:z ∈ P) => hc z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
  have h69 : rootScale X^69 = (X:ℝ)^((69:ℝ)/416) := by rw [rootScale_pow];norm_num
  rw [←h69]
  unfold logShelf
  ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- RidgeComplete2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem shelf_subpower {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      shelfDivisor X ≤ C*(16*(X:ℝ))^δ := by
  obtain ⟨C,hC,h⟩ := divisor_subpower hd
  have h0 : 0 ≤ C := by linarith
  refine ⟨C+16,by positivity,fun X hX => ?_⟩
  let K := Icc 0 (16*X)
  let t := fun k : ℕ => k.divisors.card
  have h1 : ((K.sup t:ℕ):ℝ) ≤ C*(16*(X:ℝ))^δ := by
    obtain ⟨m,hm,he⟩ := exists_max_image K t ⟨0,mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩⟩
    have hs : K.sup t ≤ t m := Finset.sup_le he
    refine (Nat.cast_le.mpr hs).trans ((h m).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (mem_Icc.mp hm).2) hd.le) h0
  have hx : (1:ℝ) ≤ 16*X := by
    have h : (16:ℝ) ≤ X := by exact_mod_cast hX
    linarith
  rw [add_mul]
  exact add_le_add h1 (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hx hd.le))

theorem layer_subpower {δ : ℝ} (hd : 0 < δ) {X : ℕ} (hX : 16 ≤ X) :
    layerCount X ≤ (2/Real.log 2/δ)*(16*(X:ℝ))^δ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : layerCount X ≤ 2/Real.log 2*Real.log (16*(X:ℝ)) := by
    simpa only [layerCount,Nat.cast_mul,Nat.cast_ofNat] using
      natLog_add_one_le (16*X) (16*X) (by omega) le_rfl
  exact (h.trans (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hd)
    (by positivity))).trans_eq (by ring)

theorem gramHeight_le (X : ℕ) : (gramHeight X:ℝ)+1 ≤ 2*layerCount X := by
  have h : (Nat.log 2 (4*X):ℝ) ≤ Nat.log 2 (16*X) := by
    exact_mod_cast Nat.log_mono_right (b:=2) (by omega : 4*X ≤ 16*X)
  unfold gramHeight layerCount
  push_cast
  linarith [show 0 ≤ (Nat.log 2 (16*X):ℝ) by positivity]

theorem cliff_subpower {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X → ∀ i ∈ hotGrid X,
      cliff X (shelfDivisor X) ≤ C*((gridN X i:ℕ):ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := ε/4
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨C,hC,hc⟩ := shelf_subpower hd
  let L := 2/Real.log 2/δ
  have hL : 0<L := by
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold L; positivity
  let A := 884736*C*L^3*(16:ℝ)^ε
  have hA : 0<A := by unfold A;positivity
  refine ⟨A*2^(((131:ℝ)/416)+ε),by positivity,fun X hX i hi => ?_⟩
  have hx : (0:ℝ)<X := by positivity
  let V := (16*(X:ℝ))^δ
  have hv : 0<V := by unfold V;positivity
  have h1 := hc X hX
  have h2 : layerCount X ≤ L*V := layer_subpower hd hX
  have h3 := (gramHeight_le X).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h4 : 0 ≤ layerCount X := by unfold layerCount;positivity
  have hu : 0 ≤ U X := by unfold U;positivity
  have hs : 0 ≤ shelfDivisor X := le_trans (by norm_num) (shelfDivisor_spec X).1
  have heq : V^4 = (16:ℝ)^ε * (X:ℝ)^ε := by
    unfold V
    rw [←Real.rpow_mul_natCast (by positivity),show δ*↑(4:ℕ)=ε by unfold δ;push_cast;ring,
      Real.mul_rpow (by norm_num) hx.le]
  calc
    _ = 442368*shelfDivisor X*((gramHeight X:ℝ)+1)*(layerCount X)^2*U X := by
      unfold cliff oneFieldCost;ring
    _ ≤ 442368*(C*V)*(2*(L*V))*(L*V)^2*U X := by
      gcongr
    _ = A*(X:ℝ)^(((131:ℝ)/416)+ε) := by
      rw [Real.rpow_add hx]
      unfold A U
      calc
        _ = 884736*C*L^3*(V^4)*(X:ℝ)^((131:ℝ)/416) := by ring
        _ = _ := by rw [heq];ring
    _ ≤ A*(2*(gridN X i:ℝ))^(((131:ℝ)/416)+ε) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le
        (by exact_mod_cast (gridN_in hX hi).2.1) (by positivity)) hA.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)];unfold A;ring

def RidgeControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 23/1248 → ∃ C : ℝ, 0 < C ∧
    ∀ m X : ℕ, X = 2^m → 16 ≤ X → ∀ i ∈ ridge X,
      bothFields X (gridN X i) ≤ C*((gridN X i:ℕ):ℝ)^(((131:ℝ)/416)+ε)

theorem frozen_iff_ridge : Frozen ↔ RidgeControl := by
  rw [frozen_iff_field_grid]
  constructor
  · intro h ε he hw
    obtain ⟨C,hC,hc⟩ := h ε he hw
    exact ⟨C,hC,fun m X hx hX i hi => hc m X hx hX i (mem_filter.mp hi).1⟩
  intro h ε he hw
  obtain ⟨C,hC,hc⟩ := h ε he hw
  obtain ⟨B,hB,hb⟩ := cliff_subpower he
  refine ⟨max B C,lt_of_lt_of_le hC (le_max_right _ _),fun m X hx hX i hi => ?_⟩
  by_cases h : cliff X (shelfDivisor X) < bothFields X (gridN X i)
  · exact (hc m X hx hX i (mem_filter.mpr ⟨hi,h⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact ((le_of_not_gt h).trans (hb X hX i hi)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
