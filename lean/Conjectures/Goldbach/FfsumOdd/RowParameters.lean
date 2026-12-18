import Conjectures.Goldbach.FfsumOdd.Inserted
import Conjectures.Goldbach.FfsumOdd.GateRatios
import Conjectures.Goldbach.FfsumOdd.UnitWindows
import Conjectures.Goldbach.FfsumOdd.RegularData
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.DirectionMean
import Conjectures.Goldbach.FfsumOdd.RoughTools

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFRowParameters in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFQualifier

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical
variable {E J F P R A C : Poly} {a T b t : ℕ}

def good (F E J P R : Poly) (a T b t : ℕ) (A C : Poly) : Prop :=
  accept E J P R a C ∧ IsCoprime (P*R) A ∧ IsCoprime (P*R) C ∧
    regular F (wronskian (E*P) (C*R)) (wronskian (J*P) (A*R)) T b t

theorem same_unit {Y Z B : Poly} (h : B ∣ Z-Y) :
    IsCoprime B Y ↔ IsCoprime B Z := by
  constructor
  · intro hc
    exact (isCoprime_transfer hc.symm (by simpa using dvd_neg.mpr h)).symm
  · exact fun hc => (isCoprime_transfer hc.symm h).symm

theorem good_shift (F E J P R A C z : Poly) (a T b t : ℕ) :
    good F E J P R a T b t (A+J*P*R^(𝓹-1)*z^𝓹) (C-E*P*R^(𝓹-1)*z^𝓹) ↔
      good F E J P R a T b t A C := by
  have ht := wronskian_row_translate E J (A*R) (C*R) P (R*z)
  have hC := same_unit (Y := C) (Z := C-E*P*R^(𝓹-1)*z^𝓹)
    (show P*R ∣ C-E*P*R^(𝓹-1)*z^𝓹-C from ⟨-E*polar R*z^𝓹,by rw [← polar_mul]; ring⟩)
  have hA := same_unit (Y := A) (Z := A+J*P*R^(𝓹-1)*z^𝓹)
    (show P*R ∣ A+J*P*R^(𝓹-1)*z^𝓹-A from ⟨J*polar R*z^𝓹,by rw [← polar_mul]; ring⟩)
  unfold good accept
  rw [show (A+J*P*R^(𝓹-1)*z^𝓹)*R=A*R+J*(P*(R*z)^𝓹) by rw [mul_pow,← pow_pred R]; ring,
    show (C-E*P*R^(𝓹-1)*z^𝓹)*R=C*R-E*(P*(R*z)^𝓹) by rw [mul_pow,← pow_pred R]; ring,ht.1,ht.2,hC,hA]

theorem good_units (hf : IsCoprime J F) (he : E*A+J*C=F) (hj : Squarefree J)
    (hp : Squarefree P) (hr : Squarefree R) (hc : IsCoprime P R)
    (h : accept E J P R a C) (ha : IsCoprime (P*R) A) (hd : IsCoprime (P*R) C) :
    IsCoprime (wronskian (E*P) (C*R)) (E*P*R) ∧
    IsCoprime (wronskian (J*P) (A*R)) (J*P*R) := by
  have hue := (IsCoprime.mul_right_iff.mp h.2.1).1.symm
  have huj := (IsCoprime.mul_right_iff.mp h.2.1).2.symm
  have hup := (IsCoprime.mul_right_iff.mp h.1).2.symm
  have hA := isCoprime_transfer hf.symm (show J ∣ F-E*A by rw [← he,add_sub_cancel_left]; exact dvd_mul_right _ _)
  have hj' := (IsCoprime.mul_left_iff.mp hA).2
  have ha' := IsCoprime.mul_right_iff.mp ha.symm
  exact ⟨selected_unit hr (hue.mul_left hc) (IsCoprime.mul_right_iff.mp hd.symm).2 h.2.2.1,
    Critical.critical_unit (squarefree_mul_iff.mpr ⟨hup.isRelPrime,hj,hp⟩) hr
      (huj.mul_left hc) ((hj'.mul_right ha'.1).mul_right ha'.2)⟩

end Pick

end
end OddGoldbach

end FFQualifier

section FFAffineMiss

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical UniqueFactorizationMonoid

variable {B V P : Poly} {m y : ℕ}

theorem affine_prime_miss (hp : P.Monic) (hc : IsCoprime P V) (hd : P.natDegree ≤ m)
    (X : Poly) :
    ((vectors m).filter fun x => P ∣ X+V*x).card ≤ 𝓺^(m-P.natDegree) := by
  let T := (vectors m).filter fun x => P ∣ X+V*x
  by_cases h : T.Nonempty
  · obtain ⟨t,ht⟩ := h
    obtain ⟨ht,hdv⟩ := mem_filter.mp ht
    rw [← shifts_card hp.ne_zero hd]
    apply card_le_card_of_injOn (fun x => x-t)
    · intro x hx
      obtain ⟨hx,hdx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨vector_sub hx ht,hc.dvd_of_dvd_mul_left ?_⟩
      rw [show V*(x-t)=X+V*x-(X+V*t) by ring]
      exact dvd_sub hdx hdv
    · intro x _ x' _ he
      exact sub_left_inj.mp he
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem affine_miss (hb : B.Monic) (hr : rough y B) (hc : IsCoprime B V)
    (hd : B.natDegree ≤ m) (X : Poly) :
    ((vectors m).filter fun x => ¬IsCoprime B (X+V*x)).card ≤ B.natDegree * 𝓺^(m-y) := by
  have hs : ((vectors m).filter fun x => ¬IsCoprime B (X+V*x)) ⊆
      (factors B).biUnion fun P => (vectors m).filter (fun x => P ∣ X+V*x) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨P,hP,hp⟩ := shared_factor hb he
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨hx,hp⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 𝓺^(m-y)) ?_).trans ?_
  · intro P hp
    obtain ⟨hm,hi,hP⟩ := (mem_factors hb.ne_zero).mp hp
    have hy : y < P.natDegree := lt_of_not_ge fun he => hr P (mem_primeSet.mpr ⟨hm,hi,he⟩) hP
    exact (affine_prime_miss hm (hc.of_isCoprime_of_dvd_left hP)
      ((natDegree_le_of_dvd hP hb.ne_zero).trans hd) X).trans
        (Nat.pow_le_pow_right order_pos (by omega))
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _
      ((Multiset.toFinset_card_le _).trans (factors_size hb.ne_zero))

theorem affine_miss_minus (hb : B.Monic) (hr : rough y B) (hc : IsCoprime B V)
    (hd : B.natDegree ≤ m) (X : Poly) :
    ((vectors m).filter fun x => ¬IsCoprime B (X-V*x)).card ≤ B.natDegree * 𝓺^(m-y) := by
  simpa only [neg_mul,sub_eq_add_neg] using affine_miss hb hr hc.neg_right hd X

end Pick

end
end OddGoldbach

end FFAffineMiss

section FFBadTrial

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical
variable {E J F P R A C : Poly} {a T b t : ℕ}
variable {m y s r l : ℕ}

structure Control (m y s r T b t l : ℕ) : Prop where
  fuel : b ≤ y
  room : y ≤ m
  positive : 0 < l
  powers : 5*(b+42*l) ≤ T
  start : 1 ≤ t
  total : 6*T ≤ m
  width : s+(𝓹-1)*r+𝓹*T ≤ m
  small : 2*(b*t) ≤ m

def badTrial (F E J P R A C : Poly) (a T b t m : ℕ) : Finset Poly :=
  (vectors m).filter fun x => accept E J P R a (C-E*x) ∧
    ¬good F E J P R a T b t (A+J*x) (C-E*x)

theorem affine_drop {B V : Poly} (hb : B.Monic) (hr : rough y B) (hc : IsCoprime B V)
    (hd : B.natDegree ≤ m) (X : Poly) (h : b ≤ y) (hy : y ≤ m) :
    (𝓺:ℝ)^b*((vectors m).filter fun x => ¬ IsCoprime B (X+V*x)).card ≤
      (𝓺:ℝ)^m*(B.natDegree:ℝ) := by
  apply real_count
  refine (Nat.mul_le_mul_left _ (affine_miss hb hr hc hd X)).trans ?_
  rw [mul_left_comm,← pow_add,mul_comm _ B.natDegree]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right order_pos (by omega))

theorem trial_cost (h : Control m y s r T b t l)
    (hf : F ≠ 0) (hl : F.natDegree ≤ l^4) (he : E.Monic) (hj : J.Monic)
    (hs : Squarefree J) (hc : IsCoprime J F) (hx : E*A+J*C=F)
    (hp : P ∈ primes s) (hr : monicAt r R) (hR : Squarefree R)
    (hpr : IsCoprime P R) (hy : rough y (P*R)) (a : ℕ) :
    (𝓺:ℝ)^b*(badTrial F E J P R A C a T b t m).card ≤
      (𝓺:ℝ)^m*((P*R).natDegree:ℝ) + (𝓺:ℝ)^m*((P*R).natDegree:ℝ) + (𝓺:ℝ)^m*regularCost F E P R C m T t := by
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
  have hh := regular_count he.ne_zero hj.ne_zero hm.ne_zero hr.1.ne_zero hf h.positive hl
    h.powers h.start h.total (by rw [hd,hr.2]; exact h.width) h.small A C
  have hD := hm.mul hr.1
  have hd' : (P*R).natDegree ≤ m := by
    rw [natDegree_mul hm.ne_zero hr.1.ne_zero,hd,hr.2]
    have hh := Nat.le_mul_of_pos_left r (show 0 < 𝓹-1 by have := char_ge; omega)
    have := h.width
    omega
  by_cases hv : IsCoprime (P*R) (E*J)
  · obtain ⟨he',hj'⟩ := IsCoprime.mul_right_iff.mp hv
    have ha := affine_drop hD hy hj' hd' A h.fuel h.room
    have hC := affine_drop hD hy he'.neg_right hd' C h.fuel h.room
    simp only [neg_mul,← sub_eq_add_neg] at hC
    refine triple_count (by positivity) ha hC hh ?_
    intro x hx'
    obtain ⟨hxm,hq,hn⟩ := mem_filter.mp hx'
    by_cases hA : IsCoprime (P*R) (A+J*x)
    · by_cases hC' : IsCoprime (P*R) (C-E*x)
      · refine mem_union_right _ (mem_filter.mpr ⟨hxm,?_⟩)
        obtain ⟨hk,hu⟩ := good_units hc (show E*(A+J*x)+J*(C-E*x)=F by linear_combination hx)
          hs hi.squarefree hR hpr hq hA hC'
        have hne := hi.coprime_iff_not_dvd.mp (IsCoprime.mul_left_iff.mp hq.2.2.1).2
        exact ⟨fun e => hne (e ▸ dvd_zero _),hk,hu,fun hreg => hn ⟨hq,hA,hC',hreg⟩⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxm,hC'⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxm,hA⟩))
  · have hem : badTrial F E J P R A C a T b t m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx'
      have ha := (mem_filter.mp hx').2.1
      exact hv (ha.1.mul_left ha.2.1)
    rw [hem,card_empty,Nat.cast_zero,mul_zero]
    exact add_nonneg (by positivity) (le_trans (by positivity) hh)

end Pick

end
end OddGoldbach

end FFBadTrial

section FFOmitted

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {T b t l m : ℕ} {A C : Poly}

def trial (F E J A C : Poly) (a T b t : ℕ) (w : Poly × (ι → Poly)) (x : Poly) : ℂ :=
  if good F E J w.1 (slotProduct w.2) a T b t (A+J*x) (C-E*x) then 1 else 0

def tested (F E J A C : Poly) (a T b t s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  ∑ w ∈ directions s D, trial F E J A C a T b t w x

theorem tested_bound (F E J A C : Poly) (a T b t s : ℕ) (D : ι → ℕ) (x : Poly) :
    ‖tested F E J A C a T b t s D x‖ ≤ (directions s D).card := by
  refine (norm_sum_le _ _).trans ?_
  rw [← mul_one ((directions s D).card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w _
  unfold trial
  split <;> simp

omit [DecidableEq ι] in
theorem trial_loss (F E J A C : Poly) (a T b t m : ℕ) (w : Poly × (ι → Poly)) :
    (∑ x ∈ vectors m, ‖signal E J C a w x - trial F E J A C a T b t w x‖) =
      ((badTrial F E J w.1 (slotProduct w.2) A C a T b t m).card:ℝ) := by
  rw [badTrial,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold trial signal
  by_cases h : good F E J w.1 (slotProduct w.2) a T b t (A+J*x) (C-E*x)
  · simp [h,h.1]
  · simp only [ite_eq_right h,sub_zero]
    split <;> simp_all

def omitCost (f v s r h m T t : ℕ) : ℝ :=
  2*((s:ℝ)+r) + (((𝓹*v+(𝓹-1)*s+h+r+m+1+(T+1) : ℕ):ℝ) +
    ((t:ℝ)/euler 1)^𝓺 + ((1+2*f : ℕ):ℝ))

theorem omitted (p : Panel D u v s r h j i H U y) (q : Control m y s r T b t l)
    (hf : F ≠ 0) (hl : F.natDegree ≤ l^4)
    (he : monicAt v E) (hj : J.Monic) (hs : Squarefree J)
    (hc : IsCoprime J F) (hx : E*A+J*C=F) (hm : C.natDegree=h) (a : ℕ) :
    (𝓺:ℝ)^b * omission E J C a m s D (tested F E J A C a T b t s D) ≤
      (directions s D).card * ((𝓺:ℝ)^m*omitCost F.natDegree v s r h m T t) := by
  have h₀ : omission E J C a m s D (tested F E J A C a T b t s D) ≤
      ∑ x ∈ vectors m, ∑ w ∈ directions s D, ‖signal E J C a w x - trial F E J A C a T b t w x‖ := by
    refine sum_le_sum fun x _ => ?_
    rw [hit,tested,← sum_sub_distrib]
    exact norm_sum_le _ _
  rw [sum_comm] at h₀
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (𝓺:ℝ)^b)).trans ?_
  rw [mul_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨hp,hw⟩ := mem_product.mp hw
  obtain ⟨hw₁,hw₂⟩ := slot_degree hw
  have hd := hw₂.trans p.length
  have hp' := mem_primes.mp hp
  rw [trial_loss]
  have ht := trial_cost q hf hl he.1 hj hs hc hx hp ⟨hw₁,hd⟩
    (disjoint_square p.distinct hw univ) (p.prime_coprime hp hw).symm
    ((prime_rough hp p.big).mul (slot_rough p.lower hw)) a
  refine ht.trans_eq ?_
  rw [regularCost,sentinelCap,natDegree_mul hp'.1.ne_zero hw₁.ne_zero,
    hp'.2.2,hd,he.2,hm,omitCost]
  push_cast
  ring

end Pick

end
end OddGoldbach

end FFOmitted

section CriticalQuadraticJet

/-!
# 共享临界根的二次检验

分组后可变参数 t 的临界值呈 W + Jt − Ht² − Gt′。
在每个 H、G 不同时为零的素因子处，构造共同的短平移方向 V。
对不整除 G 的素因子，V 取零而 V′ 取单位。
对整除 G 的素因子，V 取单位且二次项非零。
故所有局部试验同时化成至多两个剩余类。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {W J H G Z V x P : Poly} {S : Finset Poly} {m n : ℕ}

/-- 参数 t 允许额外带有任意固定中心 Z。 -/
def quadJet (W J H G Z t : Poly) :=
  W+J*(Z+t)-H*(Z+t)^2-G*derivative (Z+t)

/-- 局部检验不退化的条件。 -/
def livePrime (H G P : Poly) : Prop := ¬P ∣ H ∨ ¬P ∣ G

/-- 在方向 V 上的一次项。 -/
def slope (J H G V x : Poly) := (J-2*H*x)*V-G*derivative V

/-- 扰动的导数项单独保留，其他部分恰为二次式。 -/
theorem quadJet_shift (W J H G Z V x y : Poly) :
    quadJet W J H G Z (x+V*y) =
      quadJet W J H G Z x+slope J H G V (Z+x)*y-(H*V^2)*y^2-G*V*derivative y := by
  unfold quadJet slope
  simp only [map_add,derivative_mul]
  ring

/-- 同时适合全部素因子的方向。 -/
def shortDirection (S : Finset Poly) (G : Poly) := ∏ P ∈ S with ¬P ∣ G, P

/-- 方向次数至多为所有素因子次数的和。 -/
theorem shortDirection_degree (hs : PrimeFamily S) (G : Poly) :
    (shortDirection S G).natDegree ≤ ∑ P ∈ S, P.natDegree := by
  rw [shortDirection,(hs.subset (filter_subset _ _)).degree]
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- 当素因子整除方向时，方向导数为单位。当它不整除方向时，二次项为单位。 -/
theorem shortDirection_live (hs : PrimeFamily S) (hp : P ∈ S) (hl : livePrime H G P)
    (J x : Poly) :
    P ∣ G*shortDirection S G ∧
    livePrime (H*(shortDirection S G)^2) (slope J H G (shortDirection S G) x) P := by
  let T := S.filter (fun Q => ¬Q ∣ G)
  let V := shortDirection S G
  have hi := (hs P hp).2
  by_cases hh : P ∣ G
  · have hcop : IsCoprime P V := by
      refine IsCoprime.prod_right (t := T) (s := fun Q => Q) fun Q hQ => ?_
      obtain ⟨hq,hne⟩ := mem_filter.mp hQ
      exact primes_coprime (hs _ hp) (hs _ hq) (fun he => hne (he ▸ hh))
    have hH := Or.resolve_right hl (not_not_intro hh)
    exact ⟨dvd_mul_of_dvd_left hh _,Or.inl (hi.coprime_iff_not_dvd.mp
      ((hi.coprime_iff_not_dvd.mpr hH).mul_right hcop.pow_right))⟩
  have hd : P ∣ V := dvd_prod_of_mem (s := T) (fun Q => Q) (mem_filter.mpr ⟨hp,hh⟩)
  have hs' : Squarefree V := (hs.subset (filter_subset _ _)).squarefree
  have he : IsCoprime V (derivative V) := PerfectField.separable_iff_squarefree.mpr hs'
  have hg : IsCoprime P (G*derivative V) := (hi.coprime_iff_not_dvd.mpr hh).mul_right
    (he.of_isCoprime_of_dvd_left hd)
  refine ⟨dvd_mul_of_dvd_right hd _,Or.inr ?_⟩
  intro h
  exact hi.coprime_iff_not_dvd.mp hg ((dvd_sub_right (dvd_mul_of_dvd_right hd _)).mp h)

/-- 固定方向后，交叠事件的每个素因子只容许至多两个剩余类。 -/
theorem quadJet_classes (hs : PrimeFamily S) (hl : ∀ P ∈ S, livePrime H G P)
    (W J Z x : Poly) :
    ((vectors (∑ P ∈ S, P.natDegree)).filter fun y => ∀ P ∈ S,
      P ∣ quadJet W J H G Z (x+shortDirection S G*y)).card ≤ 2^S.card := by
  apply two_classes hs (filter_subset _ _) le_rfl
  intro P hp a ha b hb c hc
  obtain ⟨hd,hr⟩ := shortDirection_live hs hp (hl _ hp) J (Z+x)
  let V := shortDirection S G
  have he (y : Poly) (hy : P ∣ quadJet W J H G Z (x+V*y)) :
      P ∣ quadJet W J H G Z x+slope J H G V (Z+x)*y-(H*V^2)*y^2 := by
    rw [quadJet_shift] at hy
    exact (dvd_sub_left (dvd_mul_of_dvd_left hd _)).mp hy
  exact quadratic_three (hs _ hp).2 hr (he a ((mem_filter.mp ha).2 _ hp))
    (he b ((mem_filter.mp hb).2 _ hp)) (he c ((mem_filter.mp hc).2 _ hp))

/-- 联合二次检验的局部权重上界。 -/
theorem quadJet_small (hs : PrimeFamily S) (hl : ∀ P ∈ S, livePrime H G P)
    (hm : 2*(∑ P ∈ S, P.natDegree) ≤ m) (W J Z : Poly) :
    ((groupHit (quadJet W J H G Z) m S).card:ℝ) ≤
      (𝓺:ℝ)^m * ∏ P ∈ S, 2*normRecip P := by
  let V := shortDirection S G
  have hv : V ≠ 0 := (hs.subset (filter_subset _ _)).squarefree.ne_zero
  have h₁ (y) (hy : y ∈ vectors (∑ P ∈ S, P.natDegree)) : V*y ∈ vectors m := by
    apply vector_raise ((vector_mul hv).mpr hy)
    have hd : V.natDegree ≤ ∑ P ∈ S, P.natDegree := shortDirection_degree hs _
    omega
  have hh := shift_count (fun x => ∀ P ∈ S, P ∣ quadJet W J H G Z x)
    (fun y => V*y) h₁ (fun x _ => quadJet_classes hs hl W J Z x)
  rw [prod_mul_distrib,prod_const,hs.recip,hs.degree,mul_one_div,← mul_div_assoc,
    le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast hh

end
end OddGoldbach.Critical

end CriticalQuadraticJet

section CriticalQuadraticLarge

/-!
# 大素因子处的二次检验

只需一次单变量平移。若二次项或一次项非零，沿特征次幂平移，
导数项就固定不变。否则导数项系数非零，改沿 X 乘特征次幂的方向平移。
此时一次项非零，仍然最多排除两组参数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P F W J H G Z : Poly} {m n : ℕ}

/-- 选取统一的零次或一次方向，在任意中心都给出非恒定的二次式。 -/
theorem longDirection_live (hl : livePrime H G P) (J : Poly) :
    ∃ i : ℕ, i ≤ 1 ∧ ∀ x : Poly, livePrime (H*(X^i)^2) (slope J H G (X^i) x) P := by
  by_cases hh : P ∣ H
  · by_cases hj : P ∣ J
    · refine ⟨1,le_rfl,fun x => Or.inr ?_⟩
      have hg : ¬P ∣ G := Or.resolve_left hl (not_not_intro hh)
      rw [slope,pow_one,derivative_X,mul_one]
      have hd : P ∣ J-2*H*x := dvd_sub hj (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _)
      exact (dvd_sub_right (dvd_mul_of_dvd_left hd _)).not.mpr hg
    · refine ⟨0,by decide,fun x => Or.inr ?_⟩
      rw [slope,pow_zero,derivative_one,mul_zero,sub_zero,mul_one]
      exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _)).not.mpr hj
  · exact ⟨0,by decide,fun _ => Or.inl (by simpa using hh)⟩

/-- 大素因子上的二次试验。 -/
theorem quadJet_large (hi : Irreducible P) (hl : livePrime H G P) (hd : n ≤ P.natDegree)
    (hm : 𝓹*n ≤ m) (W J Z : Poly) :
    𝓺^n * ((vectors m).filter fun x => P ∣ quadJet W J H G Z x).card ≤ 𝓺^m * 2 := by
  obtain ⟨i,hi',hs⟩ := longDirection_live hl J
  have hg (y) (hy : y ∈ vectors n) : (X : Poly)^i*y^𝓹 ∈ vectors m := by
    simpa only [one_mul] using cube_step (V := 1) hy (show i ≤ 2 by omega)
      (by rw [natDegree_one]; omega : (1:Poly).natDegree+𝓹*n ≤ m)
  apply shift_count _ (fun y => X^i*y^𝓹) hg
  intro x _
  apply two_cube_classes hi (filter_subset _ _) hd
  intro a ha b hb c hc
  have he (y : Poly) (hy : P ∣ quadJet W J H G Z (x+X^i*y^𝓹)) :
      P ∣ quadJet W J H G Z x+slope J H G (X^i) (Z+x)*y^𝓹-(H*(X^i)^2)*(y^𝓹)^2 := by
    rwa [quadJet_shift,derivative_flat,mul_zero,sub_zero] at hy
  exact quadratic_three hi (hs (Z+x)) (he a (mem_filter.mp ha).2)
    (he b (mem_filter.mp hb).2) (he c (mem_filter.mp hc).2)

/-- 共享根的两种局部上界同时成立。 -/
theorem quadJet_collision (hf : F ≠ 0) (hm : 4*n+𝓹*n ≤ m) (W J H G Z : Poly) :
    Collision F (livePrime H G) (quadJet W J H G Z) m n := by
  constructor
  · intro T ht hl hd
    exact quadJet_small ((factor_family hf).subset ht) hl (by omega) W J Z
  · intro P hp hl hn
    exact quadJet_large (factor_family hf _ hp).2 hl hn (by omega) W J Z

end
end OddGoldbach.Critical

end CriticalQuadraticLarge

section CriticalSharedRoot

/-!
# 同一组内两行的共享根

分组后 E=E₀+Jt，C=C₀−At，且 E₀A+JC₀=F。
将临界多项式按 t 展开得到二次检验。不能使用检验的素因子同时整除
目标 F 与另一侧的临界多项式 H，它们已由固定目标的正则性条件控制。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {K G F E J A C D R : Poly} {m n v b : ℕ}

/-- 同组内取参数 t 后的第一个临界多项式。 -/
def crossing (E C J A D R t : Poly) :=
  wronskian ((E+J*t)*D) ((C-A*t)*R)

/-- 朗斯基行列式的精确二次展开。 -/
theorem crossing_eq (hf : E*A+J*C=F) (D R Z x : Poly) :
    crossing E C J A D R (Z+x) = quadJet (wronskian (E*D) (C*R))
      (wronskian (J*D) (C*R)-wronskian (E*D) (A*R))
      (wronskian (J*D) (A*R)) (D*R*F) Z x := by
  rw [← hf]
  unfold crossing wronskian quadJet Polynomial.wronskian
  simp only [map_sub,map_add,derivative_mul]
  ring

/-- 把不适合二次检验的共享素因子归入 F 与 H 的公共部分。 -/
theorem common_split (hk : K ≠ 0) (hf : F ≠ 0) (hc : IsCoprime K G) (H X : Poly) :
    commonMass K X ≤ commonMass F H +
      ∑ P ∈ overlap K (livePrime H (G*F)) X, P.natDegree := by
  rw [commonMass,commonMass,degreeMass_eq,degreeMass_eq]
  rw [← sum_union_inter]
  refine le_trans (sum_le_sum_of_subset ?_) (Nat.le_add_right _ _)
  intro P hp
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  by_cases hl : livePrime H (G*F) P
  · exact mem_union_right _ (mem_filter.mpr ⟨hp,hl,hx⟩)
  unfold livePrime at hl
  push Not at hl
  obtain ⟨hm,hi,hp⟩ := (mem_factors hk).mp hp
  have hpf := (hc.of_isCoprime_of_dvd_left hp).dvd_of_dvd_mul_left hl.2
  exact mem_union_left _ (mem_filter.mpr ⟨(mem_factors hf).mpr ⟨hm,hi,hpf⟩,hl.1⟩)

/-- 用一个低次窗口容纳全部首一参数，排除共享次数超过 2n 的样本。 -/
theorem crossing_count (he : E*A+J*C=F) (hf : F ≠ 0)
    (hk : K ≠ 0) (hc : IsCoprime K (D*R))
    (hh : commonMass F (wronskian (J*D) (A*R)) ≤ n)
    (hd : K.natDegree ≤ v^4) (hv : 0 < v) (hn : 5*(b+42*v) ≤ n) (hm : 4*n+𝓹*n ≤ m) :
    𝓺^b * ((monics m).filter fun t => 2*n < commonMass K (crossing E C J A D R t)).card ≤
      𝓺^m * (1+2*K.natDegree) := by
  let W := wronskian (E*D) (C*R)
  let L := wronskian (J*D) (C*R)-wronskian (E*D) (A*R)
  let H := wronskian (J*D) (A*R)
  have h := quadJet_collision hk hm W L H (D*R*F) (X^m)
  refine le_trans (Nat.mul_le_mul_left _ ?_) (h.total hk hv hd hn)
  apply card_le_card_of_injOn (fun t => t-X^m)
  · intro t ht
    obtain ⟨ht,hbad⟩ := mem_filter.mp ht
    have hw := common_split hk hf hc H (crossing E C J A D R t)
    have heq : crossing E C J A D R t = quadJet W L H (D*R*F) (X^m) (t-X^m) := by
      have hr := crossing_eq he D R (X^m) (t-X^m)
      rw [show (X:Poly)^m+(t-X^m)=t by abel] at hr
      exact hr
    refine mem_filter.mpr ⟨mem_vectors.mpr (diff_degree (mem_monics.mp ht)
      ⟨monic_X_pow _,natDegree_X_pow _⟩),?_⟩
    rw [← heq]
    change commonMass F H ≤ n at hh
    omega
  · exact fun _ _ _ _ ht => sub_left_inj.mp ht

end
end OddGoldbach.Critical

end CriticalSharedRoot

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFRowParameters in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFRowGroup

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {ι : Type*} {S : Finset ι} {E C : ι → Poly}
    {F J P R A : Poly} {v u Δ : ℕ}

theorem row_group (hv : u+Δ=v) (hj : monicAt u J) (hc : IsCoprime J F)
    (hs : S.Nonempty) (hm : ∀ i ∈ S, monicAt v (E i)) (hi : Set.InjOn E S)
    (he : ∀ i ∈ S, E i * A + J * C i = F) :
    ∃ (B D : Poly) (p : ι → Poly), B*A+J*D=F ∧ Set.InjOn p S ∧
      ∀ i ∈ S, p i ∈ monics Δ ∧ E i = B+J*p i ∧ C i = D-A*p i := by
  obtain ⟨o,ho⟩ := hs
  have hA : IsCoprime J A := (IsCoprime.mul_left_iff.mp
    (isCoprime_transfer hc.symm (show J ∣ F-E o*A by
      rw [← he o ho,add_sub_cancel_left]
      exact dvd_mul_right _ _))).2.symm
  let B := E o-J*X^Δ
  let D := C o+A*X^Δ
  have he₀ : B*A+J*D=F := by
    dsimp only [B,D]
    linear_combination he o ho
  have hex : ∀ i ∈ S, ∃ p ∈ monics Δ, E i=B+J*p ∧ C i=D-A*p := by
    intro i hx
    have hd : J ∣ E i-E o := by
      apply hA.dvd_of_dvd_mul_left
      refine ⟨C o-C i,?_⟩
      linear_combination he i hx - he o ho
    obtain ⟨g,hg⟩ := hd
    have hdeg := diff_degree (hm i hx) (hm o ho)
    rw [hg,small_mul_iff hj.1.ne_zero (by rw [hj.2];omega),hj.2,show v-u=Δ by omega] at hdeg
    refine ⟨X^Δ+g,mem_monics.mpr (monicAt_add (monicAt_x Δ) hdeg),?_,?_⟩
    · dsimp only [B]
      linear_combination hg
    · apply mul_left_cancel₀ hj.1.ne_zero
      dsimp only [D]
      linear_combination he i hx - he o ho - A*hg
  choose! p hp hh using hex
  refine ⟨B,D,p,he₀,?_,fun i hx => ⟨hp i hx,hh i hx⟩⟩
  intro i hx j hy h
  apply hi hx hy
  rw [(hh i hx).1,(hh j hy).1,h]


end Pick

end
end OddGoldbach

end FFRowGroup

section CriticalScreened

/-!
# 带双侧筛和相位的两行估计

第一行正则、两行共享次数不大时，在所有筛余数类上应用符号消去。
对任何其他行对，使用完整筛和的绝对值上界。两种结论付出的
多项式因子相同，且都允许两侧采用不同的素因子截断。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F E E' J D R C C' K K' H : Poly} {w : Finset Poly → ℝ}
  {c y L T d t b k l : ℕ}

/-- 筛模数处第一项平移的斜率为单位。 -/
theorem screen_rough (he : rough y E) (hj : rough y J) (hd : rough y D) (hr : rough y R) :
    rough y (E*(J*D*R^(𝓹-1))) := by
  exact he.mul (tri_rough (hj.mul hd) hr)

/-- 单个带符号筛项的绝对值，不超过截断权本身的绝对值。 -/
theorem screened_le (y L : ℕ) (w : Finset Poly → ℝ) (A B : Poly → Prop)
    (F E J D R X C z : Poly) :
    |screened y L w A B F E J D R X C z| ≤
      |testWeight y L w A B F (E*(X+J*D*R^(𝓹-1)*z^𝓹))| := by
  rw [screened,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mu_le _)

/-- 所有行对都适用的绝对和界。 -/
theorem screened_absolute (hy : 1 ≤ y) (hc : 2*L ≤ c)
    (he : rough y E) (he' : rough y E') (hj : rough y J) (hd : rough y D) (hr : rough y R)
    (hw : ∀ S, |w S| ≤ 1) (A B : Poly → Prop) (F X C C' : Poly) :
    ∑ z ∈ vectors c, |screened y L w A B F E J D R X C z| *
      |screened y L w A B F E' J D R X C' z| ≤ (𝓺:ℝ)^c * screenCost y := by
  refine le_trans ?_ (screen_absolute hy hc (screen_rough he hj hd hr)
    (screen_rough he' hj hd hr) hw A B F X X)
  exact sum_le_sum fun z _ => mul_le_mul (screened_le _ _ _ _ _ _ _ _ _ _ _ _ z)
    (screened_le _ _ _ _ _ _ _ _ _ _ _ _ z) (abs_nonneg _) (abs_nonneg _)

/-- 对例外行对，任意相位下可直接使用绝对和。 -/
theorem screened_trivial (hy : 1 ≤ y) (hc : 2*L ≤ c)
    (he : rough y E) (he' : rough y E') (hj : rough y J) (hd : rough y D) (hr : rough y R)
    (hw : ∀ S, |w S| ≤ 1) (A B : Poly → Prop) (F X C C' : Poly) (f : Frequency) :
    ‖∑ z ∈ vectors c, phase f z * (screened y L w A B F E J D R X C z:ℂ) *
      (screened y L w A B F E' J D R X C' z:ℂ)‖ ≤ (𝓺:ℝ)^c * screenCost y := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact screened_absolute hy hc he he' hj hd hr hw A B F X C C'

/-- 正则行对的带相位双筛估计。仅第一行需要次数预算余量。 -/
theorem screened_cancel (h : SmoothLine (E*D) R C K c d k)
    (h' : SmoothLine (E'*D) R C' K' c d l)
    (hd : 0 < d) (hc : 3*d+2*L ≤ c) (hr : regular F K H T b t)
    (hp : commonMass K K' ≤ 2*T) (hk : 5*T+b*t+2*L < K.natDegree)
    (ht : b*2^(k+l+2) ≤ t) (hy : 1 ≤ y)
    (he : rough y E) (he' : rough y E') (hj : rough y J) (hD : rough y D) (hR : rough y R)
    (hw : ∀ S, |w S| ≤ 1) (A B : Poly → Prop) (X : Poly) (f : Frequency) :
    ‖∑ z ∈ vectors c, phase f z * (screened y L w A B F E J D R X C z:ℂ) *
      (screened y L w A B F E' J D R X C' z:ℂ)‖ ≤ (𝓺:ℝ)^c * screenCost y * (3/(𝓺:ℝ)^b) := by
  have hh := (h.class_bound h' hd hc hr hp hk ht f).screens (by positivity) hy
    (by omega : 2*L ≤ c) (screen_rough he hj hD hR) (screen_rough he' hj hD hR) hw A B F X X
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) ?_)) hh
  apply sum_congr rfl
  intro z _
  rw [screened,screened,signPair,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

end
end OddGoldbach.Critical

end CriticalScreened

section FFGroupCount

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {ι : Type*} {S : Finset ι} {E C : ι → Poly}
    {F J P R A : Poly} {v u Δ : ℕ}

variable {b l T : ℕ}

theorem group_count (hv : u+Δ=v) (hj : monicAt u J) (hc : IsCoprime J F)
    (hm : ∀ i ∈ S, monicAt v (E i)) (hi : Set.InjOn E S)
    (he : ∀ i ∈ S, E i * A + J * C i = F) :
    S.card ≤ 𝓺^Δ := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨B,D,p,_,hin,hp⟩ := row_group hv hj hc h hm hi he
  exact (card_le_card_of_injOn p (t := monics Δ) (fun i hx => (hp i hx).1) hin).trans_eq
    (card_monics _)

theorem group_cross (hv : u+Δ=v) (hj : monicAt u J) (hc : IsCoprime J F)
    (hm : ∀ i ∈ S, monicAt v (E i)) (hi : Set.InjOn E S)
    (he : ∀ i ∈ S, E i * A + J * C i = F) {K : Poly}
    (hf : F ≠ 0) (hk : K ≠ 0) (hu : IsCoprime K (P*R))
    (hh : commonMass F (wronskian (J*P) (A*R)) ≤ T)
    (hd : K.natDegree ≤ l^4) (hl : 0 < l) (hn : 5*(b+42*l) ≤ T) (hΔ : 4*T+𝓹*T ≤ Δ) :
    𝓺^b * (S.filter fun i => 2*T < commonMass K (wronskian (E i*P) (C i*R))).card ≤
      𝓺^Δ * (1+2*K.natDegree) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨B,D,p,ho,hin,hp⟩ := row_group hv hj hc h hm hi he
  refine le_trans (Nat.mul_le_mul_left _ ?_)
    (crossing_count ho hf hk hu hh hd hl hn hΔ)
  apply card_le_card_of_injOn p
  · intro i hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨ht,hE,hC⟩ := hp i hx
    rw [hE,hC] at hx'
    exact mem_filter.mpr ⟨ht,hx'⟩
  · exact hin.mono (fun _ h => (mem_filter.mp h).1)


end Pick

end
end OddGoldbach

end FFGroupCount

section FFGroupShape

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {ι : Type*} {S : Finset ι} {E C : ι → Poly}
    {F J P R A : Poly} {v u Δ : ℕ}
variable {P₀ E₀ C₀ : Poly} {s r h a T b t l c d n K y L : ℕ}


structure GroupShape (v s r h Δ a T b t l c d n K L : ℕ) : Prop where
  residue : 𝓹 ∣ d
  degrees : h+r=v+s+d+1
  order : 2*(v+s)+d=n
  top : n ≤ l^4
  height : 0 < l
  smooth : 0 < a
  budget : n ≤ K*a
  length : v+s+(𝓹-1)*r+𝓹*c ≤ h+(𝓹-1)
  enough : 5*(b+42*l) ≤ T
  total : 4*T+𝓹*T ≤ Δ
  clearance : 3*a+2*L ≤ c
  small : 5*T+b*t+2*L < n
  gain : b*2^(K+K+2) ≤ t

variable (g : GroupShape v s r h Δ a T b t l c d n K L)
include g

theorem GroupShape.critical (he : monicAt v E₀) (hp : monicAt s P)
    (hr : monicAt r R) (hc : monicAt h C₀) :
    monicAt n (wronskian (E₀*P) (C₀*R)) := by
  have hB := monicAt_mul he hp
  have hY := monicAt_mul hc hr
  rw [g.degrees,← hB.2] at hY
  rw [← g.order,← hB.2]
  exact diff_monic hB.1 hY g.residue

theorem GroupShape.line (he : monicAt v E₀) (hp : monicAt s P)
    (hr : monicAt r R) (hc : monicAt h C₀)
    (se : Squarefree E₀) (sp : Squarefree P) (sr : Squarefree R)
    (hu : IsCoprime P R) (hg : good F E₀ J P R a T b t A C₀) :
    SmoothLine (E₀*P) R C₀ (wronskian (E₀*P) (C₀*R)) c a K := by
  have hk := g.critical he hp hr hc
  have hB := monicAt_mul he hp
  exact selected_line hB.1 hr.1 hc.1
    (squarefree_mul_iff.mpr ⟨(IsCoprime.mul_right_iff.mp hg.1.1).1.symm.isRelPrime,se,sp⟩)
    sr ((IsCoprime.mul_right_iff.mp hg.1.2.1).1.symm.mul_left hu)
    (IsCoprime.mul_right_iff.mp hg.2.2.1.symm).2 rfl hk.1.ne_zero hg.1.2.2.1
    hg.1.2.2.2 (hk.2.trans_le g.budget) (by
      rw [natDegree_mul hB.1.ne_zero (pow_ne_zero _ hr.1.ne_zero),
        natDegree_pow,hB.2,hr.2,hc.2]
      exact g.length)


end Pick

end
end OddGoldbach

end FFGroupShape

section FFPacketBound

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {ι : Type*} {S : Finset ι} {E C : ι → Poly}
    {F J P R A : Poly} {v u Δ : ℕ}

variable {b n c : ℕ} {V : ℝ}

def packetRate (V : ℝ) (b n : ℕ) : ℝ := Real.sqrt (V*((1+2*(n:ℝ))+3)/(𝓺:ℝ)^b)

theorem packed_sum (hs : S.card ≤ 𝓺^Δ) (bad : ι → Prop)
    (hb : 𝓺^b * (S.filter bad).card ≤ 𝓺^Δ * (1+2*n))
    (hp : 0 ≤ V) (g : ι → ℝ)
    (h : ∀ i ∈ S, g i ≤ V) (hk : ∀ i ∈ S, ¬bad i → g i ≤ V*(3/(𝓺:ℝ)^b)) :
    ∑ i ∈ S, g i ≤ (𝓺:ℝ)^Δ * (V*((1+2*(n:ℝ))+3)/(𝓺:ℝ)^b) := by
  have hr : (𝓺:ℝ)^b * (S.filter bad).card ≤ (𝓺:ℝ)^Δ * (1+2*(n:ℝ)) := by exact_mod_cast hb
  have hl : ((S.filter bad).card:ℝ) ≤ (𝓺:ℝ)^Δ * (1+2*(n:ℝ))/(𝓺:ℝ)^b :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hcount : (S.card:ℝ) ≤ (𝓺:ℝ)^Δ := by exact_mod_cast hs
  calc
    _ ≤ ∑ i ∈ S, ((if bad i then V else 0)+V*(3/(𝓺:ℝ)^b)) := by
      refine sum_le_sum fun i hi => ?_
      by_cases he : bad i
      · rw [ite_eq_left he]
        exact (h i hi).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right he,zero_add]
        exact hk i hi he
    _ = (S.filter bad).card * V + S.card * (V*(3/(𝓺:ℝ)^b)) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ (𝓺:ℝ)^Δ * (1+2*(n:ℝ))/(𝓺:ℝ)^b * V + (𝓺:ℝ)^Δ * (V*(3/(𝓺:ℝ)^b)) := add_le_add (mul_le_mul_of_nonneg_right hl hp) (mul_le_mul_of_nonneg_right hcount (by positivity))
    _ = _ := by ring

theorem packet_bound {w : ι → ℂ} (hu : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (f : ι → Frequency) (G : ι → Poly → ℝ) {W : Poly → ℂ}
    (hw : ∀ z ∈ vectors c, ‖W z‖ ≤ 1) (hs : S.card ≤ 𝓺^Δ)
    (bad : ι → ι → Prop) (hb : ∀ i ∈ S, 𝓺^b*(S.filter (bad i)).card ≤ 𝓺^Δ * (1+2*n))
    (hp : 0 ≤ V)
    (h : ∀ i ∈ S, ∀ j ∈ S, powerPair c (G i) (G j) (f i-f j) ≤ (𝓺:ℝ)^c*V)
    (hk : ∀ i ∈ S, ∀ j ∈ S, ¬bad i j → powerPair c (G i) (G j) (f i-f j) ≤ (𝓺:ℝ)^c*V*(3/(𝓺:ℝ)^b)) :
    ‖∑ z ∈ vectors c, W z * packet S w f G z‖ ≤ (𝓺:ℝ)^c * (𝓺:ℝ)^Δ * packetRate V b n := by
  have hcount : (S.card:ℝ) ≤ (𝓺:ℝ)^Δ := by exact_mod_cast hs
  refine le_of_sq_le_sq ?_ (by unfold packetRate; positivity)
  refine (packet_cs hu f G hw).trans ?_
  have hi : ∀ i ∈ S, (∑ j ∈ S, powerPair c (G i) (G j) (f i-f j)) ≤
      (𝓺:ℝ)^Δ * ((𝓺:ℝ)^c*V*((1+2*(n:ℝ))+3)/(𝓺:ℝ)^b) := fun i hx =>
    packed_sum hs (bad i) (hb i hx) (by positivity) _ (h i hx) (hk i hx)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hi) (by positivity : 0 ≤ (𝓺:ℝ)^c)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount
    (by positivity)) (by positivity : 0 ≤ (𝓺:ℝ)^c)).trans_eq ?_
  rw [packetRate,mul_pow,Real.sq_sqrt (by positivity)]
  ring


end Pick

end
end OddGoldbach

end FFPacketBound

section FFGroupEstimate

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {ι : Type*} {S : Finset ι} {E C : ι → Poly}
    {F J P R A : Poly} {v u Δ : ℕ}
variable {P₀ E₀ C₀ : Poly} {s r h a T b t l c d n K y L : ℕ}

theorem group_estimate (g : GroupShape v s r h Δ a T b t l c d n K L)
    (hv : u+Δ=v) (hj : monicAt u J) (hc : IsCoprime J F) (hf : F ≠ 0)
    (hp : monicAt s P) (hr : monicAt r R)
    (sp : Squarefree P) (sr : Squarefree R) (hu : IsCoprime P R)
    (hy : 1 ≤ y) (rj : rough y J) (rp : rough y P) (rr : rough y R)
    (hm : ∀ i ∈ S, monicAt v (E i)) (hi : Set.InjOn E S)
    (he : ∀ i ∈ S, E i * A + J * C i = F) (hC : ∀ i ∈ S, monicAt h (C i))
    (se : ∀ i ∈ S, Squarefree (E i)) (re : ∀ i ∈ S, rough y (E i))
    (hg : ∀ i ∈ S, good F (E i) J P R a T b t A (C i))
    {w : ι → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (f : ι → Frequency)
    {W : Poly → ℂ} (hW : ∀ z ∈ vectors c, ‖W z‖ ≤ 1)
    {q : Finset Poly → ℝ} (hq : ∀ X, |q X| ≤ 1) (U V : Poly → Prop) :
    ‖∑ z ∈ vectors c, W z * packet S w f
        (fun i => screened y L q U V F (E i) J P R A (C i)) z‖ ≤
      (𝓺:ℝ)^c * (𝓺:ℝ)^Δ * packetRate (screenCost y) b n := by
  let Z := fun i => wronskian (E i*P) (C i*R)
  have hZ (i) (hx : i ∈ S) : monicAt n (Z i) := g.critical (hm i hx) hp hr (hC i hx)
  have hl (i) (hx : i ∈ S) := g.line (hm i hx) hp hr (hC i hx) (se i hx) sp sr hu (hg i hx)
  refine packet_bound hw f _ hW (group_count hv hj hc hm hi he)
    (fun i j => 2*T < commonMass (Z i) (Z j)) ?_ (screenCost_nonneg _) ?_ ?_
  · intro i hx
    have h := hl i hx
    have hunit : IsCoprime (Z i) (P*R) := by
      have hc' : IsCoprime (Z i) (E i*P*R) :=
        selected_unit sr h.disjoint h.separate (hg i hx).1.2.2.1
      rw [mul_assoc] at hc'
      exact (IsCoprime.mul_right_iff.mp hc').2
    have hd := (hZ i hx).2
    have hct := group_cross hv hj hc hm hi he hf (hZ i hx).1.ne_zero hunit
      (hg i hx).2.2.2.2.2 (hd.trans_le g.top) g.height g.enough g.total
    rw [hd] at hct
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hct
    intro j hj'
    simp only [mem_filter] at hj' ⊢
    exact hj'
  · intro i hx j hy'
    exact screened_trivial hy ((Nat.le_add_left _ _).trans g.clearance)
      (re i hx) (re j hy') rj rp rr hq U V F A _ _ _
  · intro i hx j hy' h
    have ht : 5*T+b*t+2*L < (Z i).natDegree := g.small.trans_eq (hZ i hx).2.symm
    exact screened_cancel (hl i hx) (hl j hy') g.smooth g.clearance (hg i hx).2.2.2
      (not_lt.mp h) ht g.gain hy (re i hx) (re j hy') rj rp rr hq U V A _


end Pick

end
end OddGoldbach

end FFGroupEstimate

section FFBundle

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}

structure Bundle (S : Finset Poly) (A C : Poly → Poly) (J F : Poly)
    (u v m e h y : ℕ) : Prop where
  fixed : monicAt u J
  unit : IsCoprime J F
  roughJ : rough y J
  squareJ : Squarefree J
  nonzero : F ≠ 0
  left : u+m ≤ e
  right : v+m ≤ h
  upper : e ≤ u+m+1
  varying : ∀ E ∈ S, monicAt v E
  roughE : ∀ E ∈ S, rough y E
  squareE : ∀ E ∈ S, Squarefree E
  solve : ∀ E ∈ S, E*A E+J*C E=F
  first : ∀ E ∈ S, monicAt e (A E)
  second : ∀ E ∈ S, monicAt h (C E)

def leftAt (J : Poly) (A : Poly → Poly) (i : Poly × Poly) : Poly :=
  A i.1 + J*i.2

def rightAt (C : Poly → Poly) (i : Poly × Poly) : Poly :=
  C i.1 - i.1*i.2

def kept (S : Finset Poly) (m : ℕ) (F J P R : Poly) (A C : Poly → Poly) (a T b t : ℕ) :=
  (S ×ˢ vectors m).filter fun i =>
    good F i.1 J P R a T b t (leftAt J A i) (rightAt C i)

theorem mono_move {w : ℕ} {B D : Poly} (hd : monicAt w D)
    (hB : monicAt e B) (hl : w+m ≤ e) (hx : x ∈ vectors m) :
    monicAt e (B+D*x) := by
  refine monicAt_add hB ?_
  rw [small_mul_iff hd.1.ne_zero (by rw [hd.2];omega),hd.2]
  exact lt_of_lt_of_le (mem_vectors.mp hx) (by exact_mod_cast (show m ≤ e-w by omega))

variable (p : Bundle S A C J F u v m e h y)
include p

theorem Bundle.moved {i : Poly × Poly} (hi : i ∈ S ×ˢ vectors m) :
    monicAt e (leftAt J A i) ∧ monicAt h (rightAt C i) ∧
      i.1*leftAt J A i+J*rightAt C i=F := by
  obtain ⟨he,hx⟩ := mem_product.mp hi
  refine ⟨mono_move p.fixed (p.first _ he) p.left hx,?_,?_⟩
  · rw [rightAt,sub_eq_add_neg,← mul_neg]
    exact mono_move (p.varying _ he) (p.second _ he) p.right
      (mem_vectors.mpr (by rw [degree_neg];exact mem_vectors.mp hx))
  · unfold leftAt rightAt
    linear_combination p.solve i.1 he

theorem Bundle.inj {Y : Finset (Poly × Poly)} (hg : ∀ i ∈ Y, leftAt J A i=X) :
    Set.InjOn Prod.fst (↑Y : Set (Poly × Poly)) := by
  rintro ⟨E,x⟩ hx ⟨D,y⟩ hy he
  change E = D at he
  subst D
  have h : A E+J*x=A E+J*y := (hg _ hx).trans (hg _ hy).symm
  rw [mul_left_cancel₀ p.fixed.1.ne_zero (add_left_cancel h)]


end Pick

end
end OddGoldbach

end FFBundle

section FFWindow

namespace OddGoldbach

open Finset
open Polynomial hiding smul_pow
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}

/-- The p-th power acts on the fixed primitive additive character by a
multiplicative shift. This avoids requiring the coefficient field to be prime. -/
theorem character_frob : ∃ a : 𝓚, ∀ t : 𝓚, additive (a*t) = additive (t^𝓹) := by
  let χ := additive.compAddMonoidHom (frobenius 𝓚 𝓹).toAddMonoidHom
  have hi : Function.Injective additive.mulShift :=
    AddChar.to_mulShift_inj_of_isPrimitive
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive 𝓚)
  have hb := (Fintype.bijective_iff_injective_and_card additive.mulShift).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective _ hi) (AddChar.card_addChar_le 𝓚 ℂ)⟩
  obtain ⟨a,ha⟩ := hb.2 χ
  exact ⟨a,fun t => DFunLike.congr_fun ha t⟩

def pull (P R : Poly) (f : Frequency) : Frequency where
  toFun z := character_frob.choose * (frobeniusEquiv 𝓚 𝓹).symm (f (P*R^(𝓹-1)*z^𝓹))
  map_add' x y := by rw [add_pow_char, mul_add,map_add,map_add,mul_add]
  map_smul' a z := by
    rw [smul_pow, mul_smul_comm, map_smul,smul_eq_mul,map_mul,
      ← frobeniusEquiv_def, RingEquiv.symm_apply_apply]
    change _ = a * _
    ring

theorem pull_phase (P R : Poly) (f : Frequency) (z : Poly) :
    phase (pull P R f) z = phase f (P*R^(𝓹-1)*z^𝓹) := by
  unfold phase
  change additive (character_frob.choose * (frobeniusEquiv 𝓚 𝓹).symm _) = _
  rw [character_frob.choose_spec,← frobeniusEquiv_def,RingEquiv.apply_symm_apply]

theorem step_mem (hp : monicAt s P) (hr : monicAt r R) (hm : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1))
    (hx : x ∈ vectors c) : P*R^(𝓹-1)*x^𝓹 ∈ vectors m := by
  by_cases h : x = 0
  · simp [h,mem_vectors,char_pos.ne']
  rw [mem_vectors,degree_eq_natDegree h] at hx
  have h' : x.natDegree < c := by exact_mod_cast hx
  have hp' := mul_ne_zero hp.1.ne_zero (pow_ne_zero (𝓹-1) hr.1.ne_zero)
  rw [mem_vectors,degree_eq_natDegree (mul_ne_zero hp' (pow_ne_zero 𝓹 h)),
    natDegree_mul hp' (pow_ne_zero 𝓹 h),
    natDegree_mul hp.1.ne_zero (pow_ne_zero _ hr.1.ne_zero),natDegree_pow,
    natDegree_pow,hp.2,hr.2]
  norm_cast
  have hh := Nat.mul_le_mul_left 𝓹 (show x.natDegree+1 ≤ c from h')
  rw [mul_add,mul_one] at hh
  have := char_pos
  omega

def rowSign (E J X Y : Poly) (W : Poly → ℂ) (x : Poly) : ℂ :=
  W (X+J*x)*(μ (Y-E*x):ℂ)

theorem sign_bound {W : Poly → ℂ} (hw : ∀ X, ‖W X‖ ≤ 1) (E J X Y x : Poly) :
    ‖rowSign E J X Y W x‖ ≤ 1 := by
  rw [rowSign,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_le _)).trans (hw _)

def oneCell (F J P R : Poly) (A C : Poly → Poly) (y k : ℕ)
    (W : Poly → ℂ) (w : Poly × Poly → ℂ) (f : Poly × Poly → Frequency)
    (i : Poly × Poly) (z : Poly) : ℂ :=
  W (leftAt J A i+J*P*R^(𝓹-1)*z^𝓹) *
    (w i * phase (f i) z * (screened y (3+4*(k+2)*y) (Trunc.coeff y k) (fun _ => True)
      (fun _ => True) F i.1 J P R (leftAt J A i) (rightAt C i) z:ℂ))


end Pick

end
end OddGoldbach

end FFWindow

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFRowParameters in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFCell

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}

structure Step (P R : Poly) (s r y : ℕ) : Prop where
  prime : monicAt s P
  mult : monicAt r R
  sp : Squarefree P
  sr : Squarefree R
  unit : IsCoprime P R
  rp : rough y P
  rr : rough y R

variable (p : Bundle S A C J F u v m e h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3+4*(k+2)*y))
    (q : Step P R s r y)
    {W : Poly → ℂ} {w : Poly × Poly → ℂ}
include p g q

theorem Bundle.cell_bound (hv : u+Δ=v) (hy : 1 ≤ y)
    (hW : ∀ X, ‖W X‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (f : Poly × Poly → Frequency)
    {Y : Finset (Poly × Poly)} (hs : Y ⊆ kept S m F J P R A C a T b t)
    (hx : ∀ i ∈ Y, leftAt J A i = X) :
    ‖∑ i ∈ Y, ∑ z ∈ vectors c, oneCell F J P R A C y k W w f i z‖ ≤
      (𝓺:ℝ)^c * (𝓺:ℝ)^Δ * packetRate (screenCost y) b n := by
  have hv' (i) (hi : i ∈ Y) := (mem_filter.mp (hs hi)).1
  have he (i) (hi : i ∈ Y) := (mem_product.mp (hv' i hi)).1
  have hm (i) (hi : i ∈ Y) := p.moved (hv' i hi)
  have ho (i) (hi : i ∈ Y) : i.1 * X + J * rightAt C i = F := by
    rw [← hx i hi]
    exact (hm i hi).2.2
  have hg (i) (hi : i ∈ Y) : good F i.1 J P R a T b t X (rightAt C i) := by
    rw [← hx i hi]
    exact (mem_filter.mp (hs hi)).2
  have hh := group_estimate g hv p.fixed p.unit p.nonzero q.prime q.mult q.sp q.sr q.unit
    hy p.roughJ q.rp q.rr (fun i hi => p.varying _ (he i hi)) (p.inj hx)
    ho (fun i hi => (hm i hi).2.1) (fun i hi => p.squareE _ (he i hi))
    (fun i hi => p.roughE _ (he i hi)) hg (fun i _ => hw i) f
    (W := fun z => W (X+J*P*R^(𝓹-1)*z^𝓹)) (fun _ _ => hW _) (Trunc.abs_coeff y k)
    (fun _ => True) (fun _ => True)
  rw [sum_comm]
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) ?_)) hh
  refine sum_congr rfl fun z _ => ?_
  rw [packet,mul_sum]
  exact sum_congr rfl fun i hi => by rw [oneCell,hx i hi]


end Pick

end
end OddGoldbach

end FFCell

section FFAllCells

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}

variable (p : Bundle S A C J F u v m e h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3+4*(k+2)*y))
    (q : Step P R s r y)
    {W : Poly → ℂ} {w : Poly × Poly → ℂ}
include p g q

theorem Bundle.total_bound (hv : u+Δ=v) (hy : 1 ≤ y)
    (hW : ∀ X, ‖W X‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (f : Poly × Poly → Frequency) :
    ‖∑ i ∈ kept S m F J P R A C a T b t, ∑ z ∈ vectors c,
        oneCell F J P R A C y k W w f i z‖ ≤
      (𝓺:ℝ)^c * ((𝓺:ℝ)^(m+v) * ((𝓺:ℝ) * packetRate (screenCost y) b n)) := by
  let Y := kept S m F J P R A C a T b t
  have hm : ∀ i ∈ Y, leftAt J A i ∈ monics e := fun i hi =>
    mem_monics.mpr (p.moved (mem_filter.mp hi).1).1
  have hp : 0 ≤ packetRate (screenCost y) b n := Real.sqrt_nonneg _
  rw [← sum_fiberwise_of_maps_to (g := leftAt J A) hm]
  refine (norm_sum_le _ _).trans ?_
  have hsum := sum_le_sum (s := monics e) (fun X _ =>
    p.cell_bound g q hv hy hW hw f (X := X)
      (Y := Y.filter (fun i => leftAt J A i = X))
      (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2))
  refine hsum.trans ?_
  rw [sum_const,nsmul_eq_mul,card_monics,Nat.cast_pow]
  have hh : e+Δ ≤ m+v+1 := by have := p.upper; omega
  calc
    _ = (𝓺:ℝ)^(e+Δ) * ((𝓺:ℝ)^c * packetRate (screenCost y) b n) := by rw [pow_add]; ring
    _ ≤ (𝓺:ℝ)^(m+v+1) * ((𝓺:ℝ)^c * packetRate (screenCost y) b n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ order_gt_one_real.le hh) (by positivity)
    _ = _ := by rw [pow_succ];ring


end Pick

end
end OddGoldbach

end FFAllCells

section FFPhaseChoice

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}

def turn (z : ℂ) : ℂ := (‖z‖:ℂ)/z

theorem turn_norm (z : ℂ) : ‖turn z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h,turn]
  rw [turn,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem turn_apply (z : ℂ) : turn z*z=(‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

theorem turn_sum {ι : Type*} (Y : Finset ι) (U : ι → ℂ) :
    ∑ i ∈ Y, ‖U i‖ = ‖∑ i ∈ Y, turn (U i)*U i‖ := by
  simp only [turn_apply,← Complex.ofReal_sum,Complex.norm_real]
  exact (Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).symm

theorem modes_value (m : ℕ) (f : Frequency) :
    ∃ g ∈ modes m, ∀ x ∈ vectors m, g x=f x := by
  let _ : Finite (ShortDual m) := Module.finite_of_finite (𝓚)
  let _ : Fintype (ShortDual m) := Fintype.ofFinite _
  let g := f.comp (degreeLT (𝓚) m).subtype
  refine ⟨extendFreq g,mem_image.mpr ⟨g,mem_univ _,rfl⟩,fun x hx => ?_⟩
  exact extend_apply g ⟨x,mem_degreeLT.mpr (mem_vectors.mp hx)⟩

theorem maximize (m : ℕ) (U : Poly → ℂ) :
    ∃ f, ∀ g, ‖correlation m U g‖ ≤ ‖correlation m U f‖ := by
  obtain ⟨f,_,hf⟩ := exists_max_image (modes m) (fun g => ‖correlation m U g‖)
    (card_pos.mp (by rw [card_modes];positivity))
  refine ⟨f,fun g => ?_⟩
  obtain ⟨g',hg,h⟩ := modes_value m g
  have he : correlation m U g'=correlation m U g :=
    sum_congr rfl fun x hx => by rw [phase,h x hx];rfl
  rw [← he]
  exact hf g' hg


end Pick

end
end OddGoldbach

end FFPhaseChoice

section FFPoint

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}

def gate (F E J P R X Y : Poly) (a T b t : ℕ) (x : Poly) : ℂ :=
  if good F E J P R a T b t (X+J*x) (Y-E*x) then 1 else 0

def term (F E J X Y : Poly) (y k : ℕ) (W G : Poly → ℂ) (x : Poly) : ℂ :=
  G x * Trunc.weight y k F (E*X+E*J*x) * rowSign E J X Y W x

def modulate (w : Poly → ℂ) (f : Poly → Frequency) (i : Poly × Poly) : ℂ :=
  w i.1 * phase (f i.1) i.2

def waveLine (P R : Poly) (f : Poly → Frequency) (i : Poly × Poly) :=
  pull P R (f i.1)

def sample (F J P R : Poly) (A C : Poly → Poly) (a T b t y k : ℕ)
    (W : Poly → ℂ) (f : Poly → Frequency) (E x : Poly) : ℂ :=
  term F E J (A E) (C E) y k W (gate F E J P R (A E) (C E) a T b t) x * phase (f E) x

theorem sample_eval (F J P R : Poly) (A C : Poly → Poly) (a T b t y k : ℕ)
    (W w : Poly → ℂ) (f : Poly → Frequency) (E x z : Poly) :
    w E * sample F J P R A C a T b t y k W f E (x+P*R^(𝓹-1)*z^𝓹) =
      if good F E J P R a T b t (leftAt J A (E,x)) (rightAt C (E,x)) then
        oneCell F J P R A C y k W (modulate w f) (waveLine P R f) (E,x) z else 0 := by
  have ha : A E + J*(x+P*R^(𝓹-1)*z^𝓹) = A E+J*x+J*P*R^(𝓹-1)*z^𝓹 := by ring
  have hc : C E - E*(x+P*R^(𝓹-1)*z^𝓹) = C E-E*x-E*P*R^(𝓹-1)*z^𝓹 := by ring
  have he : E*A E+E*J*(x+P*R^(𝓹-1)*z^𝓹) = E*(A E+J*x+J*P*R^(𝓹-1)*z^𝓹) := by ring
  simp only [sample,term,gate,rowSign,oneCell,modulate,waveLine,leftAt,rightAt,Trunc.weight,
    screened,ha,hc,he,good_shift,phase_add,pull_phase,Complex.ofReal_mul]
  split <;> ring


end Pick

end
end OddGoldbach

end FFPoint

section FFRowTranslated

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}

theorem average_sample (S : Finset Poly) (F J : Poly) (A C : Poly → Poly)
    (a T b t y k : ℕ) (W w : Poly → ℂ) (f : Poly → Frequency)
    (q : Step P R s r y) (hm : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1)) :
    ∑ i ∈ kept S m F J P R A C a T b t, ∑ z ∈ vectors c,
      oneCell F J P R A C y k W (modulate w f) (waveLine P R f) i z =
    (𝓺:ℂ)^c * ∑ E ∈ S, w E * ∑ x ∈ vectors m, sample F J P R A C a T b t y k W f E x := by
  rw [sum_comm,← Nat.cast_pow,← card_vectors,
    ← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun z hz => ?_
  rw [kept,sum_filter,sum_product]
  refine sum_congr rfl fun E _ => ?_
  have ht := step_mem q.prime q.mult hm hz
  rw [← sum_shift ht (sample F J P R A C a T b t y k W f E),mul_sum]
  exact sum_congr rfl fun x _ => (sample_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

variable (p : Bundle S A C J F u v m e h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3+4*(k+2)*y))
    (q : Step P R s r y)
    {W : Poly → ℂ} {w : Poly × Poly → ℂ}
include p g q

theorem Bundle.single_estimate (hv : u+Δ=v) (hy : 1 ≤ y) (hm : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1))
    (hW : ∀ X, ‖W X‖ ≤ 1) (f : Poly → Frequency) :
    ∑ E ∈ S, ‖correlation m
        (term F E J (A E) (C E) y k W (gate F E J P R (A E) (C E) a T b t)) (f E)‖ ≤
      (𝓺:ℝ)^(m+v) * ((𝓺:ℝ) * packetRate (screenCost y) b n) := by
  let H := fun E => ∑ x ∈ vectors m, sample F J P R A C a T b t y k W f E x
  let w := fun E => turn (H E)
  have hw (i : Poly × Poly) : ‖modulate w f i‖ ≤ 1 := by
    rw [modulate,norm_mul,phase_norm,mul_one]
    exact turn_norm _
  have h := p.total_bound g q hv hy hW hw (waveLine P R f)
  rw [average_sample _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hm,norm_mul,norm_pow,Complex.norm_natCast] at h
  change ∑ E ∈ S, ‖H E‖ ≤ _
  rw [turn_sum]
  exact le_of_mul_le_mul_left h (by positivity)


end Pick

end
end OddGoldbach

end FFRowTranslated

section FFMulti

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}


theorem Panel.step (p : Panel D u v s r h j i H U y) {z : Poly × (ι → Poly)}
    (hz : z ∈ directions s D) : Step z.1 (slotProduct z.2) s r y := by
  obtain ⟨hp,hr⟩ := mem_product.mp hz
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
  obtain ⟨h₁,h₂⟩ := slot_degree hr
  exact ⟨⟨hm,hd⟩,⟨h₁,h₂.trans p.length⟩,hi.squarefree,disjoint_square p.distinct hr univ,
    (p.prime_coprime hp hr).symm,prime_rough hp p.big,slot_rough p.lower hr⟩

def selectedTerm (E J F X Y : Poly) (W : Poly → ℂ) (y k a T b t s : ℕ)
    (D : ι → ℕ) (x : Poly) : ℂ :=
  term F E J X Y y k W (tested F E J X Y a T b t s D) x

theorem corr_sum (E J F X Y : Poly) (W : Poly → ℂ) (y k a T b t s m : ℕ)
    (D : ι → ℕ) (f : Frequency) :
    correlation m (selectedTerm E J F X Y W y k a T b t s D) f =
      ∑ z ∈ directions s D,
        correlation m (term F E J X Y y k W (gate F E J z.1 (slotProduct z.2) X Y a T b t)) f := by
  simp only [correlation,selectedTerm,term,tested,sum_mul]
  rw [sum_comm]
  rfl

theorem Bundle.direction_bound (p : Bundle S A C J F u v m e h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3+4*(k+2)*y))
    (q : Panel D u v s r h j i H U y)
    (hv : u+Δ=v) (hy : 1 ≤ y) (hm : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1))
    (hW : ∀ X, ‖W X‖ ≤ 1) (f : Poly → Frequency) :
    ∑ E ∈ S, ‖correlation m (selectedTerm E J F (A E) (C E) W y k a T b t s D) (f E)‖ ≤
      (directions s D).card * ((𝓺:ℝ)^(m+v) * ((𝓺:ℝ) * packetRate (screenCost y) b n)) := by
  simp_rw [corr_sum]
  refine le_trans (sum_le_sum fun _ _ => norm_sum_le _ _) ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hz => p.single_estimate g (q.step hz) hv hy hm hW f


end Pick

end
end OddGoldbach

end FFMulti

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFRowParameters in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFCostSum

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

theorem collect_cost {ι : Type*} {S : Finset ι} {G O R : ι → ℝ}
    {L M D A V Q B ε Z : ℝ}
    (hd : 0 < D) (hl : 0 ≤ L) (hm : 0 ≤ M) (hq : 0 ≤ Q)
    (hs : (S.card:ℝ) ≤ V)
    (hg : ∀ i ∈ S, D * G i ≤ L*(A*D*ε+O i+D*(A*B))+M*(L*R i))
    (ho : ∀ i ∈ S, O i ≤ D*Q) (hr : ∑ i ∈ S, R i ≤ D*(V*Z)) :
    ∑ i ∈ S, G i ≤ S.card * (A * (L*(ε+B))) + V*(L*Q + M*(L*Z)) := by
  refine le_of_mul_le_mul_left ?_ hd
  rw [mul_sum]
  refine (sum_le_sum hg).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have ht : ∑ i ∈ S, O i ≤ V*(D*Q) := by
    refine (sum_le_sum ho).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl ht) le_rfl) hl)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hl) hm)).trans_eq ?_
  ring


end Pick

end
end OddGoldbach

end FFCostSum

section FFGather

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}


theorem omitCost_nonneg (f v s r h m T t : ℕ) : 0 ≤ omitCost f v s r h m T t := by
  unfold omitCost
  exact add_nonneg (by positivity)
    (add_nonneg (add_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (euler_pos _).le) _)) (Nat.cast_nonneg _))

theorem Panel.pos (p : Panel D u v s r h j i H U y) :
    0 < ((directions s D).card:ℝ) := by
  have hs : 0 < s := Nat.zero_le _ |>.trans_lt p.big
  have hp : 0 < (primes s).card := by
    by_contra! hh
    have hx := primes_floor s hs
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hx
    exact (by positivity : 0 < 𝓺^s).not_ge hx
  have hz : 0 < (slots D).card := by
    by_contra! hh
    have hx := p.full
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hx
    exact (by positivity : 0 < 𝓺^r).not_ge hx
  rw [directions,card_product]
  exact_mod_cast Nat.mul_pos hp hz


end Pick

end
end OddGoldbach

end FFGather

section FFGoodRows

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}

variable {I : Poly} {o : ℕ} {ε : ℝ}

open SuperPolyChar2.Part52JointBinBound


def realRow (E J F X Y : Poly) (m y : ℕ) (W : Poly → ℂ) (f : Frequency) : ℝ :=
  ‖correlation m (fun x => (Trunc.pass y F (E*X+E*J*x):ℂ)*rowSign E J X Y W x) f‖

def residueCost (f v s r h m T t b y n : ℕ) (L V : ℝ) : ℝ :=
  L * (omitCost f v s r h m T t / (𝓺:ℝ)^b) + V * (L * ((𝓺:ℝ)*packetRate (screenCost y) b n))

theorem Bundle.all_good (p : Bundle S A C J F u v m e h y)
    (g : GroupShape v s r h Δ a T b t l c d n K (3+4*(k+2)*y))
    (q : Panel D u v s r h j i H U y) (ctrl : Control m y s r T b t l)
    (hv : u+Δ=v) (hy : 1 ≤ y) (hm : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1)) (hs : 3+4*(k+2)*y ≤ m)
    (hF : F.natDegree ≤ l^4) (ho : o ≤ m)
    {L : ℝ} (hl : 0 ≤ L)
    (ht : ∀ E ∈ S, thick E J (C E) I a m o s D L)
    (hd : ∀ E ∈ S, deviation E J (C E) I a m o s D (sifted m y F (E*A E) (E*J)) ≤
      (𝓺:ℝ)^m * avoid y F * (directions s D).card * ε)
    (hW : ∀ X, ‖W X‖ ≤ 1) (f : Poly → Frequency) :
    ∑ E ∈ S, realRow E J F (A E) (C E) m y W (f E) ≤
      S.card * ((𝓺:ℝ)^m * avoid y F * (L*(ε+rate 2 k))) +
      (𝓺:ℝ)^(m+v) * residueCost F.natDegree v s r h m T t b y n L (keptModes m I o).card := by
  choose ξ hξ using fun E => maximize m (selectedTerm E J F (A E) (C E) W y k a T b t s D)
  have hh : (S.card:ℝ) ≤ (𝓺:ℝ)^v := by
    have hc : S ⊆ monics v := fun E he => mem_monics.mpr (p.varying E he)
    exact_mod_cast (card_le_card hc).trans_eq (card_monics v)
  let M := omitCost F.natDegree v s r h m T t
  have hM : 0 ≤ M := omitCost_nonneg _ _ _ _ _ _ _ _
  refine le_trans (collect_cost q.pos hl (Nat.cast_nonneg (keptModes m I o).card)
    (Q := (𝓺:ℝ)^m*M/(𝓺:ℝ)^b) (by positivity) hh
    (A := (𝓺:ℝ)^m * avoid y F) (B := rate 2 k) (ε := ε)
    (Z := (𝓺:ℝ)^m*((𝓺:ℝ)*packetRate (screenCost y) b n))
    (O := fun E => omission E J (C E) a m s D (tested F E J (A E) (C E) a T b t s D))
    (R := fun E => ‖correlation m (selectedTerm E J F (A E) (C E) W y k a T b t s D) (ξ E)‖)
    ?_ ?_ ?_) ?_
  · intro E he
    have hh' := row_transfer (ht E he) hl ho (fun x _ => sign_bound hW E J (A E) (C E) x)
      (fun x _ => tested_bound F E J (A E) (C E) a T b t s D x)
      hy hs ((p.roughE _ he).mul p.roughJ) F (E*A E) (hξ E) (f E)
    exact hh'.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hd E he) le_rfl) le_rfl) hl) le_rfl)
  · intro E he
    have hh' := omitted q ctrl p.nonzero hF (p.varying _ he) p.fixed.1 p.squareJ p.unit
      (p.solve _ he) (p.second _ he).2 a
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact hh'
  · rw [← mul_assoc ((𝓺:ℝ)^v),← pow_add,add_comm v m]
    exact p.direction_bound g q hv hy hm hW ξ
  · unfold residueCost M
    rw [pow_add]
    exact le_of_eq (by ring)


end Pick

end
end OddGoldbach

end FFGoodRows

section CriticalUniversal

/-!
# 低秩投影使用的固定模数

将次数不超过 j 的所有首一多项式相乘。只需要它们都是所得模数的因子，
无需取次数较小的最小公倍式。对固定 j，这一模数和次数界都与行长无关。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 包含全部所需因子的固定首一模数。 -/
def fixedMod (j : ℕ) : Poly :=
  ∏ P ∈ (vectors (j+1)).filter Monic, P

/-- 固定模数是首一的。 -/
theorem fixedMod_monic (j : ℕ) : (fixedMod j).Monic :=
  monic_prod_of_monic _ _ (fun _ hp => (mem_filter.mp hp).2)

/-- 固定模数的素因子次数不超过 j。 -/
theorem fixedMod_smooth (j : ℕ) : smoothAt j (fixedMod j) := by
  apply smoothAt.prod
  intro P hp
  obtain ⟨hP,hm⟩ := mem_filter.mp hp
  exact smoothAt.small hm (Nat.le_of_lt_succ (short_degree hP hm.ne_zero))

/-- 固定模数次数的一个朴素界。 -/
theorem fixedMod_size (j : ℕ) : (fixedMod j).natDegree ≤ 𝓺^(j+1)*j := by
  let S := (vectors (j+1)).filter Monic
  rw [fixedMod,natDegree_prod_of_monic _ _ (fun _ hp => (mem_filter.mp hp).2)]
  calc
    _ ≤ ∑ _P ∈ S, j := by
      apply sum_le_sum
      intro P hp
      obtain ⟨hP,hm⟩ := mem_filter.mp hp
      exact Nat.le_of_lt_succ (short_degree hP hm.ne_zero)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,← card_vectors]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- 特征次幂后的模数容纳全部低秩关系的平移。 -/
theorem fixedMod_universal (j : ℕ) : Universal ((fixedMod j)^𝓹) j := by
  refine ⟨pow_ne_zero _ (fixedMod_monic j).ne_zero,?_⟩
  intro p hp hn
  have he : normalize p ∈ (vectors (j+1)).filter Monic := by
    have hh := short_degree hp hn
    have hm := monic_normalize hn
    refine mem_filter.mpr ⟨mem_vectors.mpr ?_,hm⟩
    rw [degree_eq_natDegree hm.ne_zero,natDegree_normalize]
    exact_mod_cast hh
  have hd : p ∣ fixedMod j := (normalize_associated p).symm.dvd.trans
    (dvd_prod_of_mem (fun P => P) he)
  obtain ⟨q,hq⟩ := hd
  exact ⟨q^𝓹,by rw [hq,mul_pow]⟩

end
end OddGoldbach.Critical

end CriticalUniversal

section FFRowParameters

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical
variable {S : Finset Poly} {A C : Poly → Poly} {J F E P R x X : Poly}
    {u v m e h y s r a T b t l c d n K L Δ k : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U : ℕ} {W : Poly → ℂ}

variable {I : Poly} {o : ℕ} {ε : ℝ}

open SuperPolyChar2.Part52JointBinBound


structure RowParameters (D : ι → ℕ) (u v m h y f : ℕ) where
  s : ℕ
  r : ℕ
  Δ : ℕ
  k : ℕ
  U : ℕ
  H : ℕ
  a : ℕ
  d : ℕ
  K : ℕ
  n : ℕ
  c : ℕ
  b : ℕ
  t : ℕ
  T : ℕ
  l : ℕ
  o : ℕ
  j : ℕ
  M : Poly
  ε : ℝ
  price : GroupShape v s r h Δ a T b t l c d n K (3+4*(k+2)*y)
  panel : Panel D u v s r h j (M^𝓹).natDegree H U y
  ctrl : Control m y s r T b t l
  offset : u+Δ=v
  lower : 1 ≤ y
  step : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1)
  room : 3+4*(k+2)*y ≤ m
  top : f ≤ l^4
  free : o ≤ m
  leading : j+v+o=h
  monic : M.Monic
  error : 0 ≤ ε
  supply : RareBound M D v y a h j H U u s
  bound : ∀ (E J F A C : Poly), rough y (E*J) →
    deviation E J C (M^𝓹) a m o s D (sifted m y F (E*A) (E*J)) ≤
      (𝓺:ℝ)^m * avoid y F * (directions s D).card * ε

variable {f : ℕ}

namespace RowParameters

variable (p : RowParameters D u v m h y f)

def multiplier : ℝ := 16*(p.H:ℝ)/p.U

def scale : ℝ := p.multiplier*(p.ε + rate 2 p.k)

def leakage : ℝ :=
  residueCost f v p.s p.r h m p.T p.t p.b y p.n p.multiplier
    (keptModes m (p.M^𝓹) p.o).card

def exceptionsFor (E F : Poly) :=
  rare E F (p.M^𝓹) D p.a h p.j p.H p.U u p.s

theorem multiplier_nonneg : 0 ≤ p.multiplier := by unfold multiplier;positivity

theorem scale_nonneg : 0 ≤ p.scale :=
  mul_nonneg p.multiplier_nonneg (add_nonneg p.error (positive_rate _).le)

theorem leakage_nonneg : 0 ≤ p.leakage := by
  unfold leakage residueCost
  exact add_nonneg (mul_nonneg p.multiplier_nonneg
    (div_nonneg (omitCost_nonneg _ _ _ _ _ _ _ _) (by positivity)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg p.multiplier_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))))

end RowParameters


end Pick

end
end OddGoldbach

end FFRowParameters

end
