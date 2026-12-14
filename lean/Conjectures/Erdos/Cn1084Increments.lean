import Mathlib
import Conjectures.Erdos.Cn1084Lens
namespace IrisContact
open Finset MeasureTheory Metric
noncomputable section
open scoped Classical
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def Sep (A : Finset (Space d)) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
def pairs (A : Finset (Space d)) := (A ×ˢ A).filter fun p => dist p.1 p.2 = 1
def edges (A : Finset (Space d)) := (pairs A).card / 2

theorem cap (A : Finset (Space d)) (s : Sep A) (z : Space d) (t : ℝ) (ht : 0 < t)
    (h : ∀ x ∈ A, dist x z ≤ (t-1)/2) : (A.card : ℝ) ≤ t^d := by
  let B := fun x : Space d => ball x (1/2)
  have dis : Set.PairwiseDisjoint (↑A) B := by
    intro x hx y hy hne
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have h1 := mem_ball.mp hp
    have h2 := mem_ball.mp hq
    linarith [s x hx y hy hne, dist_triangle_left x y p, dist_comm p x, dist_comm p y]
  have inc : (⋃ x ∈ A, B x) ⊆ ball z (t * (1/2)) := by
    intro p hp
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hx',hp'⟩ := Set.mem_iUnion.mp hx
    exact mem_ball.mpr (by linarith [mem_ball.mp hp',h x hx',dist_triangle p x z])
  have m := measureReal_mono (μ := volume) inc (by finiteness)
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => (by finiteness))] at m
  have vol : 0 < volume.real (B 0) := by
    exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0:ℝ)<1/2)).ne'
      (by finiteness)
  apply (mul_le_mul_iff_left₀ vol).mp
  have veq : volume.real (ball z (t * (1/2))) = t^d * volume.real (B 0) := by
    rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume z ht,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [Space, B, measureReal_def]
  rw [veq,sum_congr rfl (fun x (_ : x ∈ A) =>
    Measure.addHaar_real_ball_center volume x (1/2)),sum_const,nsmul_eq_mul] at m
  exact m

theorem double (A : Finset (Space d)) : ((pairs A).card : ℝ) = 2*(edges A : ℝ) := by
  let S := pairs A
  have he : (S.filter (fun p => WellOrderingRel p.1 p.2)).card =
      (S.filter (fun p => ¬WellOrderingRel p.1 p.2)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
    · rintro ⟨x,y⟩ h
      simp only [S,pairs,mem_filter,mem_product,Prod.swap_prod_mk] at *
      exact ⟨⟨⟨h.1.1.2,h.1.1.1⟩, (dist_comm y x).trans h.1.2⟩,asymm h.2⟩
    · rintro ⟨x,y⟩ h
      simp only [S,pairs,mem_filter,mem_product,Prod.swap_prod_mk] at *
      have hne : y ≠ x := by
        rintro rfl
        simp at h
      exact ⟨⟨⟨h.1.1.2,h.1.1.1⟩, (dist_comm y x).trans h.1.2⟩,by rcases trichotomous_of WellOrderingRel y x with h1|h1|h1; exact h1; exact (hne h1).elim; exact (h.2 h1).elim⟩
  have hh := card_filter_add_card_filter_not (s:=S) (fun p => WellOrderingRel p.1 p.2)
  change (S.card : ℝ) = 2*((S.card / 2 : ℕ) : ℝ)
  exact_mod_cast (show S.card = 2*(S.card/2) by omega)

theorem crowd (A : Finset (Space d)) (s : Sep A) : edges A ≤ 3^d*A.card := by
  have hfix (x : Space d) : (A.filter fun y => dist x y = 1).card ≤ 3^d := by
    have h := cap (A.filter fun y => dist x y = 1)
      (fun p hp q hq hne => s p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne)
      x 3 (by norm_num) (fun y hy => by rw [dist_comm, (mem_filter.mp hy).2]; norm_num)
    exact_mod_cast h
  have hk : (pairs A).card ≤ 3^d*A.card := by
    unfold pairs
    rw [card_filter, sum_product]
    calc
      _ ≤ ∑ _x ∈ A, 3^d := sum_le_sum fun x _ => by
        simpa only [card_filter] using hfix x
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  exact (Nat.div_le_self _ _).trans hk

end
end IrisContact
open MeasureTheory Finset
namespace IrisContact
noncomputable section
open scoped Classical

variable {X : Type} [MeasureSpace X]
def hit {ι : Type} (s : Finset ι) (b : ι → Set X) (x : X) : ℝ :=
    ((s.filter fun i => x ∈ b i).card : ℝ)

theorem hit_int {ι : Type} (s : Finset ι) (b : ι → Set X)
    (h : ∀ i ∈ s, MeasurableSet (b i) ∧ volume (b i) ≠ ⊤) :
    Integrable (hit s b) ∧ (∫ x, hit s b x) = ∑ i ∈ s, volume.real (b i) := by
  have he : hit s b = fun x => ∑ i ∈ s, (b i).indicator (1 : X → ℝ) x := by
    ext x
    simp [hit,Set.indicator]
  have hi (i) (hi : i ∈ s) : Integrable ((b i).indicator (1 : X → ℝ)) := by
    apply (integrable_indicator_iff (h i hi).1).mpr
    exact integrableOn_const (h i hi).2
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i hi => integral_indicator_one (h i hi).1

theorem choose_hit (g w : X → ℝ) (hg : Integrable g) (hw : Integrable w)
    (hp : 0 ≤ w) (pos : 0 < ∫ x, w x) (zero : ∀ x, w x = 0 → g x = 0)
    (avg : 0 ≤ ∫ x, g x) :
    ∃ x, 0 < w x ∧ 0 ≤ g x := by
  by_contra! bad
  have hn : 0 ≤ -g := by
    intro x
    change 0 ≤ -g x
    rcases (show 0 ≤ w x from hp x).eq_or_lt with h|h
    · rw [zero x h.symm,neg_zero]
    · exact neg_nonneg.mpr (bad x h).le
  have inc : Function.support w ⊆ Function.support (-g) := by
    intro x hx
    have h : 0 < w x := lt_of_le_of_ne (hp x) (Ne.symm hx)
    exact neg_ne_zero.mpr (bad x h).ne
  have p := (integral_pos_iff_support_of_nonneg hn hg.neg).mpr
    (((integral_pos_iff_support_of_nonneg hp hw).mp pos).trans_le (measure_mono inc))
  simp only [Pi.neg_apply, integral_neg] at p
  linarith
end
end IrisContact

namespace IrisContact
open MeasureTheory Metric Finset
open scoped Classical
noncomputable section
variable {d : ℕ}
def region (R : ℝ) (b : Bool) (p : Space d × Space d) :=
  if b then closedBall p.1 R ∩ closedBall p.2 R else closedBall p.1 R ∪ closedBall p.2 R

theorem pick (A : Finset (Space d)) (hne : A.Nonempty) (R δ : ℝ) (hr : 0 < R)
    (lens : ∀ x y : Space d, dist x y = 1 →
      (1-δ)*volume.real (closedBall x R) ≤ volume.real (closedBall x R ∩ closedBall y R))
    (b : Bool) :
    ∃ z : Space d, let B := A.filter fun x => z ∈ closedBall x R
                   B.Nonempty ∧
                   (if b then (1-δ)*(edges A : ℝ)*B.card ≤ (edges B : ℝ)*A.card else
                   ((edges A : ℝ)-edges (A \ B))*A.card ≤ (1+δ)*(edges A : ℝ)*B.card) := by
  let V := volume.real (closedBall (0 : Space d) R)
  let C := fun x : Space d => closedBall x R
  let w := hit A C
  let v := hit (pairs A) (region R b)
  have pos : 0 < V := ENNReal.toReal_pos
    (ne_of_gt ((measure_ball_pos volume 0 hr).trans_le (measure_mono ball_subset_closedBall))) ((isCompact_closedBall _ _).measure_ne_top)
  obtain ⟨hw,iw⟩ := hit_int A C (fun _ _ => ⟨measurableSet_closedBall,(isCompact_closedBall _ _).measure_ne_top⟩)
  have ew : (∫ z, w z) = A.card*V := by
    rw [show w = hit A C from rfl, iw]
    simp only [C,Measure.addHaar_real_closedBall_center volume,sum_const,nsmul_eq_mul,V]
  obtain ⟨hv,iv⟩ := hit_int (pairs A) (region R b) (by
    intro p _
    cases b <;> simp only [region,Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨measurableSet_closedBall.union measurableSet_closedBall,((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).measure_ne_top⟩
    · exact ⟨measurableSet_closedBall.inter measurableSet_closedBall,((isCompact_closedBall _ _).inter_right isClosed_closedBall).measure_ne_top⟩)
  let sign : ℝ := if b then 1 else -1
  have bound : ((sign-δ)*2*edges A)*V ≤ sign * ∫ z, v z := by
    change _ ≤ sign * ∫ z, hit (pairs A) (region R b) z
    rw [iv,mul_sum, mul_assoc (sign-δ), ← double]
    rw [show (sign-δ)*↑(pairs A).card*V =
      ∑ _ ∈ pairs A, (sign-δ)*V by rw [sum_const,nsmul_eq_mul];ring]
    apply sum_le_sum
    rintro ⟨x,y⟩ hp
    have h := lens x y (mem_filter.mp hp).2
    rw [Measure.addHaar_real_closedBall_center] at h
    cases b
    · have h' := measureReal_union_add_inter (μ:=volume) (s:=closedBall x R)
        (t:=closedBall y R) measurableSet_closedBall ((isCompact_closedBall _ _).measure_ne_top) ((isCompact_closedBall _ _).measure_ne_top)
      rw [Measure.addHaar_real_closedBall_center volume x,
        Measure.addHaar_real_closedBall_center volume y] at h'
      simp only [sign,region,Bool.false_eq_true,ite_false,V]
      linarith
    · simp only [sign,region,ite_true,one_mul,V]
      exact h
  let g := fun z => (A.card*sign)*v z - ((sign-δ)*2*edges A)*w z
  have hg : Integrable g := (hv.const_mul _).sub (hw.const_mul _)
  have avg : 0 ≤ ∫ z, g z := by
    change 0 ≤ ∫ z, (A.card*sign)*v z - ((sign-δ)*2*edges A)*w z
    rw [integral_sub (hv.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul,ew]
    linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) A.card)]
  have zero (z : Space d) (hz : w z = 0) : g z = 0 := by
    have emp : (A.filter fun x => z ∈ C x) = ∅ := by simpa [w,hit] using hz
    have nne (x : Space d) (hx : x ∈ A) : z ∉ closedBall x R := fun h => by
      have : x ∈ A.filter fun a => z ∈ C a := mem_filter.mpr ⟨hx,h⟩
      simp [emp] at this
    have ev : ((pairs A).filter fun p => z ∈ region R b p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ h
      obtain ⟨hxy,hrg⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
      cases b <;> simp [region,nne _ hx,nne _ hy] at hrg
    have zv : v z = 0 := by simp [v,hit,ev]
    simp [g,hz,zv]
  obtain ⟨z,hz,hgood⟩ := choose_hit g w hg hw (fun z => Nat.cast_nonneg _)
    (by rw [ew]; exact mul_pos (by exact_mod_cast hne.card_pos) pos) zero avg
  let B := A.filter fun x => z ∈ C x
  refine ⟨z,card_pos.mp (show 0 < B.card by exact_mod_cast (show (0:ℝ) < B.card from hz)),?_⟩
  change 0 ≤ (A.card*sign)*v z - ((sign-δ)*2*edges A)*(B.card:ℝ) at hgood
  change (if b then (1-δ)*(edges A : ℝ)*B.card ≤ (edges B : ℝ)*A.card else
                   ((edges A : ℝ)-edges (A \ B))*A.card ≤ (1+δ)*(edges A : ℝ)*B.card)
  unfold sign v hit at hgood
  cases b
  · have sub : pairs (A \ B) ⊆ pairs A := by
      intro p hp
      simp [pairs] at hp ⊢
      tauto
    have eq : ((pairs A).filter fun p => z ∈ region R false p) = pairs A \ pairs (A \ B) := by
      ext p
      simp only [pairs, region, B, C, mem_sdiff, mem_product, mem_filter, Bool.false_eq_true, ite_false, Set.mem_union]
      constructor
      · rintro ⟨hh,ha|hb⟩
        · exact ⟨hh, fun h => h.1.1.2 ⟨hh.1.1,ha⟩⟩
        · exact ⟨hh, fun h => h.1.2.2 ⟨hh.1.2,hb⟩⟩
      · rintro ⟨hh,h⟩
        refine ⟨hh,?_⟩
        by_contra! h'
        exact h ⟨⟨⟨hh.1.1,fun e => h'.1 e.2⟩,⟨hh.1.2,fun e => h'.2 e.2⟩⟩,hh.2⟩
    rw [eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),double,double] at hgood
    simp only [Bool.false_eq_true,ite_false] at hgood ⊢
    linarith
  · have eq : ((pairs A).filter fun p => z ∈ region R true p) = pairs B := by
      ext p
      simp [pairs,region,B,C]
      tauto
    rw [eq,double] at hgood
    simp only [ite_true] at hgood ⊢
    linarith
end
end IrisContact

namespace IrisContact
open Finset

theorem powers (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (_hm : 1 ≤ m) :
    (∑ i ∈ Icc 1 m, (i : ℝ)^(-1/(d : ℝ))) ≤
        (d : ℝ) / (d - 1 : ℝ) * (m : ℝ)^(1 - 1/(d : ℝ)) := by
  let r := 1 - 1/(d : ℝ)
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hd0).mpr hd')
  have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
  have h (i : ℕ) (hi : 1 ≤ i) :
      r * (i:ℝ)^(-1/(d:ℝ)) ≤ (i:ℝ)^r - ((i:ℝ)-1)^r := by
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have hp : (0:ℝ) < i := by linarith
    have hs : -1 ≤ -1/(i:ℝ) := (le_div_iff₀ hp).mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self hs hr.le hr1)
      (Real.rpow_nonneg hp.le r)
    rw [← Real.mul_rpow hp.le (by linarith : 0 ≤ 1 + -1/(i:ℝ)),
      show (i:ℝ)*(1 + -1/(i:ℝ)) = i-1 by field_simp; ring] at h1
    have h2 : (i:ℝ)^(-1/(d:ℝ)) = (i:ℝ)^r / i := by
      rw [show -1/(d:ℝ) = r-1 by unfold r; ring, Real.rpow_sub_one hp.ne']
    rw [h2]
    rw [show (i:ℝ)^r * (1+r*(-1/(i:ℝ))) = (i:ℝ)^r-r*((i:ℝ)^r/i) by ring] at h1
    linarith
  have ht := sum_le_sum (s:=Icc 1 m) (fun i hi => h i (mem_Icc.mp hi).1)
  rw [← mul_sum] at ht
  have telesc : (∑ i ∈ Icc 1 m, ((i:ℝ)^r - ((i:ℝ)-1)^r)) = (m:ℝ)^r := by
    clear _hm ht
    induction m with
    | zero => simp [Real.zero_rpow hr.ne']
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1), ih]
      push_cast
      ring_nf
  rw [telesc] at ht
  rw [show (d:ℝ)/(d-1) = r⁻¹ by unfold r; field_simp]
  exact (le_inv_mul_iff₀ hr).mpr ht

end IrisContact
namespace IrisContact
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem combine (hd : 2 ≤ d) (A B : Finset (Space d)) (sa : Sep A) (sb : Sep B) :
    ∃ T : Finset (Space d), T.card = A.card+B.card ∧ Sep T ∧ edges A+edges B ≤ edges T := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨v,hv⟩ := exists_norm_eq (Space d)
    (by positivity : 0 ≤ (∑ p ∈ A ×ˢ B, dist p.1 p.2) + 1)
  let C := B.image (fun y => v+y)
  have far (x : Space d) (hx : x ∈ A) (z : Space d) (hz : z ∈ C) : 1 ≤ dist x z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have h : dist x y ≤ ∑ p ∈ A ×ˢ B, dist p.1 p.2 :=
      Finset.single_le_sum (s:=A ×ˢ B) (a:=(x,y)) (f:=fun p : Space d × Space d => dist p.1 p.2)
        (fun p _ => dist_nonneg (x:=p.1) (y:=p.2)) (mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ A ×ˢ B)
    have hh := dist_triangle y x (v+y)
    rw [dist_comm y x,dist_comm y (v+y),dist_eq_norm (v+y),add_sub_cancel_right,hv] at hh
    linarith
  have dis : Disjoint A C := disjoint_left.mpr fun x hx hy => by
    have h := far x hx x hy
    rw [dist_self] at h
    exact one_pos.not_ge h
  have sc : Sep C := by
    intro x hx y hy hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [dist_add_left]
    exact sb p hp q hq fun he => hne (congrArg _ he)
  refine ⟨A ∪ C, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, show C.card = B.card from card_image_of_injective _ (add_right_injective v)]
  · intro x hx y hy hne
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact sa _ hx _ hy hne
    · exact far _ hx _ hy
    · rw [dist_comm]; exact far _ hy _ hx
    · exact sc _ hx _ hy hne
  · have inj : (pairs B).card ≤ (pairs C).card := by
      refine card_le_card_of_injOn (fun p => (v+p.1,v+p.2)) ?_ ?_
      · rintro ⟨x,y⟩ hp
        obtain ⟨hxy,e⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hxy).1,
          mem_image_of_mem _ (mem_product.mp hxy).2⟩, (dist_add_left _ _ _).trans e⟩
      · rintro ⟨x,y⟩ _ ⟨p,q⟩ _ he
        simpa using he
    have dd : Disjoint (pairs A) (pairs C) := disjoint_left.mpr fun _ hp hq =>
      disjoint_left.mp dis (mem_product.mp (mem_filter.mp hp).1).1
        (mem_product.mp (mem_filter.mp hq).1).1
    have inc : pairs A ∪ pairs C ⊆ pairs (A ∪ C) := by
      intro p hp
      simp [pairs] at hp ⊢
      tauto
    have h := card_le_card inc
    rw [card_union_of_disjoint dd] at h
    unfold edges
    omega

def extremal (d n : ℕ) := sSup {k : ℕ | ∃ A : Finset (Space d), A.card = n ∧ Sep A ∧ edges A = k}
def density (d : ℕ) := sSup {b : ℝ | ∃ n : ℕ, 0 < n ∧ b = (extremal d n : ℝ)/n}

theorem pack (d : ℕ) (hd : 2 ≤ d) :
    (∀ n, ∃ A : Finset (Space d), A.card = n ∧ Sep A ∧ edges A = extremal d n) ∧
    (∀ n m, extremal d n + extremal d m ≤ extremal d (n+m)) ∧
    (∀ n, (extremal d n : ℝ) ≤ density d * n) ∧ 0 ≤ density d ∧ density d ≤ (3 : ℝ)^d := by
  let S := fun n => {k : ℕ | ∃ A : Finset (Space d), A.card = n ∧ Sep A ∧ edges A = k}
  have ne (n : ℕ) : (S n).Nonempty := by
    induction n with
    | zero => exact ⟨_,∅, rfl, by simp [Sep],rfl⟩
    | succ n ih =>
      obtain ⟨_,A,ca,sa,_⟩ := ih
      obtain ⟨T,hT,sT,_⟩ := combine hd A {0} sa (by simp [Sep])
      exact ⟨_,T,by simpa [ca] using hT,sT,rfl⟩
  have ub (n : ℕ) : ∀ k ∈ S n, k ≤ 3^d*n := by
    rintro _ ⟨A,rfl,sA,rfl⟩
    exact crowd A sA
  have bd (n : ℕ) : BddAbove (S n) := ⟨_,ub n⟩
  have att (n : ℕ) : extremal d n ∈ S n := Nat.sSup_mem (ne n) (bd n)
  have ratio (n : ℕ) (hn : 0 < n) : (extremal d n : ℝ)/n ≤ (3:ℝ)^d := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    exact_mod_cast ub n _ (att n)
  have lhs (n : ℕ) (hn : 0 < n) : (extremal d n : ℝ)/n ≤ density d := by
    apply le_csSup (s:={b : ℝ | ∃ n : ℕ, 0 < n ∧ b = (extremal d n : ℝ)/n})
    · refine ⟨(3:ℝ)^d,?_⟩
      rintro _ ⟨k,hk,rfl⟩
      exact ratio k hk
    · exact ⟨n,hn,rfl⟩
  refine ⟨att, ?_, ?_, le_trans (by positivity) (lhs 1 (by decide)), ?_⟩
  · intro n m
    obtain ⟨A,ca,sa,ea⟩ := att n
    obtain ⟨B,cb,sb,eb⟩ := att m
    obtain ⟨T,ct,st,h⟩ := combine hd A B sa sb
    rw [ea,eb] at h
    exact h.trans (le_csSup (bd _) ⟨T,by rw [ct,ca,cb],st,rfl⟩)
  · intro n
    rcases n.eq_zero_or_pos with h|h
    · subst n
      have h0 := ub 0 _ (att 0)
      simp at h0
      simp [h0]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp (lhs _ h)
  · apply csSup_le
    · exact ⟨_,1,by decide,rfl⟩
    · rintro _ ⟨k,hk,rfl⟩
      exact ratio k hk
end
end IrisContact

namespace IrisContact
open Finset

theorem accum (F : ℕ → ℝ) (C : ℝ) (w : ℕ → ℝ)
    (anti : ∀ i m, 1 ≤ i → i ≤ m → w m ≤ w i)
    (step : ∀ m : ℕ, 1 ≤ m → ∃ j : ℕ, 0 < j ∧ j ≤ m ∧
      F m - F (m-j) ≤ (C + w m) * j) (m : ℕ) :
    F m - F 0 ≤ C*m + ∑ i ∈ Icc 1 m, w i := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : 1 ≤ m
    · obtain ⟨j,hj,hle,h⟩ := step m hm
      have tail : w m * j ≤ ∑ i ∈ Ioc (m-j) m, w i := by
        calc
          _ = ∑ _i ∈ Ioc (m-j) m, w m := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_sub_self hle, mul_comm]
          _ ≤ _ := sum_le_sum fun i hi => anti i m (by have := (mem_Ioc.mp hi).1; omega)
            (mem_Ioc.mp hi).2
      have split : (∑ i ∈ Icc 1 m, w i) =
          (∑ i ∈ Icc 1 (m-j), w i) + ∑ i ∈ Ioc (m-j) m, w i := by
        rw [← sum_union]
        · congr 1
          ext i
          simp only [mem_union, mem_Icc, mem_Ioc]
          omega
        · exact disjoint_left.mpr fun i hi hi' =>
            (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp hi').1
      have ih' := ih (m-j) (by omega)
      rw [Nat.cast_sub hle] at ih'
      rw [split]
      linarith
    · have : m = 0 := by omega
      simp [this]


theorem assemble
 (hpacking : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let f := fun n : ℕ => sSup {k : ℕ | ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = k}
    let β := sSup {b : ℝ | ∃ n : ℕ, 0 < n ∧ b = (f n : ℝ) / n}
    (∀ n, ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = f n) ∧
    (∀ n m, f n + f m ≤ f (n+m)) ∧
    (∀ n, (f n : ℝ) ≤ β * n) ∧ 0 ≤ β ∧ β ≤ (3 : ℝ)^d))
 (hinternal : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let δ := fun m : ℕ => 4 * Real.sqrt d * (m : ℝ)^(-1/(d : ℝ))
    ∀ (A : Finset E), A.Nonempty → sep A → ∀ m : ℕ, 1 ≤ m →
      ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧ B.card ≤ m ∧
        (1 - δ m) * (e A : ℝ) * B.card ≤ (e B : ℝ) * A.card))
 (hdeletion : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let δ := fun m : ℕ => 4 * Real.sqrt d * (m : ℝ)^(-1/(d : ℝ))
    ∀ (A : Finset E), A.Nonempty → sep A → ∀ m : ℕ, 1 ≤ m →
      ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧ B.card ≤ m ∧
        ((e A : ℝ) - e (A \ B)) * A.card ≤ (1 + δ m) * (e A : ℝ) * B.card))
 (hpower : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    ∀ m : ℕ, 1 ≤ m →
      (∑ i ∈ Finset.Icc 1 m, (i : ℝ)^(-1/(d : ℝ))) ≤
        (d : ℝ) / (d - 1 : ℝ) * (m : ℝ)^(1 - 1/(d : ℝ))))
 : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let f := fun n : ℕ => sSup {k : ℕ | ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = k}
    let β := sSup {b : ℝ | ∃ n : ℕ, 0 < n ∧ b = (f n : ℝ) / n}
    ∀ N m : ℕ, 1 ≤ m →
      |(f (N+m) : ℝ) - (f N : ℝ) - β*m| ≤
        (4 * (d : ℝ) * Real.sqrt d / (d - 1 : ℝ)) * β * (m : ℝ)^(1 - 1/(d : ℝ))) := by
  classical
  intro d hd E sep e f β N m hm
  obtain ⟨att,add,ub,hβ,_⟩ := hpacking d hd
  have hi := hinternal d hd
  have hu := hdeletion d hd
  let a := 4 * Real.sqrt d
  let u := fun t : ℕ => (t : ℝ)^(-1/(d : ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have anti (c : ℝ) (hc : 0 ≤ c) (i t : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
      c*a*u t ≤ c*a*u i := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc ha)
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hi : (0 : ℝ) < i)
      (by exact_mod_cast hit) (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have best (A : Finset E) (hA : sep A) (k : ℕ) (hk : A.card = k) :
      (e A : ℝ) ≤ f k := by
    apply Nat.cast_le.mpr
    apply le_csSup (s := {v : ℕ | ∃ B : Finset E, B.card = k ∧ sep B ∧ e B = v})
    · refine ⟨k*k, ?_⟩
      rintro _ ⟨B,hB,_,rfl⟩
      change e B ≤ k*k
      unfold e
      exact (Nat.div_le_self _ _).trans ((card_filter_le _ _).trans (by rw [card_product,hB]))
    · exact ⟨A,hk,hA,rfl⟩
  have lower (n : ℕ) (hn : 0 < n) :
      (f n : ℝ) / n * ((m : ℝ) - a * ∑ i ∈ Icc 1 m, u i) ≤
      (f (N+m) : ℝ) - f N := by
    let c := (f n : ℝ) / n
    have hc : 0 ≤ c := by unfold c; positivity
    obtain ⟨X,hX,sX,eX⟩ := att n
    have Xne : X.Nonempty := card_pos.mp (hX.symm ▸ hn : 0 < X.card)
    have H := accum (fun t => -(f (N+t) : ℝ)) (-c) (fun t => c*a*u t) (anti c hc) (by
      intro t ht
      obtain ⟨B,sub,ne,sz,h⟩ := hi X Xne sX t ht
      refine ⟨B.card,ne.card_pos,sz,?_⟩
      have b := best B (fun x hx y hy hne => sX x (sub hx) y (sub hy) hne) B.card rfl
      have plus : (f (N+(t-B.card)) : ℝ) + f B.card ≤ f (N+t) := by
        exact_mod_cast (show f (N+(t-B.card)) + f B.card ≤ f (N+t) by
          simpa only [Nat.add_assoc,Nat.sub_add_cancel sz] using add (N+(t-B.card)) B.card)
      have h' : (1 - a*u t)*c*B.card ≤ e B := by
        unfold c
        rw [← mul_div_assoc, div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
        rw [hX,eX] at h
        exact h
      linarith) m
    simp only [Nat.add_zero, ← mul_sum] at H
    change c * _ ≤ _
    linarith
  have lo : β * ((m : ℝ) - a * ∑ i ∈ Icc 1 m, u i) ≤
        (f (N+m) : ℝ) - f N := by
    by_cases pos : 0 < (m : ℝ) - a * ∑ i ∈ Icc 1 m, u i
    · apply (le_div_iff₀ pos).mp
      apply csSup_le
      · exact ⟨(f 1 : ℝ)/1, 1, by decide, by norm_num⟩
      · rintro _ ⟨n,hn,rfl⟩
        exact (le_div_iff₀ pos).mpr (lower n hn)
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hβ (le_of_not_gt pos)) (sub_nonneg.mpr ?_)
      exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (add N m))
  have up := accum (fun t => (f (N+t) : ℝ)) β (fun t => β*a*u t) (anti β hβ) (by
    intro t ht
    obtain ⟨X,hX,sX,eX⟩ := att (N+t)
    have Xne : X.Nonempty := card_pos.mp (by rw [hX]; omega)
    obtain ⟨B,sub,ne,sz,h⟩ := hu X Xne sX t ht
    refine ⟨B.card,ne.card_pos,sz,?_⟩
    have b := best (X \ B) (fun x hx y hy hne =>
      sX x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hne)
      (N+(t-B.card)) (by rw [card_sdiff_of_subset sub,hX]; omega)
    rw [hX,eX] at h
    have ht' : 0 < (↑(N+t) : ℝ) := by exact_mod_cast (show 0 < N+t by omega)
    refine le_trans (sub_le_sub_left b _) ((mul_le_mul_iff_left₀ ht').mp ?_)
    have hpos : 0 ≤ 1 + a*u t := by unfold u; positivity
    refine h.trans ?_
    calc
      _ ≤ (1 + a*u t)*(β*↑(N+t))*B.card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ub (N+t)) hpos) (by positivity)
      _ = _ := by ring) m
  simp only [Nat.add_zero, ← mul_sum] at up
  have err : β*a*(∑ i ∈ Icc 1 m, u i) ≤
        (4 * (d : ℝ) * Real.sqrt d / (d - 1 : ℝ)) * β * (m : ℝ)^(1 - 1/(d : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (hpower d hd m hm) (mul_nonneg hβ ha)).trans ?_
    unfold a
    exact le_of_eq (by ring)
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans err

end IrisContact


namespace IrisContact
open Finset Metric MeasureTheory
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem window (d : ℕ) (hd : 2 ≤ d) (A : Finset (Space d)) (hne : A.Nonempty) (sa : Sep A)
    (m : ℕ) (hm : 1 ≤ m) (b : Bool) :
    let δ := 4 * Real.sqrt d * (m : ℝ)^(-1/(d : ℝ))
    ∃ B : Finset (Space d), B ⊆ A ∧ B.Nonempty ∧ B.card ≤ m ∧
      (if b then (1-δ)*(edges A : ℝ)*B.card ≤ (edges B : ℝ)*A.card else
                   ((edges A : ℝ)-edges (A \ B))*A.card ≤ (1+δ)*(edges A : ℝ)*B.card) := by
  intro δ
  suffices win : ∃ R : ℝ, 0 < R ∧
      (∀ z : Space d, (A.filter fun x => z ∈ closedBall x R).card ≤ m) ∧
      ∀ x y : Space d, dist x y = 1 →
        (1-δ)*volume.real (closedBall x R) ≤ volume.real (closedBall x R ∩ closedBall y R) by
    obtain ⟨R,hr,size,hl⟩ := win
    obtain ⟨z,hz,h⟩ := pick A hne R δ hr hl b
    exact ⟨_,filter_subset _ _,hz,size z,h⟩
  rcases hm.eq_or_lt with h|h
  · subst m
    refine ⟨1/4,by norm_num,?_,?_⟩
    · intro z
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,h1⟩ := mem_filter.mp hx
      obtain ⟨hy,h2⟩ := mem_filter.mp hy
      by_contra hne'
      linarith [sa x hx y hy hne', mem_closedBall.mp h1, mem_closedBall.mp h2,
        dist_triangle_left x y z, dist_comm z x, dist_comm z y]
    · intro x y _
      have hδ : 1 ≤ δ := by
        unfold δ
        rw [Nat.cast_one,Real.one_rpow,mul_one]
        have h1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
        linarith
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ) measureReal_nonneg).trans
        measureReal_nonneg
  · let t := (m:ℝ)^(1/(d:ℝ))
    have ht : 1 < t := Real.one_lt_rpow (by exact_mod_cast h) (by positivity)
    refine ⟨(t-1)/2,by linarith,?_,Conjectures.Erdos.Cn1084Lens d hd m h⟩
    intro z
    have small := cap (A.filter fun x => z ∈ closedBall x ((t-1)/2))
      (fun x hx y hy he => sa x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 he)
      z t (by linarith) (fun x hx => by rw [dist_comm]; exact mem_closedBall.mp (mem_filter.mp hx).2)
    have htval : t^d = (m:ℝ) := by
      unfold t
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact Nat.cast_le.mp (small.trans_eq htval)
end
end IrisContact


theorem Conjectures.Erdos.Cn1084Increments : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let f := fun n : ℕ => sSup {k : ℕ | ∃ A : Finset E, A.card = n ∧ sep A ∧ e A = k}
    let β := sSup {b : ℝ | ∃ n : ℕ, 0 < n ∧ b = (f n : ℝ) / n}
    ∀ N m : ℕ, 1 ≤ m →
      |(f (N+m) : ℝ) - (f N : ℝ) - β*m| ≤
        (4 * (d : ℝ) * Real.sqrt d / (d - 1 : ℝ)) * β * (m : ℝ)^(1 - 1/(d : ℝ))) := by

  apply IrisContact.assemble IrisContact.pack _ _ IrisContact.powers
  · intro d hd _E _s _e _δ A ne sa m hm
    exact IrisContact.window d hd A ne sa m hm true
  · intro d hd _E _s _e _δ A ne sa m hm
    exact IrisContact.window d hd A ne sa m hm false
