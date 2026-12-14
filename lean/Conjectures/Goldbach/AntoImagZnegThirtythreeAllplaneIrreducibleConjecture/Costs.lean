import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Mean
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Discrete

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Expense.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41

variable {ι X : Type*} [DecidableEq ι]
variable {s d e : Finset ι} {i : ι} {w g : ι → ℝ} {t u y : ℝ} {a : Weight X} {m : ι → X → Prop}


def bill (E : Finset ι → ℝ) (k : ℕ) (w : ι → ℝ) (s : Finset ι) (t : ℝ) :=
  ∑ q ∈ cut w s t, (k:ℝ)^q.card * E q

def spread (E : Finset ι → ℝ) (g : ι → ℝ) (q : Finset ι) : ℝ :=
  ∑ r ∈ q.powerset, 2^r.card * E r * coeff (odds g) (q \ r)

variable {E : Finset ι → ℝ}

omit [DecidableEq ι] in
theorem bill_nonneg (h : ∀ q, 0 ≤ E q) (k : ℕ) (w : ι → ℝ) (s : Finset ι) (t : ℝ) :
    0 ≤ bill E k w s t := sum_nonneg fun _ _ => mul_nonneg (by positivity) (h _)

theorem spread_nonneg (hg : Regular g s) (h : ∀ q, 0 ≤ E q) (hd : d ⊆ s) :
    0 ≤ spread E g d :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by positivity) (h _))
    (hg.coeff_nonneg (sdiff_subset.trans hd))

theorem prod_ceil (hg : Regular g s) (k : ℕ) :
    (∑ d ∈ s.powerset, (k:ℝ)^d.card * coeff (odds g) d) ≤ (V g s)⁻¹ ^ k := by
  have he : (∑ d ∈ s.powerset, (k:ℝ)^d.card * coeff (odds g) d) =
      ∏ i ∈ s, ((k:ℝ) * odds g i + 1) := by
    simp only [prod_add,prod_mul_distrib,prod_const,one_pow,mul_one,coeff]
  rw [he,V,← prod_inv_distrib,← prod_pow]
  refine Finset.prod_le_prod₀ (fun i hi => by have := hg.odds_nonneg hi;positivity) ?_
  intro i hi
  have eq : (1-g i)⁻¹ = 1 + odds g i := by
    apply mul_right_cancel₀ (hg.pos hi).ne'
    rw [inv_mul_cancel₀ (hg.pos hi).ne',add_mul,one_mul,mul_comm (odds g i),hg.odds_eq hi]
    ring
  rw [eq,add_comm]
  exact one_add_mul_le_pow (by linarith [hg.odds_nonneg hi]) k

theorem spread_aux (hg : Regular g s) (h : ∀ q, 0 ≤ E q) (k : ℕ)
    (r : Finset ι) :
    (∑ q ∈ (cut w s t).filter (r ⊆ ·),
      (k:ℝ)^q.card * (2^r.card * E r * coeff (odds g) (q \ r))) ≤
      (↑(2*k):ℝ)^r.card * E r * (V g s)⁻¹ ^ k := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_ceil hg k)
    (mul_nonneg (by positivity) (h r)))
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun q => q \ r)
  · intro q hq p hp he
    simpa only [sdiff_union_of_subset (mem_filter.mp hq).2,
      sdiff_union_of_subset (mem_filter.mp hp).2] using congrArg (· ∪ r) he
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_powerset.mpr (sdiff_subset.trans (mem_cut.mp (mem_filter.mp hp).1).1)
  · intro q hq
    have he : (k:ℝ)^q.card = k^r.card * (k:ℝ)^(q \ r).card := by
      rw [← pow_add,card_sdiff_of_subset (mem_filter.mp hq).2,
        Nat.add_sub_of_le (card_le_card (mem_filter.mp hq).2)]
    rw [he,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    exact le_of_eq (by ring)
  · intro q hq _
    exact mul_nonneg (mul_nonneg (by positivity) (h r))
      (mul_nonneg (by positivity) (hg.coeff_nonneg (mem_powerset.mp hq)))

theorem bill_spread (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ q, 0 ≤ E q) (k : ℕ) :
    bill (spread E g) k w s t ≤ bill E (2*k) w s t * (V g s)⁻¹ ^ k := by
  have eq (q) (hq : q ∈ cut w s t) :
      q.powerset = (cut w s t).filter (· ⊆ q) := by
    ext r
    rw [mem_powerset,mem_filter,iff_comm,and_iff_right_iff_imp]
    obtain ⟨hq₁,hq₂⟩ := mem_cut.mp hq
    exact fun hr => mem_cut.mpr ⟨hr.trans hq₁,
      (wt_mono (fun i hi => hw _ (hq₁ hi)) hr).trans hq₂⟩
  unfold bill spread
  conv_lhs =>
    arg 2
    ext q
    rw [mul_sum]
  have he := sum_congr (s₁ := cut w s t) (s₂ := cut w s t) rfl fun q hq =>
    congrArg (fun U => ∑ r ∈ U,
      (k:ℝ)^q.card * (2^r.card * E r * coeff (odds g) (q \ r))) (eq q hq)
  apply he.le.trans
  simp only [sum_filter]
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun r _ => by rw [← sum_filter];exact spread_aux hg h k r


theorem unions (hw : ∀ i ∈ s, 0 ≤ w i) (ht : 2*u ≤ t)
    (h : ∀ q ⊆ s, 0 ≤ E q) :
    (∑ d ∈ cut w s u, ∑ e ∈ cut w s u, E (d ∪ e)) ≤ bill E 4 w s t := by
  let V (q : Finset ι) := q.powerset ×ˢ q.powerset
  let W := (cut w s t).sigma V
  have he : bill E 4 w s t = ∑ r ∈ W, E r.1 := by
    rw [sum_sigma]
    unfold bill
    refine sum_congr rfl fun q hq => ?_
    simp only [sum_const,nsmul_eq_mul,V,card_product,card_powerset,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  rw [he,← sum_product']
  let f (r : Finset ι × Finset ι) : Σ _ : Finset ι, Finset ι × Finset ι :=
    ⟨r.1 ∪ r.2,r⟩
  apply sum_le_sum_of_injOn f
  · exact fun _ _ _ _ eq => congrArg (fun z : Σ _ : Finset ι, Finset ι × Finset ι => z.2) eq
  · intro r hr
    obtain ⟨⟨d,e⟩,hde,rfl⟩ := mem_image.mp hr
    obtain ⟨hd,he⟩ := mem_product.mp hde
    obtain ⟨hd,h₁⟩ := mem_cut.mp hd
    obtain ⟨he,h₂⟩ := mem_cut.mp he
    have hu := union_subset hd he
    exact mem_sigma.mpr ⟨mem_cut.mpr ⟨hu,(wt_union (fun _ hi => hw _ (hu hi))).trans
      (by linarith)⟩,mem_product.mpr ⟨mem_powerset.mpr subset_union_left,
      mem_powerset.mpr subset_union_right⟩⟩
  · exact fun _ _ => le_rfl
  · exact fun r hr _ => h _ (mem_cut.mp (mem_sigma.mp hr).1).1

end Sieve
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Moments.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41

variable {ι X : Type*} [DecidableEq ι]
variable {s d e : Finset ι} {i : ι} {w g : ι → ℝ} {t u y : ℝ} {a : Weight X} {m : ι → X → Prop}


def hit (m : ι → X → Prop) (i : ι) (x : X) := bit (m i x)
def center (m : ι → X → Prop) (g : ι → ℝ) (i : ι) (x : X) := hit m i x - g i
def moment (a : Weight X) (f : ι → X → ℝ) (d : Finset ι) :=
  a (fun x => ∏ i ∈ d, f i x)
def err (a : Weight X) (f : ι → X → ℝ) (p : ι → ℝ) (y : ℝ) (d : Finset ι) :=
  |moment a f d - y * coeff p d|

def cap (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (s : Finset ι) (y t : ℝ) :=
  bill (err a (hit m) g y) 8 w s t * (V g s)⁻¹ ^ 4

def screened (a : Weight X) (m : ι → X → Prop) (s : Finset ι) :=
  a (fun x => bit (safe m s x))

omit [DecidableEq ι] in
theorem cap_nonneg (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (s : Finset ι) (y t : ℝ) : 0 ≤ cap a m g w s y t :=
  mul_nonneg (bill_nonneg (fun _ => abs_nonneg _) _ _ _ _) (by positivity)

variable {f : ι → X → ℝ} {b c p : ι → ℝ}

theorem transform (a : Weight X) (f : ι → X → ℝ) (b c : ι → ℝ) (d : Finset ι) :
    moment a (fun i x => c i * f i x + b i) d =
    ∑ r ∈ d.powerset, moment a f r * coeff c r * coeff b (d \ r) := by
  have he (x : X) : (∏ i ∈ d, (c i * f i x + b i)) =
      ∑ r ∈ d.powerset, (∏ i ∈ r, f i x) * coeff c r * coeff b (d \ r) := by
    rw [prod_add]
    exact sum_congr rfl fun r _ => by rw [prod_mul_distrib,mul_comm];unfold coeff;ring
  unfold moment
  simp_rw [he]
  rw [a.sum]
  refine sum_congr rfl fun r _ => ?_
  rw [a.const_mul,a.const_mul]

theorem transfer (_hg : Regular g s) (_hd : d ⊆ s)
    (hb : ∀ i ∈ d, |b i| ≤ odds g i) (hc : ∀ i ∈ d, |c i| ≤ 2) :
    err a (fun i x => c i * f i x + b i) (fun i => c i * p i + b i) y d ≤
      spread (err a f p y) g d := by
  have he : y * coeff (fun i => c i * p i + b i) d =
      ∑ r ∈ d.powerset, y * coeff p r * coeff c r * coeff b (d \ r) := by
    unfold coeff
    rw [prod_add,mul_sum]
    exact sum_congr rfl fun r _ => by rw [prod_mul_distrib];ring
  rw [err,transform,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hcr : |coeff c r| ≤ 2^r.card := by
    rw [coeff,Finset.abs_prod,← prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun _ hi =>
      hc _ ((mem_powerset.mp hr) hi)
  have hbr : |coeff b (d \ r)| ≤ coeff (odds g) (d \ r) := by
    rw [coeff,Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun _ hi =>
      hb _ (mem_sdiff.mp hi).1
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,mul_comm _ |coeff c r|]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcr (abs_nonneg _)) hbr
    (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _))

theorem center_err (hg : Regular g s) (hd : d ⊆ s) :
    err a (hit m) g y d ≤ spread (err a (center m g) (fun _ => 0) y) g d := by
  have h := transfer (a:=a) (f:=center m g) (p:=fun _ => 0) (y:=y)
    (b:=g) (c:=fun _ => 1) hg hd
    (fun i hi => (abs_of_nonneg (hg _ (hd hi)).1).le.trans (hg.g_le_odds (hd hi)))
    (by simp)
  simpa only [one_mul,zero_add,center,sub_add_cancel] using h

theorem cap_center (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) :
    cap a m g w s y t ≤
      bill (err a (center m g) (fun _ => 0) y) 16 w s t * (V g s)⁻¹ ^ 12 := by
  rw [show 12 = 8 + 4 from rfl,pow_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (bill_spread hg hw (fun _ => abs_nonneg _) 8)
  exact sum_le_sum fun _ hq => mul_le_mul_of_nonneg_left
    (center_err hg (mem_cut.mp hq).1) (by positivity)

omit [DecidableEq ι] in
theorem count_moment (x : Finset X) :
    moment (Weight.counting x) (hit m) d = tally x m d := by
  rw [moment,Weight.count]
  simp only [hit,bit,prod_ite_zero,prod_const_one,tally,sum_boole]
  congr 2
  ext z
  simp only [mem_filter,allHit]

theorem cap_count {x : Finset X} {ε : ℝ} (hg : Regular g s)
    (h : Level x m w g s y ε t) (hp : 0 ≤ ε*y) :
    cap (Weight.counting x) m g w s y t ≤ ε*y*(V g s)⁻¹ ^ 12 := by
  rw [show 12 = 8 + 4 from rfl,pow_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_ceil hg 8) hp)
  rw [mul_sum]
  refine le_trans (b:=∑ d ∈ cut w s t, ε*y*((↑(8:ℕ):ℝ)^d.card * coeff (odds g) d))
    (sum_le_sum fun d hd => ?_) ?_
  · obtain ⟨hs,ht⟩ := mem_cut.mp hd
    rw [err,count_moment,mul_left_comm (ε*y)]
    exact mul_le_mul_of_nonneg_left ((h d hs ht).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i hi => (hg _ (hs hi)).1) fun _ hi => hg.g_le_odds (hs hi)) hp))
      (by positivity)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ =>
      mul_nonneg hp (mul_nonneg (by positivity) (hg.coeff_nonneg (mem_powerset.mp hd)))

end Sieve
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Branch.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41

variable {ι X : Type*} [DecidableEq ι]
variable {s d e : Finset ι} {i : ι} {w g : ι → ℝ} {t u y : ℝ} {a : Weight X} {m : ι → X → Prop}


def strike (a : Weight X) (m : ι → X → Prop) (i : ι) :=
  a.restrict (hit m i) (fun _ => bit_nonneg _)

theorem struck (a : Weight X) (m : ι → X → Prop) (hi : i ∉ d) (g : ι → ℝ) (y : ℝ) :
    err (strike a m i) (hit m) g (y*g i) d = err a (hit m) g y (insert i d) := by
  simp only [err,moment,prod_insert hi,coeff_insert _ hi,mul_assoc]
  rfl

theorem balance (a : Weight X) (m : ι → X → Prop) (s : Finset ι) (i : ι) :
    screened a m (insert i s) + screened (strike a m i) m s = screened a m s := by
  change a _ + a (fun x => hit m i x * bit (safe m s x)) = a _
  rw [← a.add]
  refine a.congr fun x => ?_
  have hs : safe m (insert i s) x ↔ ¬ m i x ∧ safe m s x := by simp [safe]
  by_cases h : m i x <;> simp [hit,bit,h,hs]

theorem fork (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (hi : i ∉ s)
    (y t : ℝ) :
    bill (err a (hit m) g y) 8 w s t +
    bill (err (strike a m i) (hit m) g (y*g i)) 8 w s (t-w i) ≤
    bill (err a (hit m) g y) 8 w (insert i s) t := by
  unfold bill
  rw [← sum_filter_add_sum_filter_not (cut w (insert i s) t) (i ∈ ·)]
  conv_rhs => rw [add_comm]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
  · intro d hd
    obtain ⟨hs,ht⟩ := mem_cut.mp hd
    exact mem_filter.mpr ⟨mem_cut.mpr ⟨hs.trans (subset_insert _ _),ht⟩,fun h => hi (hs h)⟩
  · exact fun _ _ _ => mul_nonneg (by positivity) (abs_nonneg _)
  apply sum_le_sum_of_injOn (insert i)
  · intro d hd e he h
    have hn : i ∉ d := fun h => hi ((mem_cut.mp hd).1 h)
    have hn' : i ∉ e := fun h => hi ((mem_cut.mp he).1 h)
    simpa only [erase_insert hn,erase_insert hn'] using congrArg (fun d => erase d i) h
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    obtain ⟨hs,ht⟩ := mem_cut.mp hq
    have hn : i ∉ q := fun h => hi (hs h)
    refine mem_filter.mpr ⟨mem_cut.mpr ⟨insert_subset_insert i hs,?_⟩,mem_insert_self ..⟩
    rw [wt,sum_insert hn,add_comm]
    exact le_sub_iff_add_le.mp ht
  · intro d hd
    have hn : i ∉ d := fun h => hi ((mem_cut.mp hd).1 h)
    rw [struck a m hn,card_insert_of_notMem hn,pow_succ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num))
        (abs_nonneg _)
  · exact fun _ _ _ => mul_nonneg (by positivity) (abs_nonneg _)

theorem cap_fork (hg : Regular g (insert i s)) (hi : i ∉ s)
    (a : Weight X) (m : ι → X → Prop) (w : ι → ℝ) (y t : ℝ) :
    cap a m g w s y t + cap (strike a m i) m g w s (y*g i) (t-w i) ≤
    cap a m g w (insert i s) y t := by
  unfold cap
  rw [← add_mul]
  have hv := (hg.sub (subset_insert i s)).V_pos
  have hv' := hg.V_pos
  exact mul_le_mul (fork a m g w hi y t) (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ hv' (hg.V_le (subset_insert _ _))) _) (by positivity)
        (bill_nonneg (fun _ => abs_nonneg _) _ _ _ _)

omit [DecidableEq ι] in
theorem cap_empty (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (y : ℝ) (ht : 0 ≤ t) :
    cap a m g w ∅ y t = |screened a m ∅ - y| := by
  have h : cut w ∅ t = {∅} := by
    ext d
    rw [mem_cut,mem_singleton,subset_empty]
    exact ⟨And.left,fun hd => ⟨hd,by rw [hd];simpa [wt] using ht⟩⟩
  simp [cap,bill,h,err,moment,coeff,V,screened,safe,bit]

end Sieve
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Weighted.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41

variable {ι X : Type*} [DecidableEq ι]
variable {s d e : Finset ι} {i : ι} {w g : ι → ℝ} {t u y : ℝ} {a : Weight X} {m : ι → X → Prop}


theorem cross_bound (hg : Regular g s) (hd : d ⊆ s) (he : e ⊆ s) :
    a (fun x => score g m d x * score g m e x) ≤
    y * (if d = e then coeff (odds g) d else 0) + spread (err a (hit m) g y) g (d ∪ e) := by
  let b (i : ι) := both d e i (odds g i)
  let c (i : ι) := both d e i (-1) - b i
  have hb (i) (hi : i ∈ d ∪ e) : |b i| ≤ odds g i := by
    have hn := hg.odds_nonneg (union_subset hd he hi)
    have ho := hg.odds_le (union_subset hd he hi)
    unfold b both
    rw [abs_mul]
    rw [mem_union] at hi
    split_ifs <;> simp only [abs_of_nonneg hn,abs_one,one_mul,mul_one] <;>
      first | exact le_rfl | exact mul_le_of_le_one_right hn ho | tauto
  have hc (i) (hi : i ∈ d ∪ e) : |c i| ≤ 2 := by
    have ha : |both d e i (-1)| = 1 := by unfold both; split_ifs <;> norm_num
    apply (abs_sub _ _).trans
    linarith [hb i hi,hg.odds_le (union_subset hd he hi)]
  have h := transfer (a:=a) (f:=hit m) (p:=g) (y:=y) hg (union_subset hd he) hb hc
  have ha : (fun x => score g m d x * score g m e x) =
      (fun x => ∏ i ∈ d ∪ e, (c i * hit m i x + b i)) := by
    ext x
    rw [cross]
    refine prod_congr rfl fun i _ => ?_
    unfold c hit bit b
    split <;> ring
  have hm : coeff (fun i => c i * g i + b i) (d ∪ e) =
      if d = e then coeff (odds g) d else 0 := by
    rw [← orthogonal hg hd e he]
    exact prod_congr rfl fun i _ => by unfold c b;ring
  rw [err,hm,moment,← ha] at h
  linarith [(le_abs_self _).trans h]

set_option maxHeartbeats 620000 in
theorem square_bound (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) (hu : 2*u ≤ t) :
    a (fun x => (test m g w s u x)^2) ≤ y * H g w s u + cap a m g w s y t := by
  let U := cut w s u
  have eq : a (fun x => (test m g w s u x)^2) =
      ∑ d ∈ U, ∑ e ∈ U, a (fun x => score g m d x * score g m e x) := by
    simp only [test,sq,sum_mul,mul_sum]
    rw [a.sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun e _ => a.sum U (fun d x => score g m d x * score g m e x)
  rw [eq]
  have hx (d) (hd : d ∈ U) (e) (he : e ∈ U) :=
    cross_bound (a:=a) (m:=m) (y:=y) hg (mem_cut.mp hd).1 (mem_cut.mp he).1
  apply (sum_le_sum fun d hd => sum_le_sum (hx d hd)).trans
  simp only [sum_add_distrib,← mul_sum]
  rw [sum_diagonal]
  refine add_le_add le_rfl ((unions (E:=spread (err a (hit m) g y) g) hw hu (fun _ hq =>
    spread_nonneg hg (fun _ => abs_nonneg _) hq)).trans ?_)
  exact bill_spread (E:=err a (hit m) g y) hg hw (fun _ => abs_nonneg _) 4

theorem weighted_upper (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : 0 ≤ u) (hut : 2*u ≤ t) :
    screened a m s ≤ y * V g s * (cdf g w s u)⁻¹ + cap a m g w s y t := by
  have hh := H_ge hg w hu
  have hp := zero_lt_one.trans_le hh
  have hv := hg.V_pos
  apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
  have hl : screened a m s * (H g w s u)^2 ≤ a (fun x => (test m g w s u x)^2) := by
    rw [screened,← a.const_mul]
    apply a.mono
    intro x
    by_cases h : safe m s x
    · have eq : test m g w s u x = H g w s u :=
        sum_congr rfl fun d hd =>
          prod_congr rfl fun i hi => ite_eq_right (h i ((mem_cut.mp hd).1 hi))
      rw [bit_yes h,one_mul,eq]
    · rw [bit_no h,zero_mul]
      exact sq_nonneg _
  apply (hl.trans (square_bound (y:=y) hg hw hut)).trans
  rw [cdf_eq,add_mul,show y * V g s * (V g s * H g w s u)⁻¹ * H g w s u ^ 2 =
    y * H g w s u by field_simp]
  exact add_le_add le_rfl (le_mul_of_one_le_right (cap_nonneg ..) (one_le_pow₀ hh))

end Sieve
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Balance.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41

variable {ι X : Type*} [DecidableEq ι]
variable {s d e : Finset ι} {i : ι} {w g : ι → ℝ} {t u y : ℝ} {a : Weight X} {m : ι → X → Prop}


def Control (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ)
    (s : Finset ι) (y t σ b : ℝ) : Prop :=
  σ * (screened a m s - y * V g s) ≤ y * V g s * b + cap a m g w s y t

variable {σ b c ρ : ℝ}

omit [DecidableEq ι] in
theorem Control.enlarge (h : Control a m g w s y t σ b) (hy : 0 ≤ y)
    (hg : Regular g s) (hb : b ≤ c) : Control a m g w s y t σ c :=
  h.trans (add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg hy hg.V_pos.le)) le_rfl)

omit [DecidableEq ι] in
theorem empty (a : Weight X) (m : ι → X → Prop) (g w : ι → ℝ) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hσ : |σ| ≤ 1) (hb : 0 ≤ b) : Control a m g w ∅ y t σ b := by
  rw [Control,cap_empty a m g w y ht,show V g ∅ = 1 by simp [V],mul_one]
  exact (le_abs_self _).trans (by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (le_add_of_nonneg_left (mul_nonneg hy hb)))

theorem upper (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hut : 2*u ≤ t) (h : 1 ≤ cdf g w s u * (1+b)) :
    Control a m g w s y t 1 b := by
  rw [mul_comm] at h
  have hb := (inv_le_iff_one_le_mul₀ (cdf_pos hg w hu)).mpr h
  have he := (weighted_upper (a:=a) (m:=m) (y:=y) hg hw hu hut).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg hy hg.V_pos.le)) le_rfl)
  rw [Control]
  linarith

theorem combine (hg : Regular g s) (hd : d ⊆ s)
    (h : Control a m g w d y t σ b)
    (hs : ∀ i ∈ s, ∀ e ⊆ s, i ∉ e → Control (strike a m i) m g w e (y*g i) (t-w i) (-σ) c) :
    σ * (screened a m s - y * V g s) ≤
      y * V g d * (b+c) - y * V g s * c + cap a m g w s y t := by
  refine grow (P:=fun e => σ * (screened a m e - y * V g e) ≤
    y * V g d * (b+c) - y * V g e * c + cap a m g w e y t) hd ?_ ?_
  · unfold Control at h
    linarith
  intro i hi e he hn ih
  have hc := cap_fork (hg.sub (insert_subset hi he)) hn a m w y t
  have hp := hs i hi e he hn
  unfold Control at hp
  rw [V_insert _ hn,eq_sub_of_add_eq (balance a m e i)]
  linarith

theorem step (hg : Regular g s) (hy : 0 ≤ y) (hd : d ⊆ s)
    (h : Control a m g w d y t σ b)
    (hs : ∀ i ∈ s, ∀ e ⊆ s, i ∉ e → Control (strike a m i) m g w e (y*g i) (t-w i) (-σ) c)
    (hr : V g d ≤ V g s * ρ) (hb : 0 ≤ b+c) {b' : ℝ} (hb' : ρ*(b+c) ≤ b'+c) :
    Control a m g w s y t σ b' := by
  refine (combine hg hd h hs).trans (add_le_add ?_ le_rfl)
  rw [sub_le_iff_le_add,← mul_add]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hy) hb)
    (by rw [← mul_assoc,mul_assoc _ ρ];exact mul_le_mul_of_nonneg_left hb' (mul_nonneg hy hg.V_pos.le))

end Sieve
end Irred33
end
end
