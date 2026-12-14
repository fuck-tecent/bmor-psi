import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Discrete
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Distribution
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Abel
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYClassPrimeTheorem
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.ProbabilityTable

-- Adapted from littlett0704, AgfImagZnegTwentyoneIrreducibleAllplaneConjecture, 03cd43662, and andrewli06, ed5f9ad1f (Apache-2.0).

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Mean.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

/-- A finite positive linear functional. -/
structure Weight (X : Type*) where
  val : (X → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ val f

namespace Weight

variable {X Y : Type*}

instance : CoeFun (Weight X) (fun _ => (X → ℝ) → ℝ) := ⟨fun u => u.val⟩

variable (u : Weight X) (f g : X → ℝ)

theorem nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ u f := u.pos f hf

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : u f = u g := congrArg u (funext h)

theorem zero : u (fun _ => 0) = 0 := map_zero u.val
theorem add : u (fun x => f x + g x) = u f + u g := map_add u.val f g
theorem sub : u (fun x => f x - g x) = u f - u g := map_sub u.val f g
theorem mul (c : ℝ) : u (fun x => c * f x) = c * u f := map_smul u.val c f
theorem const_mul (c : ℝ) : u (fun x => f x * c) = u f * c := by
  simp only [mul_comm _ c, u.mul]
theorem divide (c : ℝ) : u (fun x => f x / c) = u f / c := by
  simp only [div_eq_mul_inv,u.const_mul]

theorem const (c : ℝ) : u (fun _ => c) = c * u (fun _ => 1) := by
  simpa only [mul_one] using u.mul (fun _ => 1) c

theorem sum {ι : Type*} (s : Finset ι) (F : ι → X → ℝ) :
    u (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, u (F i) := by
  simpa only [← Finset.sum_apply, show (fun f => u f) = u.val from rfl] using map_sum u.val F s

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : u f ≤ u g := by
  have h₀ := u.nonneg (fun x => g x - f x) fun x => sub_nonneg.mpr (h x)
  rwa [u.sub,sub_nonneg] at h₀

theorem abs : |u f| ≤ u (fun x => |f x|) := by
  rw [abs_le]
  refine ⟨neg_le.mp ?_,u.mono fun _ => le_abs_self _⟩
  rw [← neg_one_mul, ← u.mul]
  exact u.mono (f:=fun x => (-1) * f x) (g:=fun x => |f x|)
      (fun x => by simpa only [neg_one_mul] using neg_le_abs (f x))

def On (P : X → Prop) : Prop :=
  ∀ f g : X → ℝ, (∀ x, P x → f x ≤ g x) → u f ≤ u g

theorem On.congr {P : X → Prop} {u : Weight X} (h : u.On P)
    {f g : X → ℝ} (he : ∀ x, P x → f x = g x) : u f = u g :=
  le_antisymm (h f g fun x hx => (he x hx).le) (h g f fun x hx => (he x hx).ge)

def weighted (s : Finset X) (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) : Weight X where
  val := {
    toFun := fun f => ∑ x ∈ s, w x * f x
    map_add' := by intro x y; simp only [Pi.add_apply,mul_add,sum_add_distrib]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  pos := by
    intro f hf
    exact sum_nonneg fun x hx => mul_nonneg (hw x hx) (hf x)

def counting (s : Finset X) : Weight X := weighted s (fun _ => 1) (by simp)

theorem count (s : Finset X) : counting s f = ∑ x ∈ s, f x := by
  change (∑ x ∈ s, 1 * f x) = _
  simp

theorem count_on (s : Finset X) : (counting s).On (· ∈ s) := by
  intro f g h
  rw [count,count]
  exact sum_le_sum h

def pull (v : X → Y) : Weight Y where
  val := {
    toFun := fun f => u (fun x => f (v x))
    map_add' := by intro f g; exact u.add _ _
    map_smul' := by intro c f; exact u.mul _ c }
  pos := fun f hf => u.nonneg _ (fun x => hf (v x))

def scale (c : ℝ) (hc : 0 ≤ c) : Weight X where
  val := c • u.val
  pos := fun f hf => mul_nonneg hc (u.pos f hf)

def restrict (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) : Weight X where
  val := {
    toFun := fun f => u (fun x => w x * f x)
    map_add' := by intro f g; simp only [Pi.add_apply,mul_add,u.add]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul, ← u.mul]
      exact u.congr fun i => mul_left_comm _ _ _ }
  pos := fun f hf => u.nonneg _ fun i => mul_nonneg (hw i) (hf i)

end Weight
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Expense.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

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
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Moments.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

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
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Branch.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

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
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Weighted.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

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
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Balance.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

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
end Irred30
end
end

section
open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

-- Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture/Field.lean.
-- The integral model follows Field23 from the ternary theorem of ji-jia.
-- Apache-2.0. Here the radicand is minus thirty and the trace of the generator is zero.

abbrev R := Zsqrtd (-30)
abbrev T := QuadraticAlgebra ℤ (-30) 0
abbrev K := QuadraticAlgebra ℚ ((-30 : ℤ) : ℚ) ((0 : ℤ) : ℚ)

instance noRatRoot : Fact (∀ r : ℚ, r ^ 2 ≠ ((-30 : ℤ) : ℚ) + ((0 : ℤ) : ℚ) * r) := by
  constructor
  intro r h
  norm_num at h
  nlinarith [sq_nonneg r]

instance nf : NumberField K where

abbrev O := 𝓞 K
abbrev Idl := Ideal O

theorem discFund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-30 : ℤ) 0) := by
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
  right
  exact ⟨by decide,(Int.squarefree_natAbs.mp ((Nat.squarefree_mul (by decide : Nat.Coprime 6 5)).mpr ⟨(Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩, (by decide : Nat.Prime 5).squarefree⟩)),by decide⟩

def quadEquiv : R ≃+* T where
  toFun z := ⟨z.re,z.im⟩
  invFun z := ⟨z.re,z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · rfl
    simp only [QuadraticAlgebra.im_mul,Zsqrtd.im_mul,zero_mul,add_zero]

def iso : R ≃+* O :=
  quadEquiv.trans (QuadraticAlgebra.Int.algEquivIntegralClosure discFund).toRingEquiv

def prin (a : R) : Idl := Ideal.span {iso a}

theorem norm_eq (a : R) :
    Algebra.norm ℤ (iso a) = a.re^2 + 30*a.im^2 := by
  change Algebra.norm ℤ (QuadraticAlgebra.Int.algEquivIntegralClosure discFund (quadEquiv a)) = _
  rw [Algebra.norm_eq_of_algEquiv,Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def]
  simp [quadEquiv]
  ring

theorem norm_prin (a : R) :
    ((prin a).absNorm : ℤ) = a.re^2 + 30*a.im^2 := by
  rw [prin,Ideal.absNorm_span_singleton,norm_eq,Int.natCast_natAbs,abs_of_nonneg (by positivity)]

theorem norm_cast (a : R) :
    ((prin a).absNorm : ℝ) = (a.re:ℝ)^2 + 30*(a.im:ℝ)^2 := by
  exact_mod_cast norm_prin a

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

def residue {q : ℕ} (u : ZMod q) (hu : u * u = ((-30 : ℤ) : ZMod q)) : O →+* ZMod q :=
  (Zsqrtd.lift (d := -30) ⟨u,hu⟩).comp iso.symm.toRingHom

theorem residue_iso {q : ℕ} (u : ZMod q) (hu : u * u = ((-30 : ℤ) : ZMod q)) (a : R) :
    residue u hu (iso a) = a.re + a.im * u := by
  rw [residue,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  rfl

theorem residue_surj {q : ℕ} (u : ZMod q) (hu : u * u = ((-30 : ℤ) : ZMod q)) :
    Function.Surjective (residue u hu) := by
  intro x
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨m,map_intCast _ _⟩

def rootId {q : ℕ} (u : ZMod q) (hu : u * u = ((-30 : ℤ) : ZMod q)) : Idl :=
  RingHom.ker (residue u hu)

theorem norm_rootId {q : ℕ} [NeZero q] (u : ZMod q) (hu : u * u = ((-30 : ℤ) : ZMod q)) :
    (rootId u hu).absNorm = q := by
  rw [Ideal.absNorm_apply,Submodule.cardQuot]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (residue_surj u hu)).toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

theorem rootId_ne {q : ℕ} {u v : ZMod q} (hu : u * u = ((-30 : ℤ) : ZMod q))
    (hv : v * v = ((-30 : ℤ) : ZMod q)) (h : u ≠ v) : rootId u hu ≠ rootId v hv := by
  intro e
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective (-u)
  let a : R := ⟨m,1⟩
  have ha : iso a ∈ rootId u hu := by
    rw [rootId,RingHom.mem_ker,residue_iso]
    simp [a,hm]
  rw [e,rootId,RingHom.mem_ker,residue_iso] at ha
  simp [a,hm] at ha
  exact h (by linear_combination -ha)

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

def cl (I : Idl) : ClassGroup O :=
  if h : I ≠ 0 then ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩ else 1

variable {I J : Idl}

theorem cl_eq (hi : I ≠ 0) :
    cl I = ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩ := dite_eq_left hi

theorem cl_mul (hi : I ≠ 0) (hj : J ≠ 0) : cl (I*J) = cl I * cl J := by
  rw [cl_eq hi,cl_eq hj,cl_eq (mul_ne_zero hi hj), ← map_mul]
  rfl

theorem cl_principal (hi : I ≠ 0) : cl I = 1 ↔ ∃ a : R, I = prin a := by
  rw [cl_eq hi,ClassGroup.mk0_eq_one_iff,Submodule.isPrincipal_iff]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨iso.symm r,by rw [prin,iso.apply_symm_apply];exact hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨iso r,hr⟩

theorem cl_span (a : O) : cl (Ideal.span {a}) = 1 := by
  by_cases ha : Ideal.span {a} = (0:Idl)
  · simp [ha,cl]
  exact (cl_principal ha).mpr ⟨iso.symm a,by rw [prin,iso.apply_symm_apply]⟩

theorem nonzero_of_norm (hi : 0 < I.absNorm) : I ≠ 0 := by
  intro h
  rw [h,map_zero] at hi
  exact lt_irrefl _ hi

theorem norm_pos (hi : I ≠ 0) : 0 < I.absNorm := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
  (mem_nonZeroDivisors_of_ne_zero hi)

theorem norm_int (n : ℕ) : (Ideal.span {(n:O)}).absNorm = n^2 := by
  have h : ((prin n).absNorm:ℤ) = (n:ℤ)^2 := by
    rw [norm_prin]
    simp
  rw [prin,map_natCast] at h
  exact_mod_cast h

theorem complement (hi : I ≠ 0) :
    ∃ J : Idl, J ≠ 0 ∧ I*J = Ideal.span {(I.absNorm:O)} ∧
      J.absNorm = I.absNorm ∧ cl I * cl J = 1 := by
  have hv : I ∣ Ideal.span {(I.absNorm:O)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem I))
  obtain ⟨J,hj⟩ := hv
  have hn := norm_int I.absNorm
  rw [hj,map_mul,sq] at hn
  have hnorm := Nat.eq_of_mul_eq_mul_left (norm_pos hi) hn
  have hnz := nonzero_of_norm (hnorm.symm ▸ norm_pos hi : 0 < J.absNorm)
  refine ⟨J,hnz,hj.symm,hnorm,?_⟩
  rw [← cl_mul hi hnz,← hj,cl_span]

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

def small (p : ℕ) : Prop := p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 6

theorem small_pos {p : ℕ} (h : small p) : 0 < p ∧ p ≤ 6 := by
  unfold small at h
  omega

theorem norm_table {p q a b : ℕ} (hp : small p) (hq : small q)
    (h : p*q = a^2 + 30*b^2) : p = q ∧ a = p ∧ b = 0 := by
  have h1 := Nat.mul_le_mul (small_pos hp).2 (small_pos hq).2
  have ha : a < 7 := by nlinarith
  have hb : b < 2 := by nlinarith
  let vals : Fin 4 → ℕ := ![1, 2, 3, 6]
  have which (u : ℕ) (hu : small u) : ∃ i, vals i = u := by
    rcases hu with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  have ht : ∀ i j : Fin 4, ∀ a : Fin 7, ∀ b : Fin 2,
      vals i * vals j = a.val^2 + 30*b.val^2 →
      vals i = vals j ∧ a.val = vals i ∧ b.val = 0 := by
    unfold vals
    decide
  obtain ⟨i,rfl⟩ := which p hp
  obtain ⟨j,rfl⟩ := which q hq
  exact ht i j ⟨a,ha⟩ ⟨b,hb⟩ h

theorem small_principal {p q : ℕ} (hp : small p) (hq : small q)
    {a : R} (h : p*q = (prin a).absNorm) :
    p = q ∧ prin a = Ideal.span {(p:O)} := by
  have hn : p*q = a.re.natAbs^2 + 30*a.im.natAbs^2 := by
    rw [h]
    have hg := norm_prin a
    zify
    simp only [sq_abs]
    exact hg
  obtain ⟨h1,h2,h3⟩ := norm_table hp hq hn
  refine ⟨h1,?_⟩
  have hf : a = (p:R) ∨ a = -(p:R) := by
    have hr : a.re = (p:ℤ) ∨ a.re = -(p:ℤ) := by omega
    rcases hr with e|e
    · left
      exact Zsqrtd.ext (by simpa) (by simp;omega)
    · right
      exact Zsqrtd.ext (by simpa) (by simp;omega)
  rcases hf with rfl | rfl <;> simp [prin]

theorem class_small_inj {I J : Idl} (hI : small I.absNorm) (hJ : small J.absNorm)
    (he : cl I = cl J) : I = J := by
  have hi := nonzero_of_norm (small_pos hI).1
  have hj := nonzero_of_norm (small_pos hJ).1
  obtain ⟨D,hd,hm,hn,hc⟩ := complement hi
  have h : cl (J*D) = 1 := by rw [cl_mul hj hd,← he,hc]
  obtain ⟨a,ha⟩ := (cl_principal (mul_ne_zero hj hd)).mp h
  have he' : I.absNorm * J.absNorm = (prin a).absNorm := by
    rw [← ha,map_mul,hn,mul_comm]
  apply mul_right_cancel₀ hd
  rw [hm,ha,(small_principal hI hJ he').2]

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

def ram : Idl := rootId (0 : ZMod 2) (by decide)

theorem ram_norm : ram.absNorm = 2 := norm_rootId _ _

theorem root_pair (q : ℕ) [NeZero q] (u v : ZMod q)
    (hu : u*u = ((-30:ℤ):ZMod q)) (hv : v*v = ((-30:ℤ):ZMod q)) (hne : u ≠ v) :
    ∃ S : Finset Idl, S.card = 2 ∧ ∀ I ∈ S, I.absNorm = q := by
  refine ⟨{rootId u hu, rootId v hv},?_,?_⟩
  · simp [rootId_ne hu hv hne]
  simp [norm_rootId]

def root3 : Idl := rootId (0 : ZMod 3) (by decide)

theorem root3_norm : root3.absNorm = 3 := norm_rootId _ _

theorem four_small :
    ∃ S : Finset Idl, S.card = 4 ∧ ∀ I ∈ S, small I.absNorm := by
  have h6 : (ram * root3).absNorm = 6 := by
    rw [map_mul, ram_norm, root3_norm]
  have separate {I J : Idl} (h : I.absNorm ≠ J.absNorm) : I ≠ J :=
    fun e => h (congrArg Ideal.absNorm e)
  refine ⟨{1, ram, root3, ram * root3}, ?_, ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]
      exact separate (by rw [root3_norm,h6]; decide)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨separate (by rw [ram_norm,root3_norm]; decide), separate (by rw [ram_norm,h6]; decide)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨separate (by rw [map_one,ram_norm]; decide),
        separate (by rw [map_one,root3_norm]; decide), separate (by rw [map_one,h6]; decide)⟩
  intro I hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp [small, ram_norm, root3_norm, h6]

theorem class_lower : 4 ≤ classNumber K := by
  obtain ⟨S,hS,hs⟩ := four_small
  have hi : Set.InjOn cl S :=
    fun I hI J hJ e => class_small_inj (hs I hI) (hs J hJ) e
  have h := card_le_univ (S.image cl)
  rw [card_image_of_injOn hi,hS] at h
  exact h

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

theorem equal_norm_dvd {I J : Idl} (h : I ∣ J) (hi : I ≠ 0)
    (he : I.absNorm = J.absNorm) : I = J := by
  obtain ⟨A,rfl⟩ := h
  rw [map_mul] at he
  have ha : A.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (norm_pos hi)
    (by rw [Nat.mul_one]; exact he.symm)
  rw [Ideal.absNorm_eq_one_iff] at ha
  rw [ha,← Ideal.one_eq_top,mul_one]

theorem ram_nz : ram ≠ 0 := nonzero_of_norm (by rw [ram_norm]; norm_num)

theorem prime_of_norm {I : Idl} (hp : I.absNorm.Prime) : Prime I :=
  (Ideal.prime_iff_isPrime (nonzero_of_norm hp.pos)).mpr
    (Ideal.isPrime_of_irreducible_absNorm hp)

theorem ram_prime : Prime ram := prime_of_norm (by rw [ram_norm]; decide)

theorem ram_nonprincipal : cl ram ≠ 1 := by
  intro he
  obtain ⟨a,ha⟩ := (cl_principal ram_nz).mp he
  have h : (2:ℕ)*1 = (prin a).absNorm := by rw [← ha,ram_norm]
  exact (by decide : (2:ℕ) ≠ 1) (small_principal (by unfold small;omega)
    (by unfold small;omega) h).1

theorem two_in_ram : (2:O) ∈ ram := by
  simpa only [ram_norm,Nat.cast_ofNat] using Ideal.absNorm_mem ram

theorem ram_sq : ram^2 = Ideal.span {(2:O)} := by
  refine equal_norm_dvd ?_ (pow_ne_zero 2 ram_nz) ?_
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,sq]
    have h₁ : iso (⟨0,1⟩:R) ∈ ram := by
      rw [ram,rootId,RingHom.mem_ker,residue_iso]
      decide
    have h₂ : iso (⟨0,-1⟩:R) ∈ ram := by
      rw [ram,rootId,RingHom.mem_ker,residue_iso]
      decide
    have he : (2:O) =
        iso (⟨0,1⟩:R) * iso (⟨0,-1⟩:R) - 7 * (2*2) := by
      rw [← map_mul,show (⟨0,1⟩:R) * ⟨0,-1⟩ = 30 by decide,map_ofNat]
      ring
    rw [he]
    exact sub_mem (Ideal.mul_mem_mul h₁ h₂)
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul two_in_ram two_in_ram))
  · rw [map_pow,ram_norm]
    simpa using (norm_int 2).symm

theorem norm_two_unique {I : Idl} (hi : I.absNorm = 2) : I = ram := by
  have hp := prime_of_norm (show I.absNorm.Prime by rw [hi];decide)
  have ht : I ∣ ram^2 := by
    rw [ram_sq,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    simpa only [hi,Nat.cast_ofNat] using Ideal.absNorm_mem I
  exact equal_norm_dvd (hp.dvd_of_dvd_pow ht) hp.ne_zero (hi.trans ram_norm.symm)

end Irred30
end




/- Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture/Lattice.lean. -/

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

def coords : (ℤ × ℤ) ≃ R where
  toFun v := ⟨v.1,v.2⟩
  invFun a := (a.re,a.im)
  left_inv _ := rfl
  right_inv _ := rfl

def box (c : ℤ) (n : ℕ) : Finset R :=
  ((Ico c (c+n)) ×ˢ (Ico c (c+n))).map coords.toEmbedding

theorem mem_box {a : R} {c : ℤ} {n : ℕ} :
    a ∈ box c n ↔ c ≤ a.re ∧ a.re < c+n ∧ c ≤ a.im ∧ a.im < c+n := by
  rw [box,mem_map_equiv]
  simp [coords,and_assoc]

theorem size_box (c : ℤ) (n : ℕ) : (box c n).card = n^2 := by
  simp [box,card_product,Int.card_Ico,sq]

def red (I : Idl) : R →+* O ⧸ I := (Ideal.Quotient.mk I).comp iso.toRingHom

theorem red_surj (I : Idl) : Function.Surjective (red I) :=
  Ideal.Quotient.mk_surjective.comp iso.surjective

theorem red_zero (I : Idl) (a : R) : red I a = 0 ↔ iso a ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

theorem red_card (I : Idl) : Nat.card (O ⧸ I) = I.absNorm := by
  rw [Ideal.absNorm_apply]
  rfl

theorem red_finite {I : Idl} (hi : I ≠ 0) : Finite (O ⧸ I) :=
  Nat.finite_of_card_ne_zero ((red_card I).trans_ne (norm_pos hi).ne')

theorem small_period {I : Idl} (hi : I ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ red I a = 0 ∧
      |a.re| ≤ (I.absNorm.sqrt:ℤ) ∧ |a.im| ≤ (I.absNorm.sqrt:ℤ) := by
  let := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  let n := I.absNorm.sqrt
  have hh : (univ : Finset (O ⧸ I)).card < (box 0 (n+1)).card := by
    rw [card_univ,← Nat.card_eq_fintype_card,red_card,size_box,sq]
    exact Nat.lt_succ_sqrt _
  obtain ⟨a,ha,b,hb,he,hr⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := red I) hh
    (fun _ _ => mem_univ _)
  refine ⟨a-b,sub_ne_zero.mpr he,by rw [map_sub,hr,sub_self],?_⟩
  rw [mem_box] at ha hb
  change |a.re-b.re| ≤ (n:ℤ) ∧ |a.im-b.im| ≤ (n:ℤ)
  rw [abs_le,abs_le]
  omega

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

theorem lattice_reduce {w : R} (hw : w ≠ 0) {t : ℤ} (hr : |w.re| ≤ t)
    (hi : |w.im| ≤ t) (a : R) :
    ∃ q : R, |(a-q*w).re| ≤ 31*t ∧ |(a-q*w).im| ≤ 31*t := by
  let d := w.re^2 + 30*w.im^2
  have hd : 0 < d := by
    by_cases he : w.re = 0
    · have h : w.im ≠ 0 := fun e => hw (Zsqrtd.ext he e)
      unfold d
      positivity
    unfold d
    positivity
  let m := a.re*w.re + 30*a.im*w.im
  let n := a.im*w.re - a.re*w.im
  let q : R := ⟨m/d,n/d⟩
  let u := m % d
  let v := n % d
  have hu : |u| ≤ d := by
    rw [abs_of_nonneg (Int.emod_nonneg m hd.ne')]
    exact (Int.emod_lt_of_pos m hd).le
  have hv : |v| ≤ d := by
    rw [abs_of_nonneg (Int.emod_nonneg n hd.ne')]
    exact (Int.emod_lt_of_pos n hd).le
  have ef : (a-q*w).re*d = u*w.re - 30*(v*w.im) := by
    change (a.re-(m/d*w.re + -30*(n/d)*w.im))*d = _
    rw [show u = m-d*(m/d) from Int.emod_def ..,show v = n-d*(n/d) from Int.emod_def ..]
    unfold m n d
    ring
  have eg : (a-q*w).im*d = u*w.im + v*w.re := by
    change (a.im-(m/d*w.im+n/d*w.re))*d = _
    rw [show u = m-d*(m/d) from Int.emod_def ..,show v = n-d*(n/d) from Int.emod_def ..]
    unfold m n d
    ring
  have ht : 0 ≤ t := (abs_nonneg _).trans hr
  refine ⟨q,le_of_mul_le_mul_right ?_ hd,le_of_mul_le_mul_right ?_ hd⟩
  · rw [← abs_of_pos hd,← abs_mul,ef,abs_of_pos hd]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℤ)<30)]
    linarith only [mul_le_mul hu hr (abs_nonneg _) hd.le, mul_le_mul hv hi (abs_nonneg _) hd.le]
  · rw [← abs_of_pos hd,← abs_mul,eg,abs_of_pos hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul hu hi (abs_nonneg _) hd.le, mul_le_mul hv hr (abs_nonneg _) hd.le,
      mul_nonneg hd.le ht]

def pad (I : Idl) := 31*I.absNorm.sqrt

theorem has_rep {I : Idl} (hi : I ≠ 0) (r : O ⧸ I) :
    ∃ a : R, red I a = r ∧ |a.re| ≤ (pad I:ℤ) ∧ |a.im| ≤ (pad I:ℤ) := by
  obtain ⟨w,hw,he,hr,him⟩ := small_period hi
  obtain ⟨a,rfl⟩ := red_surj I r
  obtain ⟨q,hq⟩ := lattice_reduce hw hr him a
  refine ⟨a-q*w,by rw [map_sub,map_mul,he,mul_zero,sub_zero],?_⟩
  simpa only [pad,Nat.cast_mul,Nat.cast_ofNat] using hq

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

def fibre (I : Idl) (r : O ⧸ I) (c : ℤ) (n : ℕ) :=
  (box c n).filter (fun a => red I a = r)

theorem fibre_total (I : Idl) [Fintype (O ⧸ I)] (c : ℤ) (n : ℕ) :
    ∑ r, (fibre I r c n).card = n^2 := by
  unfold fibre
  simp_rw [card_filter]
  rw [sum_comm]
  simp [size_box]

variable {I : Idl}

theorem shift_fibre (hi : I ≠ 0) (r s : O ⧸ I) (c : ℤ) (n : ℕ) :
    (fibre I r c n).card ≤ (fibre I s (c-pad I) (n+2*pad I)).card := by
  obtain ⟨d,hd,hr,him⟩ := has_rep hi (s-r)
  rw [abs_le] at hr him
  refine card_le_card_of_injOn (fun a : R => a+d) ?_ (fun _ _ _ _ e => add_right_cancel e)
  intro a ha
  obtain ⟨hb,he⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨?_,by rw [map_add,he,hd,add_sub_cancel]⟩
  rw [mem_box] at hb ⊢
  simp only [Zsqrtd.re_add,Zsqrtd.im_add]
  omega

theorem fibre_bounds (hi : I ≠ 0) (r : O ⧸ I) (c : ℤ) (n : ℕ) :
    (n-2*pad I)^2 ≤ I.absNorm * (fibre I r c n).card ∧
      I.absNorm * (fibre I r c n).card ≤ (n+2*pad I)^2 := by
  let := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  constructor
  · by_cases hn : 2 * pad I ≤ n
    · have h := sum_le_sum (s := univ) (fun s _ => shift_fibre hi s r (c+pad I) (n-2*pad I))
      rw [fibre_total,add_sub_cancel_right,Nat.sub_add_cancel hn,sum_const,card_univ,
        ← Nat.card_eq_fintype_card,red_card,smul_eq_mul] at h
      exact h
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hn)]
  · have h := sum_le_sum (s := univ) (fun s _ => shift_fibre hi r s c n)
    rw [fibre_total,sum_const,card_univ,← Nat.card_eq_fintype_card,red_card,smul_eq_mul] at h
    exact h

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Real

theorem area_error {I : Idl} (hi : I ≠ 0) (r : O ⧸ I) (c : ℤ)
    {n : ℕ} {ε : ℝ} (he : ε ≤ 1)
    (h : 252 * sqrt (I.absNorm:ℝ) ≤ ε * n) :
    |(I.absNorm:ℝ) * (fibre I r c n).card - (n:ℝ)^2| ≤ ε * (n:ℝ)^2 := by
  have hp : 6 * (pad I:ℝ) ≤ ε * n := by
    have hm : (I.absNorm.sqrt:ℝ) ≤ sqrt I.absNorm :=
      Real.le_sqrt_of_sq_le (by rw [sq];exact_mod_cast Nat.sqrt_le _)
    unfold pad
    push_cast
    linarith
  have ht : 2 * (pad I:ℝ) ≤ n := by
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) (pad I)]
  obtain ⟨hl,hu⟩ := fibre_bounds hi r c n
  have hlow : ((n-2*pad I:ℕ):ℝ)^2 ≤ (I.absNorm:ℝ) * (fibre I r c n).card :=
    by exact_mod_cast hl
  rw [Nat.cast_sub (by exact_mod_cast ht : 2 * pad I ≤ n)] at hlow
  push_cast at hlow
  have hhi : (I.absNorm:ℝ) * (fibre I r c n).card ≤ ((n:ℝ)+2*pad I)^2 :=
    by exact_mod_cast hu
  have h1 := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (pad I))
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (pad I)) (Nat.cast_nonneg (α := ℝ) n)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (pad I:ℝ)]

def side (L : ℝ) : ℕ := ⌊exp (398/100*L)⌋₊

def precision (L : ℝ) := exp (-L/200)

theorem side_height {L : ℝ} (hL : 1024 ≤ L) :
    1 ≤ side L ∧ exp (398/100*L) ≤ 2 * (side L:ℝ) ∧ (side L:ℝ) ≤ exp (398/100*L) := by
  have he : 2 ≤ exp (398/100*L) := by linarith [add_one_le_exp (398/100*L)]
  have hl : exp (398/100*L) < side L + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor (by norm_num;linarith), by linarith,Nat.floor_le (exp_pos _).le⟩

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Real

theorem area_uniform {L : ℝ} (hL : 100000 ≤ L) {I : Idl} (hi : I ≠ 0)
    (hI : (I.absNorm:ℝ) ≤ exp (792/100*L)) (r : O ⧸ I) (c : ℤ) :
    |(I.absNorm:ℝ) * (fibre I r c (side L)).card - (side L:ℝ)^2| ≤
      precision L * (side L:ℝ)^2 := by
  obtain ⟨_,h,_⟩ := side_height (by linarith : 1024 ≤ L)
  apply area_error hi r c (exp_le_one_iff.mpr (by linarith))
  have hh : sqrt I.absNorm ≤ exp (396/100*L) := by
    rw [sqrt_le_iff]
    refine ⟨(exp_pos _).le,?_⟩
    rw [sq,← exp_add,show 396/100*L+396/100*L=792/100*L by ring]
    exact hI
  have he : 504 ≤ exp (3/200*L) := by linarith [add_one_le_exp (3/200*L)]
  have h1 := mul_le_mul he hh (sqrt_nonneg _) (exp_pos _).le
  rw [← exp_add,show 3/200*L+396/100*L = -L/200+398/100*L by ring,exp_add] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left h (exp_pos (-L/200)).le]

def space (L : ℝ) := box (side L) (side L)

theorem side_unbounded : Tendsto side atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 398/100)))

theorem height {L : ℝ} (hL : 100000 ≤ L) {a : R} (h : a ∈ space L) {z : R}
    (hz : |z.re| ≤ (side L:ℤ)) (hi : |z.im| < (side L:ℤ)) :
    1 < (prin (z-a)).absNorm ∧
      ((prin (z-a)).absNorm:ℝ) ≤ exp (798/100*L) := by
  obtain ⟨_,h1,h2⟩ := side_height (by linarith : 1024 ≤ L)
  change a ∈ box _ _ at h
  rw [mem_box] at h
  rw [abs_le] at hz
  rw [abs_lt] at hi
  have hn : (2:ℤ) ≤ side L := by
    have he : (2:ℝ) ≤ side L := by linarith [add_one_le_exp (398/100*L)]
    exact_mod_cast he
  have hb : |(z-a).re| ≤ 3 * (side L:ℤ) ∧ |(z-a).im| ≤ 3 * (side L:ℤ) := by
    change |z.re-a.re| ≤ _ ∧ |z.im-a.im| ≤ _
    rw [abs_le,abs_le]
    omega
  have b1 : |((z-a).re:ℝ)| ≤ 3 * (side L:ℝ) := by exact_mod_cast hb.1
  have b2 : |((z-a).im:ℝ)| ≤ 3 * (side L:ℝ) := by exact_mod_cast hb.2
  constructor
  · have hne : (z-a).im ≤ -1 := by change z.im-a.im ≤ _;omega
    have h3 : (1:ℤ) < (prin (z-a)).absNorm := by
      rw [norm_prin]
      nlinarith [sq_nonneg (z-a).re]
    exact_mod_cast h3
  rw [norm_cast]
  have he : 279 ≤ exp (2/100*L) := by linarith [add_one_le_exp (2/100*L)]
  have h3 := mul_le_mul he (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)
    (sq_nonneg _) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add,show 2/100*L+(398/100*L+398/100*L) = 798/100*L by ring] at h3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) b1 2
  have h5 := pow_le_pow_left₀ (abs_nonneg _) b2 2
  rw [sq_abs] at h4 h5
  linarith only [h3,h4,h5]

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Presieve.lean.
open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

variable {I J : Idl}

theorem max_prime (hp : Prime I) : I.IsMaximal :=
  ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp).isMaximal hp.ne_zero

theorem coprime_distinct (hi : Prime I) (hj : Prime J) (hne : I ≠ J) :
    IsCoprime I J := by
  have := max_prime hi
  have := max_prime hj
  exact Ideal.isCoprime_of_isMaximal hne

theorem crt (hc : IsCoprime I J) (r : O ⧸ I) (s : O ⧸ J) :
    ∃ w : O ⧸ (I*J), ∀ a : R, red (I*J) a = w ↔ red I a = r ∧ red J a = s := by
  rw [Ideal.mul_eq_inf_of_isCoprime hc]
  let e := Ideal.quotientInfEquivQuotientProd I J hc
  refine ⟨e.symm (r,s), fun a => ?_⟩
  rw [← e.injective.eq_iff,e.apply_symm_apply]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem red_iff_dvd (I : Idl) (a : R) : red I a = 0 ↔ I ∣ prin a := by
  rw [red_zero,Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem]

theorem norm_le_of_dvd (hd : I ∣ J) (hj : J ≠ 0) : I.absNorm ≤ J.absNorm :=
  Nat.le_of_dvd (norm_pos hj) (Ideal.absNorm.map_dvd hd)

theorem prime_norm (hp : Prime I) : 1 < I.absNorm := by
  have h := norm_pos hp.ne_zero
  have h1 : I.absNorm ≠ 1 := by
    intro he
    rw [Ideal.absNorm_eq_one_iff,← Ideal.one_eq_top] at he
    exact hp.not_isUnit (he.symm ▸ isUnit_one)
  omega

theorem norm_large (hp : Prime I) (hne : I ≠ ram) : 2 < I.absNorm := by
  have := prime_norm hp
  have hd : I.absNorm ≠ 2 := fun he => hne (norm_two_unique he)
  omega

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

theorem red_lower {I J : Idl} (h : I ≤ J) {x y : R} (he : red I x = red I y) :
    red J x = red J y := Ideal.Quotient.eq.mpr (h (Ideal.Quotient.eq.mp he))

theorem ram_lift : ∃ r : R, red ram r = 0 ∧ red (ram^2) r ≠ 0 := by
  have h : ¬ ram ≤ ram^2 := by
    intro he
    have hx := norm_le_of_dvd (Ideal.dvd_iff_le.mpr he) ram_nz
    rw [map_pow,ram_norm] at hx
    norm_num at hx
  by_contra! h'
  apply h
  intro a ha
  obtain ⟨r,rfl⟩ := iso.surjective a
  exact (red_zero _ _).mp (h' r ((red_zero _ _).mpr ha))

theorem ram_choice (z : R) :
    ∃ w : O ⧸ ram^2, ∀ a : R, red (ram^2) a = w →
      ¬ ram^2 ∣ prin a ∧ ¬ ram ∣ prin (z-a) := by
  obtain ⟨r,hr,hr2⟩ : ∃ r : R, red ram z ≠ red ram r ∧ red (ram^2) r ≠ 0 := by
    by_cases hz : red ram z = 0
    · have hne : red ram 1 ≠ 0 := by
        rw [ne_eq,red_zero,map_one]
        exact (Ideal.ne_top_iff_one ram).mp (max_prime ram_prime).ne_top
      refine ⟨1,by rw [hz];exact hne.symm, fun he => hne ?_⟩
      rw [← map_zero (red (ram^2))] at he
      simpa only [map_zero] using red_lower (Ideal.pow_le_self (by decide : 2 ≠ 0)) he
    obtain ⟨r,hr,hs⟩ := ram_lift
    exact ⟨r,by rw [hr];exact hz,hs⟩
  refine ⟨red (ram^2) r,fun a ha => ?_⟩
  rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero,ha,
    red_lower (Ideal.pow_le_self (by decide : 2 ≠ 0)) ha]
  exact ⟨hr2,hr⟩

theorem free_choice (z : R) {I : Idl} (h : 2 < I.absNorm) :
    ∃ r : O ⧸ I, r ≠ 0 ∧ red I z ≠ r := by
  let := red_finite (I := I) (nonzero_of_norm (by omega))
  let := Fintype.ofFinite (O ⧸ I)
  by_contra! he
  have hs : univ ⊆ ({0,red I z} : Finset (O ⧸ I)) := by
    intro a _
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (fun ha => (he a ha).symm)
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_univ,← Nat.card_eq_fintype_card,red_card,card_singleton] at hc
  omega

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Real

def mass (I : Idl) : ℝ := I.absNorm
def ell (I : Idl) : ℝ := log (mass I)
def invN (I : Idl) : ℝ := (mass I)⁻¹
def g (I : Idl) : ℝ := 2 * invN I

variable {I J : Idl}

theorem mass_pos (hi : I ≠ 0) : 0 < mass I := by
  unfold mass; exact_mod_cast norm_pos hi

theorem mass_one : mass 1 = 1 := by simp [mass]
theorem mass_mul (I J : Idl) : mass (I*J) = mass I * mass J := by simp [mass]
theorem mass_prod {α : Type*} (s : Finset α) (f : α → Idl) :
    mass (∏ a ∈ s, f a) = ∏ a ∈ s, mass (f a) := by simp [mass]
theorem mass_le {I J : Idl} (hd : I ∣ J) (hn : J ≠ 0) : mass I ≤ mass J := by
  unfold mass; exact_mod_cast norm_le_of_dvd hd hn

theorem invN_mul (I J : Idl) : invN (I*J) = invN I * invN J := by simp [invN,mass_mul,mul_comm]
theorem invN_pos (hi : I ≠ 0) : 0 < invN I := inv_pos.mpr (mass_pos hi)
theorem invN_nonneg (I : Idl) : 0 ≤ invN I := by unfold invN mass; positivity
theorem invN_one : invN 1 = 1 := by rw [invN,mass_one,inv_one]
theorem ell_one : ell 1 = 0 := by rw [ell,mass_one,log_one]
theorem ell_mul (hi : I ≠ 0) (hj : J ≠ 0) : ell (I*J) = ell I + ell J := by
  rw [ell,mass_mul,log_mul (mass_pos hi).ne' (mass_pos hj).ne']
  rfl

theorem ell_le {L : ℝ} (hi : I ≠ 0) : ell I ≤ L ↔ mass I ≤ exp L :=
  log_le_iff_le_exp (mass_pos hi)

theorem ell_lt {L : ℝ} (hi : I ≠ 0) : ell I < L ↔ mass I < exp L :=
  log_lt_iff_lt_exp (mass_pos hi)

theorem ell_nonneg (hi : I ≠ 0) : 0 ≤ ell I :=
  log_nonneg (mass_one.symm.le.trans (mass_le (one_dvd I) hi))

theorem prime_mass (hp : Prime I) : 1 < mass I := by unfold mass; exact_mod_cast prime_norm hp

theorem ell_pos (hp : Prime I) : 0 < ell I := log_pos (prime_mass hp)

theorem ell_ram : ell ram < 1 := by
  rw [ell_lt ram_nz,mass,ram_norm]
  push_cast
  linarith [exp_one_gt_d9]

theorem exp_ell (hi : I ≠ 0) : exp (ell I) = mass I := exp_log (mass_pos hi)

theorem ell_mono (hd : I ∣ J) (hj : J ≠ 0) : ell I ≤ ell J :=
  log_le_log (mass_pos (ne_zero_of_dvd_ne_zero hj hd)) (mass_le hd hj)

def ball (x : ℝ) : Finset Idl :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le ⌊x⌋₊).toFinset).filter (· ≠ 0)

theorem mem_ball {x : ℝ} (hx : 0 ≤ x) : I ∈ ball x ↔ I ≠ 0 ∧ mass I ≤ x := by
  simp [ball, Nat.le_floor_iff hx, and_comm,mass]

def primes (L : ℝ) := (ball (exp L)).filter Prime
def band (B L : ℝ) := (primes L).filter fun p => B < ell p

theorem mem_primes {L : ℝ} : I ∈ primes L ↔ Prime I ∧ ell I ≤ L := by
  rw [primes,mem_filter,mem_ball (exp_pos L).le]
  exact ⟨fun h => ⟨h.2,(ell_le h.1.1).mpr h.1.2⟩,
    fun h => ⟨⟨h.1.ne_zero,(ell_le h.1.ne_zero).mp h.2⟩,h.1⟩⟩

theorem mem_band {B L : ℝ} : I ∈ band B L ↔ Prime I ∧ B < ell I ∧ ell I ≤ L := by
  rw [band,mem_filter,mem_primes]
  tauto

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

def modulus (s : Finset Idl) := ram^2 * ∏ p ∈ s, p

variable {s : Finset Idl}

theorem modulus_nz (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram) : modulus s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ram_nz) (prod_ne_zero_iff.mpr fun p hp => (hs p hp).1.ne_zero)

theorem modulus_coprime (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram) {q : Idl}
    (hq : Prime q) (hne : q ≠ ram) (hh : q ∉ s) : IsCoprime (modulus s) q :=
  (coprime_distinct ram_prime hq hne.symm).pow_left.mul_left
    (IsCoprime.prod_left fun p hp =>
      coprime_distinct (hs p hp).1 hq (by rintro rfl;exact hh hp))

theorem presieve (z : R) (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram) :
    ∃ r : O ⧸ modulus s, ∀ a : R, red (modulus s) a = r →
      (¬ ram^2 ∣ prin a) ∧ (¬ ram ∣ prin (z-a)) ∧
      ∀ p ∈ s, (¬ p ∣ prin a) ∧ (¬ p ∣ prin (z-a)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show modulus ∅ = ram^2 by rw [modulus,prod_empty,mul_one]]
    simpa using ram_choice z
  | @insert p s hn ih =>
    obtain ⟨hp,hne⟩ := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, Prime q ∧ q ≠ ram := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨r,hr⟩ := ih ht
    obtain ⟨u,hu,hu'⟩ := free_choice z (norm_large hp hne)
    obtain ⟨w,hw⟩ := crt (modulus_coprime ht hp hne hn) r u
    rw [show modulus (insert p s) = modulus s * p by
      rw [modulus,modulus,prod_insert hn,mul_comm p,mul_assoc]]
    refine ⟨w,fun a ha => ?_⟩
    obtain ⟨h₁,h₂⟩ := (hw a).mp ha
    obtain ⟨h₃,h₄,h₅⟩ := hr a h₁
    refine ⟨h₃,h₄,fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl|h
    · rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero,h₂]
      exact ⟨hu,hu'⟩
    exact h₅ q h

structure Setup (z : R) (B : ℝ) where
  threshold : 2 ≤ B
  nonzero : prin z ≠ 0
  bound : ell (prin z) ≤ B
  H : Idl
  pos : H ≠ 0
  r : O ⧸ H
  free : ∀ p : Idl, Prime p → B < ell p → IsCoprime H p
  small : ∀ a : R, red H a = r →
      (¬ ram^2 ∣ prin a) ∧ (¬ ram ∣ prin (z-a)) ∧
      ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ B → (¬ p ∣ prin a) ∧ (¬ p ∣ prin (z-a))

theorem setup_exists {z : R} (hz : prin z ≠ 0) {B : ℝ} (hb : 2 ≤ B)
    (hb' : ell (prin z) ≤ B) : Nonempty (Setup z B) := by
  let s := (primes B).erase ram
  have hs : ∀ p ∈ s, Prime p ∧ p ≠ ram :=
    fun p hp => ⟨(mem_primes.mp (mem_erase.mp hp).2).1,(mem_erase.mp hp).1⟩
  obtain ⟨r,hr⟩ := presieve z hs
  refine ⟨⟨hb,hz,hb',modulus s,modulus_nz hs,r,?_,?_⟩⟩
  · intro p hp h
    exact modulus_coprime hs hp (by rintro rfl;linarith [ell_ram]) fun he =>
      h.not_ge (mem_primes.mp (mem_erase.mp he).2).2
  · intro a ha
    obtain ⟨h₁,h₂,h₃⟩ := hr a ha
    exact ⟨h₁,h₂, fun p hp hn h => h₃ p (mem_erase.mpr ⟨hn,mem_primes.mpr ⟨hp,h⟩⟩)⟩

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Uniform.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open NumberField
open scoped nonZeroDivisors

namespace Residues

variable {I J : Idl} {f g : R → ℝ}

/-- Functions evaluated on residue classes of the lattice. -/
def Based (I : Idl) (f : R → ℝ) : Prop :=
  ∀ ⦃x y : R⦄, red I x = red I y → f x = f y

theorem Based.shift (hf : Based I f) (b : R) : Based I (fun x => f (x+b)) :=
  fun _ _ h => hf (by rw [map_add,map_add,h])

theorem Based.scaled (hf : Based I f) (a : ℝ) : Based I (fun x => a*f x) :=
  fun _ _ h => congrArg (a * ·) (hf h)

theorem Based.lift (hf : Based I f) (h : I ∣ J) : Based J f :=
  fun _ _ e => hf (red_lower (Ideal.dvd_iff_le.mp h) e)

theorem Based.mul (hf : Based I f) (hg : Based I g) : Based I (fun x => f x*g x) :=
  fun _ _ h => by simp only [hf h,hg h]

theorem Based.add (hf : Based I f) (hg : Based I g) : Based I (fun x => f x+g x) :=
  fun _ _ h => by simp only [hf h,hg h]

theorem Based.abs (hf : Based I f) : Based I (fun x => |f x|) :=
  fun _ _ h => congrArg _ (hf h)

theorem Based.square (hf : Based I f) : Based I (fun x => f x^2) :=
  fun _ _ h => by simp only [hf h]

theorem Based.sum {ι : Type*} {s : Finset ι} {F : ι → R → ℝ}
    (h : ∀ i ∈ s, Based I (F i)) : Based I (fun x => ∑ i ∈ s, F i x) :=
  fun _ _ e => sum_congr rfl fun i hi => h i hi e

def rep (I : Idl) : O ⧸ I → R := Function.surjInv (red_surj I)

@[simp] theorem red_rep (I : Idl) (r : O ⧸ I) : red I (rep I r) = r :=
  Function.surjInv_eq (red_surj I) r

def mean (I : Idl) : Weight R :=
  if h : I ≠ 0 then
    have := red_finite h
    let := Fintype.ofFinite (O ⧸ I)
    ((Weight.counting univ).pull (rep I)).scale (invN I) (invN_nonneg I)
  else Weight.counting ∅

theorem mean_eq (hi : I ≠ 0) [Fintype (O ⧸ I)] (f : R → ℝ) :
    mean I f = invN I * ∑ r : O ⧸ I, f (rep I r) := by
  unfold mean
  simp only [dite_eq_left hi]
  have e := Subsingleton.elim (Fintype.ofFinite (O ⧸ I)) (inferInstance : Fintype (O ⧸ I))
  rw [e]
  exact congrArg (invN I * ·) (Weight.count (fun r => f (rep I r)) univ)

theorem mean_const (hi : I ≠ 0) (c : ℝ) : mean I (fun _ => c) = c := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  rw [mean_eq hi, sum_const,card_univ,← Nat.card_eq_fintype_card,red_card,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (mass_pos hi).ne' c

theorem mean_shift (hi : I ≠ 0) (hf : Based I f) (a : R) :
    mean I (fun x => f (x+a)) = mean I f := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  rw [mean_eq hi, mean_eq hi]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight (red I a)) _ _ fun r => hf (by simp)

theorem mean_prod (hi : I ≠ 0) (hj : J ≠ 0) (hc : IsCoprime I J)
    (hf : Based I f) (hg : Based J g) :
    mean (I*J) (fun x => f x*g x) = mean I f * mean J g := by
  have hi' := red_finite hi
  have hj' := red_finite hj
  have hn := mul_ne_zero hi hj
  rw [Ideal.mul_eq_inf_of_isCoprime hc] at hn ⊢
  have hm := red_finite hn
  let := Fintype.ofFinite (O ⧸ I)
  let := Fintype.ofFinite (O ⧸ J)
  let := Fintype.ofFinite (O ⧸ I ⊓ J)
  let e := Ideal.quotientInfEquivQuotientProd I J hc
  have h (r : O ⧸ I ⊓ J) : (red I (rep _ r), red J (rep _ r)) = e r := by
    exact congrArg e (red_rep _ r)
  have hu : invN (I ⊓ J) = invN I * invN J := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hc, invN_mul]
  rw [mean_eq hn, mean_eq hi,mean_eq hj,hu]
  have hsum := Fintype.sum_equiv e.toEquiv
    (fun r => f (rep _ r) * g (rep _ r))
    (fun r : (O ⧸ I) × (O ⧸ J) => f (rep I r.1)*g (rep J r.2))
    (fun r => by
      change f (rep _ r) * g (rep _ r) = f (rep I (e r).1)*g (rep J (e r).2)
      rw [← h r]
      exact congrArg₂ (· * ·) (hf (red_rep _ _).symm) (hg (red_rep _ _).symm))
  rw [Fintype.sum_prod_type] at hsum
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [hsum]
  ring

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Kernel.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Residues

def freq (p : Idl) : ℝ := (mass p - 1)⁻¹

def spike (p : Idl) (y x : R) : ℝ := if red p x = red p y then 1 else 0

def centred (p : Idl) (y x : R) : ℝ := spike p y x - freq p * (1 - spike p 0 x)

variable {p : Idl} {x y : R} {f : R → ℝ}

theorem freq_pos (hp : Prime p) : 0 < freq p := inv_pos.mpr (sub_pos.mpr (prime_mass hp))

theorem spike_based (p : Idl) (y : R) : Based p (spike p y) :=
  fun _ _ h => by simp only [spike,h]

theorem centred_based (p : Idl) (y : R) : Based p (centred p y) :=
  fun _ _ h => by simp only [centred,spike,h]

theorem centred_at (hx : red p x ≠ 0) (y : R) :
    centred p y x = (if red p x = red p y then 1 else 0) - freq p := by
  simp [centred,spike,hx]

theorem centred_zero (hy : red p y ≠ 0) : centred p y 0 = 0 := by
  simp [centred,spike,Ne.symm hy]

theorem spike_eval (hp : p ≠ 0) (hf : Based p f) (y : R) :
    mean p (fun x => spike p y x * f x) = invN p * f y := by
  have := red_finite hp
  let := Fintype.ofFinite (O ⧸ p)
  rw [mean_eq hp]
  simp only [spike,red_rep,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [hf (red_rep p (red p y))]

theorem spike_mean (hp : p ≠ 0) (y : R) : mean p (spike p y) = invN p := by
  simpa only [mul_one] using spike_eval hp (f:=fun _ => 1) (fun _ _ _ => rfl) y

theorem centred_mean (hp : Prime p) (y : R) : mean p (centred p y) = 0 := by
  change mean p (fun x => spike p y x - freq p * (1 - spike p 0 x)) = _
  rw [(mean p).sub,(mean p).mul,(mean p).sub,spike_mean hp.ne_zero,
    spike_mean hp.ne_zero,mean_const hp.ne_zero]
  have h₁ := (sub_pos.mpr (prime_mass hp)).ne'
  have h₂ := (mass_pos hp.ne_zero).ne'
  unfold invN freq
  field_simp
  ring

theorem centred_pair (hp : Prime p) (hy : red p y ≠ 0) (x : R) :
    mean p (fun a => centred p x a * centred p y a) = invN p * centred p y x := by
  have hm (a : R) : centred p x a * centred p y a =
      spike p x a * centred p y a - freq p * (centred p y a - spike p 0 a * centred p y a) := by
    unfold centred
    ring
  simp only [hm,(mean p).sub,(mean p).mul,spike_eval hp.ne_zero (centred_based p y),
    centred_mean hp,centred_zero hy,mul_zero,sub_zero]

def md (s : Finset Idl) := ∏ p ∈ s, p
def kernel (s : Finset Idl) (y x : R) : ℝ := ∏ p ∈ s, centred p y x
def Good (s : Finset Idl) (y : R) : Prop := ∀ p ∈ s, red p y ≠ 0
def Primes (s : Finset Idl) : Prop := ∀ p ∈ s, Prime p

variable {s t : Finset Idl}

theorem Primes.sub (hs : Primes s) (ht : t ⊆ s) : Primes t := fun p h => hs p (ht h)
theorem Good.sub (hs : Good s y) (ht : t ⊆ s) : Good t y := fun p h => hs p (ht h)
theorem Primes.union (hs : Primes s) (ht : Primes t) : Primes (s ∪ t) :=
  fun p h => (mem_union.mp h).elim (hs p) (ht p)

theorem Primes.nz (hs : Primes s) : md s ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero

theorem md_mono (hs : s ⊆ t) : md s ∣ md t := prod_dvd_prod_of_subset s t id hs

theorem kernel_based (s : Finset Idl) (y : R) : Based (md s) (kernel s y) := by
  intro x z e
  apply prod_congr rfl
  intro p hp
  exact (centred_based p y).lift (dvd_prod_of_mem id hp) e

theorem prod_means (hs : Primes s) (f : Idl → R → ℝ)
    (hf : ∀ p ∈ s, Based p (f p)) :
    mean (md s) (fun x => ∏ p ∈ s, f p x) = ∏ p ∈ s, mean p (f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,md,mean_const one_ne_zero]
  | @insert p s hp ih =>
    have ht := hs.sub (subset_insert p s)
    have hq := hs p (mem_insert_self _ _)
    have he : IsCoprime p (md s) :=
      IsCoprime.prod_right fun q h => coprime_distinct hq (ht q h) (by rintro rfl; exact hp h)
    have hb : Based (md s) (fun x => ∏ q ∈ s, f q x) := by
      intro x z e
      exact prod_congr rfl fun q h => (hf q (mem_insert_of_mem h)).lift (dvd_prod_of_mem id h) e
    rw [show md (insert p s) = p * md s from prod_insert hp]
    simp only [prod_insert hp]
    rw [mean_prod hq.ne_zero ht.nz he (hf p (mem_insert_self _ _)) hb,
      ih ht (fun q h => hf q (mem_insert_of_mem h))]

theorem kernel_pair (hs : Primes s) (hy : Good s y) (x : R) :
    mean (md s) (fun a => kernel s x a * kernel s y a) =
      invN (md s) * kernel s y x := by
  unfold kernel
  simp only [← prod_mul_distrib]
  rw [prod_means hs _ (fun p _ => (centred_based p x).mul (centred_based p y))]
  rw [prod_congr rfl (fun p hp => centred_pair (hs p hp) (hy p hp) x),prod_mul_distrib]
  simp only [md,invN,mass_prod,prod_inv_distrib]

end Residues
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Distribution.lean.
open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

def mark (z : R) (p : Idl) (a : R) : Prop :=
  red p a = 0 ∨ red p a = red p z

theorem mark_iff (z : R) (p : Idl) (a : R) :
    mark z p a ↔ p ∣ prin a ∨ p ∣ prin (z-a) := by
  rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

def pool (L : ℝ) (I : Idl) (r : O ⧸ I) := fibre I r (side L) (side L)
def mean (L : ℝ) (I : Idl) := (side L:ℝ)^2 * invN I

variable {I p : Idl} {L : ℝ} {z : R}

theorem mem_pool {r : O ⧸ I} {a : R} : a ∈ pool L I r ↔ a ∈ space L ∧ red I a = r :=
  mem_filter

theorem mean_mul (L : ℝ) (I J : Idl) : mean L (I*J) = mean L I * invN J := by
  rw [mean,mean,invN_mul,mul_assoc]

theorem pool_bound (hl : 100000 ≤ L) (hi : I ≠ 0)
    (hb : ell I ≤ 792/100*L) (r : O ⧸ I) :
    |((pool L I r).card:ℝ) - mean L I| ≤ precision L * mean L I := by
  have h := area_uniform hl hi ((ell_le hi).mp hb) r (side L)
  have hp := mass_pos hi
  have ha : |mass I * ((pool L I r).card:ℝ) - (side L:ℝ)^2| ≤ precision L * (side L:ℝ)^2 := h
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul,abs_of_pos hp, mul_sub,
    mul_left_comm (mass I) (precision L),show mass I * mean L I = (side L:ℝ)^2 by
      rw [mean,invN,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]]
  exact ha

theorem mark_split (hc : IsCoprime I p) (hz : red p z ≠ 0)
    (r : O ⧸ I) (s : Finset Idl) (L : ℝ) :
    ∃ u v : O ⧸ (I*p),
      tally (pool L I r) (mark z) (insert p s) =
        tally (pool L (I*p) u) (mark z) s + tally (pool L (I*p) v) (mark z) s := by
  obtain ⟨u,hu⟩ := crt hc r 0
  obtain ⟨v,hv⟩ := crt hc r (red p z)
  refine ⟨u,v,?_⟩
  unfold tally
  have hd : Disjoint ((pool L (I*p) u).filter (allHit (mark z) s))
      ((pool L (I*p) v).filter (allHit (mark z) s)) := by
    rw [disjoint_left]
    intro a ha ha'
    have h₁ := ((hu a).mp (mem_pool.mp (mem_filter.mp ha).1).2).2
    have h₂ := ((hv a).mp (mem_pool.mp (mem_filter.mp ha').1).2).2
    exact hz (h₂.symm.trans h₁)
  rw [← Nat.cast_add,← card_union_of_disjoint hd]
  congr 2
  ext a
  simp only [mem_filter,mem_pool,mem_union,hu,hv,allHit,forall_mem_insert,mark]
  tauto

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {z : R} {I : Idl} {L : ℝ} {s : Finset Idl}

theorem mark_main (L : ℝ) (I p : Idl) (s : Finset Idl) (hp : p ∉ s) :
    mean L I * coeff g (insert p s) = 2 * (mean L (I*p) * coeff g s) := by
  rw [mean_mul,coeff,coeff,prod_insert hp,g]
  ring

theorem distribution (hl : 100000 ≤ L)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I + wt ell s ≤ 792/100*L) (r : O ⧸ I) :
    |tally (pool L I r) (mark z) s - mean L I * coeff g s| ≤
      precision L * mean L I * coeff g s := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    rw [tally_empty,coeff,prod_empty,mul_one,mul_one]
    exact pool_bound hl hi (by simpa [wt] using hb) r
  | @insert p s hn ih =>
    obtain ⟨hp',hz⟩ := hp p (mem_insert_self _ _)
    obtain ⟨u,v,he⟩ := mark_split (hc p (mem_insert_self _ _)) hz r s L
    have hs : ∀ q ∈ s, Prime q ∧ red q z ≠ 0 := fun q hq => hp q (mem_insert_of_mem hq)
    have ht : ∀ q ∈ s, IsCoprime (I*p) q := fun q hq =>
      (hc q (mem_insert_of_mem hq)).mul_left
        (coprime_distinct hp' (hs q hq).1 (by rintro rfl;exact hn hq))
    have hu : ell (I*p) + wt ell s ≤ 792/100*L := by
      rw [ell_mul hi hp'.ne_zero,add_assoc]
      rwa [wt,sum_insert hn] at hb
    have ih' := ih hs (mul_ne_zero hi hp'.ne_zero) ht hu
    rw [he,mul_assoc (precision L),mark_main L I p s hn]
    have h := add_le_add (ih' u) (ih' v)
    rw [abs_le] at *
    grind

theorem level_pool (hl : 100000 ≤ L) (hi : I ≠ 0) (r : O ⧸ I)
    (hp : ∀ p ∈ s, Prime p ∧ red p z ≠ 0 ∧ IsCoprime I p)
    {t : ℝ} (ht : ell I + t ≤ 792/100*L) :
    Level (pool L I r) (mark z) ell g s (mean L I) (precision L) t := by
  intro d hd hb
  exact distribution hl (fun p h => ⟨(hp p (hd h)).1,(hp p (hd h)).2.1⟩)
    hi (fun p h => (hp p (hd h)).2.2) (by linarith) r

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

def Rough (L : ℝ) (I : Idl) : Prop :=
  I ≠ 0 ∧ ∀ p : Idl, Prime p → p ∣ I → L < ell p

variable {z : R} {B L : ℝ} {I J : Idl}

theorem coprime_test (hi : I ≠ 0)
    (hc : ∀ p : Idl, Prime p → p ∣ I → p ∣ J → False) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hn
  have h₁ := Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)
  have hnz := ne_zero_of_dvd_ne_zero hi h₁
  exact hc p ((Ideal.prime_iff_isPrime hnz).mpr hp.isPrime) h₁
    (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))

theorem Rough.coprime (hi : Rough L I) (hj : Prime J) (hw : ell J ≤ L) : IsCoprime I J := by
  refine coprime_test hi.1 ?_
  intro p hp hd he
  exact (hi.2 p hp hd).not_ge ((ell_mono he hj.ne_zero).trans hw)

theorem g_pos (hp : Prime I) : 0 < g I := mul_pos (by norm_num) (invN_pos hp.ne_zero)

theorem g_lt (h : 2 ≤ ell I) : g I < 1 := by
  have hn : I ≠ 0 := by
    rintro rfl
    norm_num [ell,mass] at h
  have hm : 2 < mass I := by
    rw [← exp_ell hn]
    exact lt_of_lt_of_le (by linarith [exp_one_gt_d9] : 2 < exp 1) (exp_le_exp.mpr (by linarith))
  rw [g,invN,← div_eq_mul_inv,div_lt_iff₀ (mass_pos hn),one_mul]
  exact hm

namespace Setup

variable (S : Setup z B)
def x (L : ℝ) := pool L S.H S.r
def y (L : ℝ) := mean L S.H

theorem big {p : Idl} (hp : p ∈ band B L) :
    Prime p ∧ red p z ≠ 0 ∧ IsCoprime S.H p := by
  obtain ⟨ha,hb,_⟩ := mem_band.mp hp
  refine ⟨ha,fun he => ?_,S.free p ha hb⟩
  exact hb.not_ge ((ell_mono ((red_iff_dvd _ _).mp he) S.nonzero).trans S.bound)

def Ready (L : ℝ) : Prop := 100000 ≤ L ∧ B ≤ L ∧ ell S.H ≤ 1/100*L

theorem ready : ∀ᶠ L in atTop, S.Ready L := by
  filter_upwards [eventually_ge_atTop (100000:ℝ),eventually_ge_atTop B,
    eventually_ge_atTop (100 * ell S.H)] with L ha hb hc
  exact ⟨ha,hb,by linarith⟩

theorem level (hl : S.Ready L) :
    Level (S.x L) (mark z) ell g (band B L) (S.y L) (precision L) (791/100*L) :=
  level_pool hl.1 S.pos S.r (fun _ => S.big) (by linarith [hl.2.2])

theorem large_coprime (hl : S.Ready L) (hi : Rough L I) : IsCoprime S.H I := by
  refine coprime_test S.pos fun p hp hd hd' => hp.not_isUnit ?_
  exact (S.free p hp (hl.2.1.trans_lt (hi.2 p hp hd'))).symm.isUnit_of_dvd hd

end Setup

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real
variable {z : R} {B L : ℝ} {I : Idl}

namespace Setup

variable (S : Setup z B)

def along (L : ℝ) (I : Idl) (c : R) :=
  (S.x L).filter (fun a => red I a = red I c)

theorem level_along (hl : S.Ready L) (hi : Rough L I) (c : R) :
    Level (S.along L I c) (mark z) ell g (band B L)
      (S.y L * invN I) (precision L) (791/100*L - ell I) := by
  obtain ⟨w,hw⟩ := crt (S.large_coprime hl hi) S.r (red I c)
  have he : S.along L I c = pool L (S.H*I) w := by
    ext a
    simp only [along,x,mem_filter,mem_pool,hw,and_assoc]
  rw [he,y,← mean_mul]
  refine level_pool hl.1 (mul_ne_zero S.pos hi.1) w ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := S.big hp
    exact ⟨h₁,h₂,h₃.mul_left (hi.coprime h₁ (mem_band.mp hp).2.2)⟩
  rw [ell_mul S.pos hi.1]
  linarith [hl.2.2]

theorem positive (hl : S.Ready L) : 0 < S.y L :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (side_height (by linarith [hl.1] : 1024 ≤ L)).1) _)
    (invN_pos S.pos)

end Setup

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, PrimeClasses.lean.
open Finset Filter Topology
noncomputable section
namespace AllIdealPrimes

open NumberField CMGold MaynardClassOrbit MaynardHeckeBoundary MaynardClassChar
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

-- Apache-2.0. The character average and inversion follow the argument of ji-jia
-- in MAYClassPrimeTheorem, based on sudaoer. Here all prime ideals are retained.

def pr (K : Type) [Field K] [NumberField K] (x : ℝ) :=
  (idealBall K ⌊x⌋₊).filter Prime

theorem char_theta (χ : Character K) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ pr K x, (Real.log (J.absNorm:ℝ):ℂ) * χ (idealClass J)) / (x:ℂ))
        atTop (𝓝 (mainValue χ)) := by
  have h := weighted_prime_average (norm_idealTwist χ) Prime
    (fun _ h => (Ideal.prime_iff_isPrime (by
      intro he
      rw [he,← Ideal.zero_eq_bot,map_zero] at h
      exact Nat.not_prime_zero h)).mpr (Ideal.isPrime_of_irreducible_absNorm h))
    (fun _ h => h) (class_weighted_average χ)
  apply h.congr
  intro x
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [idealTwist_apply _ (mem_filter.mp hJ).2.ne_zero]

def theta (C : ClassGroup (𝓞 K)) (x : ℝ) :=
  ∑ J ∈ pr K x with idealClass J = C, Real.log (J.absNorm:ℝ)

theorem fourier (C : ClassGroup (𝓞 K)) (x : ℝ) :
    (∑ D, dual K D C⁻¹ *
      ∑ J ∈ pr K x, (Real.log (J.absNorm:ℝ):ℂ) * dual K D (idealClass J)) =
      (classNumber K:ℂ) * theta C x := by
  simp only [mul_sum]
  rw [sum_comm,theta,Complex.ofReal_sum,sum_filter,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hh (D : ClassGroup (𝓞 K)) :
      dual K D C⁻¹ * ((Real.log (J.absNorm:ℝ):ℂ) * dual K D (idealClass J)) =
        (Real.log (J.absNorm:ℝ):ℂ) * dual K D (C⁻¹ * idealClass J) := by
    rw [map_mul,mul_left_comm]
  simp_rw [hh]
  rw [← mul_sum,sum_dual,inv_mul_eq_one]
  by_cases hj : idealClass J = C
  · simp [hj,mul_comm]
  simp [hj,Ne.symm hj]

end AllIdealPrimes
end

open Finset Filter Topology
noncomputable section
namespace AllIdealPrimes

open NumberField CMGold MaynardClassOrbit MaynardHeckeBoundary MaynardClassChar
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem complex_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => (theta C x:ℂ) / (x:ℂ)) atTop (𝓝 (classMain C)) := by
  have h := (tendsto_finsetSum univ (fun D _ =>
    (char_theta (dual K D)).const_mul (dual K D C⁻¹))).div_const (classNumber K:ℂ)
  apply h.congr
  intro x
  have hn : (classNumber K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero K)
  simp_rw [← mul_div_assoc,← sum_div,fourier]
  rw [div_right_comm,mul_div_cancel_left₀ _ hn]

theorem theta_limit (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => theta C x / x)
      atTop (𝓝 ((classNumber K:ℝ)⁻¹)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (complex_limit C)
  rw [main_without_exception C no_class_exception] at h
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.one_re,one_div] at h
  simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.ofReal_re] using h

end AllIdealPrimes
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

abbrev Cl := ClassGroup O
def oneClass (C : Cl) (x : ℝ) :=
  (ball x).filter (fun J => Prime J ∧ cl J = C)

def classPrimes (C : Cl) (L : ℝ) :=
  (primes L).filter (fun J => cl J = C)

theorem mem_classPrimes {C : Cl} {I : Idl} {L : ℝ} :
    I ∈ classPrimes C L ↔ Prime I ∧ ell I ≤ L ∧ cl I = C := by
  rw [classPrimes,mem_filter,mem_primes,and_assoc]

theorem oneClass_nested (C : Cl) : Nested (oneClass C) mass := by
  intro x y hx hxy
  ext J
  simp only [oneClass,mem_filter,mem_ball hx.le,mem_ball (hx.le.trans hxy)]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.trans hxy⟩,h.2⟩,h.1.2⟩⟩

theorem class_nested (C : Cl) : Nested (classPrimes C) ell := by
  intro x y hx hxy
  ext J
  rw [mem_filter,mem_classPrimes,mem_classPrimes]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.trans hxy,h.2.2⟩,h.2.1⟩⟩

theorem oneClass_eq (C : Cl) (L : ℝ) : oneClass C (exp L) = classPrimes C L := by
  ext J
  rw [oneClass,mem_filter,mem_ball (exp_pos _).le,mem_classPrimes]
  exact ⟨fun h => ⟨h.2.1,(ell_le h.1.1).mpr h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.ne_zero,(ell_le h.1.ne_zero).mp h.2.1⟩,h.1,h.2.2⟩⟩

def density : ℝ := (classNumber K:ℝ)⁻¹

theorem class_theta (C : Cl) :
    Tendsto (fun x => total (oneClass C) ell x / x) atTop (𝓝 density) := by
  apply (AllIdealPrimes.theta_limit C).congr
  intro x
  rw [AllIdealPrimes.theta,AllIdealPrimes.pr,filter_filter]
  rfl

theorem class_weighted (C : Cl) :
    Tendsto (fun L => total (classPrimes C) (fun p => ell p * invN p) L / L)
      atTop (𝓝 density) := by
  apply ((oneClass_nested C).log_limit (class_theta C)).congr
  intro L
  rw [recip,oneClass_eq,total]
  simp only [invN,div_eq_mul_inv]

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

theorem class_interval (C : Cl) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    recip (classPrimes C) ell (fun p => ell p * invN p) y -
        recip (classPrimes C) ell (fun p => ell p * invN p) x =
      ∑ p ∈ band x y with cl p = C, invN p := by
  have he (r : ℝ) : recip (classPrimes C) ell (fun p => ell p * invN p) r =
      ∑ p ∈ classPrimes C r, invN p :=
    sum_congr rfl fun p hp =>
      mul_div_cancel_left₀ _ (ell_pos (mem_classPrimes.mp hp).1).ne'
  rw [he,he,sub_eq_iff_eq_add',← class_nested C hx hxy]
  have hh : (band x y).filter (fun p => cl p = C) =
      (classPrimes C y).filter (fun p => ¬ell p ≤ x) := by
    ext p
    rw [mem_filter,mem_band,mem_filter,mem_classPrimes,not_le]
    tauto
  rw [hh,sum_filter_add_sum_filter_not]

theorem class_band (C : Cl) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L) with cl p = C, invN p)
      atTop (𝓝 (density * log (b/a))) := by
  apply ((class_nested C).local_limit (class_weighted C) ha hab).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact class_interval C (mul_pos ha hl) (mul_le_mul_of_nonneg_right hab hl.le)

theorem density_pos : 0 < density := by
  unfold density
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (classNumber_ne_zero K)))

theorem density_le : density ≤ 1/4 := by
  rw [density,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast class_lower)

theorem total_density : (∑ _C : Cl, density) = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (classNumber_ne_zero K))

theorem total_by_class (s : Finset Idl) (f : Idl → ℝ) :
    (∑ C : Cl, ∑ p ∈ s with cl p = C, f p) = ∑ p ∈ s, f p :=
  Mine41.sum_fibers_eq s univ cl f (fun _ _ => mem_univ _)

theorem prime_weighted :
    Tendsto (fun L => (∑ p ∈ primes L, ell p * invN p) / L) atTop (𝓝 1) := by
  have h := tendsto_finsetSum univ (fun C _ => class_weighted C)
  rw [total_density] at h
  apply h.congr
  intro L
  simp only [total,classPrimes,← sum_div,total_by_class]

theorem prime_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), invN p) atTop (𝓝 (log (b/a))) := by
  have h := tendsto_finsetSum univ (fun C _ => class_band C ha hab)
  rw [← sum_mul,total_density,one_mul] at h
  exact h.congr fun L => total_by_class _ _

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, EulerProduct.lean.
open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

def factor (B L : ℝ) := V g (band B L)

theorem g_eq (p : Idl) (hp : p ≠ 0) : g p = 2 * exp (-ell p) := by
  rw [g,invN,exp_neg,exp_ell hp]

theorem max_g (h : p ∈ band B L) : g p ≤ 2 * exp (-B) := by
  obtain ⟨hp,hb,_⟩ := mem_band.mp h
  rw [g_eq p hp.ne_zero]
  gcongr

theorem reg (hb : 2 ≤ B) (L : ℝ) : Regular g (band B L) := by
  intro i hi
  refine ⟨(g_pos (mem_band.mp hi).1).le,(max_g hi).trans ?_⟩
  have h : 4 ≤ exp B := by
    have ht : 2*2 ≤ exp 1 * exp 1 :=
      mul_self_le_mul_self (by norm_num) (by linarith [exp_one_gt_d9])
    rw [← exp_add] at ht
    exact le_trans (by linarith : (4:ℝ) ≤ exp (1+1)) (exp_le_exp.mpr (by linarith))
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (exp_pos B) (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

theorem weights_nn (B L : ℝ) : ∀ i ∈ band B L, 0 ≤ ell i :=
  fun _ hi => (ell_pos (mem_band.mp hi).1).le

theorem band_subset {B' L' : ℝ} (hb : B ≤ B') (hl : L' ≤ L) :
    band B' L' ⊆ band B L := by
  intro p hp
  obtain ⟨pp,h₁,h₂⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨pp,hb.trans_lt h₁,h₂.trans hl⟩

theorem band_empty (h : L ≤ B) : band B L = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hx := mem_band.mp hp
  exact hx.2.1.not_ge (hx.2.2.trans h)

theorem factor_pos (hb : 2 ≤ B) (L : ℝ) : 0 < factor B L := (reg hb L).V_pos

theorem factor_le_one (hb : 2 ≤ B) (L : ℝ) : factor B L ≤ 1 := (reg hb L).V_le_one

theorem factor_anti (hb : 2 ≤ B) (h : M ≤ L) : factor B L ≤ factor B M :=
  (reg hb L).V_le (band_subset le_rfl h)

theorem factor_mul (h : B ≤ M) (h' : M ≤ L) :
    factor B M * factor M L = factor B L := by
  have he : band B M ∪ band M L = band B L := by
    ext p
    simp only [mem_union,mem_band]
    grind
  have hd : Disjoint (band B M) (band M L) := by
    rw [disjoint_left]
    exact fun p hp hp' => (mem_band.mp hp').2.1.not_ge (mem_band.mp hp).2.2
  unfold factor V
  rw [← prod_union hd,he]

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem log_local {x : ℝ} (h : x ≤ 1/2) :
    x ≤ -log (1-x) ∧ -log (1-x) ≤ (1+2*x)*x := by
  have hp : 0 < 1-x := by linarith
  have hb := one_sub_inv_le_log_of_pos hp
  have hu : (1-x)⁻¹ ≤ 1+(1+2*x)*x := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
  constructor <;> linarith [log_le_sub_one_of_pos hp]

theorem log_band (hb : 2 ≤ B) (L : ℝ) {δ : ℝ} (hd : ∀ i ∈ band B L, g i ≤ δ) :
    (∑ i ∈ band B L, g i) ≤ -log (factor B L) ∧
    -log (factor B L) ≤ (1+2*δ)*(∑ i ∈ band B L, g i) := by
  rw [factor,V,log_prod (fun _ hi => ((reg hb L).pos hi).ne'),← sum_neg_distrib,mul_sum]
  have h := reg hb L
  constructor
  · exact sum_le_sum fun i hi => (log_local (h i hi).2).1
  exact sum_le_sum fun i hi => (log_local (h i hi).2).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [hd i hi]) (h i hi).1)

theorem g_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), g p) atTop (𝓝 (2*log (b/a))) := by
  simpa only [g,mul_sum] using (prime_band ha hab).const_mul 2

theorem shrink {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => 2*exp (-(a*L))) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_def,id_eq] using
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).const_mul 2

theorem log_band_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => -log (factor (a*L) (b*L))) atTop (𝓝 (2*log (b/a))) := by
  have h := g_band ha hab
  have ht := (((shrink ha).const_mul 2).const_add 1).mul h
  rw [mul_zero,add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h ht
  · exact he.mono fun L hl => (log_band hl (b*L) (fun i hi => max_g hi)).1
  exact he.mono fun L hl => (log_band hl (b*L) (fun i hi => max_g hi)).2

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem factor_empty (h : L ≤ B) : factor B L = 1 := by
  rw [factor,band_empty h,V,prod_empty]

theorem inv_factor_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => (factor (a*L) (b*L))⁻¹) atTop (𝓝 ((b/a)^2)) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (log_band_limit ha hab)
  simp only [Function.comp_def] at ht
  rw [two_mul,exp_add,exp_log (div_pos (ha.trans_le hab) ha),← sq] at ht
  apply ht.congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop (2:ℝ))] with L hl
  change 2 ≤ a*L at hl
  rw [exp_neg,exp_log (factor_pos hl (b*L))]

theorem ratio_limit (hb : 2 ≤ B) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (fun L => factor B (a*L) / factor B L) atTop (𝓝 ((1/a)^2)) := by
  apply (inv_factor_limit ha ha').congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop B),eventually_ge_atTop (0:ℝ)] with L hl hv
  have hx : a*L ≤ L := mul_le_of_le_one_left hv ha'
  rw [one_mul,← factor_mul (show B ≤ a*L from hl) hx,
    div_mul_eq_div_div,div_self (factor_pos hb _).ne',one_div]

theorem step_threshold :
    ∀ᶠ B in atTop, ∀ M L, 5/6*L ≤ M → M ≤ L → factor B M ≤ 3/2*factor B L := by
  have ht := inv_factor_limit (by norm_num : (0:ℝ) < 5/6) (by norm_num : (5:ℝ)/6 ≤ 1)
  obtain ⟨y,hy⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num :
    ((1:ℝ)/(5/6))^2 < 3/2))
  filter_upwards [eventually_ge_atTop y,eventually_ge_atTop (3:ℝ)] with B hb hb'
  intro M L h₁ h₂
  by_cases h : L ≤ B
  · rw [factor_empty (h₂.trans h),factor_empty h]
    norm_num
  have hu := hy L (by linarith)
  rw [one_mul,← one_div,div_lt_iff₀ (factor_pos (by linarith) L)] at hu
  by_cases hm : B ≤ M
  · have hcmp : factor (5/6*L) L ≤ factor M L :=
      (reg (by linarith : 2 ≤ 5/6*L) L).V_le (band_subset h₁ le_rfl)
    rw [← factor_mul hm h₂]
    have hstep : 1 ≤ 3/2 * factor M L := by linarith
    have hp := factor_pos (by linarith : 2 ≤ B) M
    linarith [mul_le_mul_of_nonneg_left hstep hp.le]
  have hcmp : factor (5/6*L) L ≤ factor B L :=
    (reg (by linarith : 2 ≤ 5/6*L) L).V_le (band_subset (by linarith) le_rfl)
  rw [factor_empty (le_of_not_ge hm)]
  linarith

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem weighted_band (B : ℝ) :
    ∀ᶠ L in atTop, (∑ p ∈ band B L, ell p * g p) ≤ 201/100*L := by
  filter_upwards [prime_weighted.eventually_lt_const
    (by norm_num : (1:ℝ) < 201/200),eventually_gt_atTop (0:ℝ)] with L h hp
  rw [div_lt_iff₀ hp] at h
  calc
    _ ≤ ∑ p ∈ primes L, ell p * g p := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hm _ => ?_
      have hq := (mem_primes.mp hm).1
      exact mul_nonneg (ell_pos hq).le (g_pos hq).le
    _ = 2 * ∑ p ∈ primes L, ell p * invN p := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => mul_left_comm _ _ _
    _ ≤ _ := by linarith

theorem weighted_all :
    ∀ᶠ B in atTop, ∀ L, (∑ p ∈ band B L, ell p * g p) ≤ 201/100 * max L 0 := by
  obtain ⟨X,hx⟩ := eventually_atTop.1 (weighted_band 2)
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (2:ℝ)] with B hb hb'
  intro L
  by_cases h : L ≤ B
  · rw [band_empty h,sum_empty]
    positivity
  refine le_trans ?_ ((hx L (by linarith)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  exact sum_le_sum_of_subset_of_nonneg (band_subset hb' le_rfl) fun p hp _ =>
    mul_nonneg (weights_nn _ _ p hp) (reg le_rfl L p hp).1

theorem factor_growth (hb : 100000 ≤ B) :
    ∀ᶠ L in atTop, -log (factor B L) ≤ L / 20000 := by
  filter_upwards [weighted_band B,eventually_ge_atTop (0:ℝ)] with L h hp
  have h₂ : 2 ≤ B := by linarith
  have he := (log_band h₂ L (fun i hi => (reg h₂ L i hi).2)).2
  have hx : 100000 * (∑ i ∈ band B L, g i) ≤ ∑ i ∈ band B L, ell i * g i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hb.trans (mem_band.mp hi).2.1.le) (reg h₂ L i hi).1
  linarith

end Irred30
end

open Finset Filter Topology
noncomputable section
namespace Irred30

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem remainder (hb : 100000 ≤ B) :
    ∀ᶠ L in atTop, precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L := by
  filter_upwards [factor_growth hb,eventually_ge_atTop (100000:ℝ)] with L hl hx
  have hp := factor_pos (by linarith : 2 ≤ B) L
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr hp)).mp
  rw [mul_assoc, mul_assoc (1/10000:ℝ),mul_inv_cancel₀ hp.ne',mul_one,← pow_succ]
  have eq : (factor B L)⁻¹ = exp (-log (factor B L)) := by
    rw [exp_neg, exp_log hp]
  rw [eq,← exp_nat_mul,precision,← exp_add]
  apply le_trans (exp_le_exp.mpr (show -L/200 + (10+1:ℕ)* -log (factor B L) ≤ -(10:ℝ) by
    push_cast; linarith))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (10:ℝ) = (10:ℕ)*1 by norm_num,exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 10
  linarith

theorem sub_remainder (hb : 2 ≤ B) (M : ℝ) (hm : M ≤ L)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L) :
    precision L * (factor B M)⁻¹^10 ≤ 1/10000 * factor B L := by
  have h := one_div_le_one_div_of_le (factor_pos hb L) (factor_anti hb hm)
  simp only [one_div] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (inv_nonneg.mpr (factor_pos hb M).le) h _) (exp_pos _).le) he

theorem total_remainder (hb : 2 ≤ B)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/10000 * factor B L) :
    precision L ≤ 1/10000 * factor B L := by
  have hv : 1 ≤ (factor B L)⁻¹ := by
    rw [← one_div,le_div_iff₀ (factor_pos hb L),one_mul]
    exact factor_le_one hb L
  exact (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hv (n := 10))).trans he

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Dimension.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}


structure Dimension (f : Idl → ℝ) (k : ℕ) : Prop where
  bounds : ∀ M, ∀ p ∈ band 2 M, 0 ≤ f p ∧ f p ≤ g p
  total : ∀ {a b : ℝ}, 0 < a → a ≤ b →
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), f p) atTop (𝓝 (k*log (b/a)))

theorem double_dim : Dimension g 2 := by
  exact ⟨fun _ _ hp => ⟨(g_pos (mem_band.mp hp).1).le,le_rfl⟩,fun ha hab => by
    push_cast; exact g_band ha hab⟩

theorem half_dim : Dimension invN 1 := by
  constructor
  · intro M p hp
    have h := (invN_pos (mem_band.mp hp).1.ne_zero).le
    exact ⟨h,le_mul_of_one_le_left h (by norm_num : (1:ℝ) ≤ 2)⟩
  intro a b ha hab
  rw [Nat.cast_one,one_mul]
  exact prime_band ha hab

theorem freq_id {p : Idl} (hp : Prime p) : (1-invN p)*freq p = invN p := by
  have hn := mass_pos hp.ne_zero
  have hq : 0 < mass p - 1 := sub_pos.mpr (prime_mass hp)
  unfold freq invN
  field_simp

theorem freq_bounds {p : Idl} (hp : p ∈ band 2 M) :
    0 ≤ freq p ∧ freq p ≤ g p := by
  have hq := (mem_band.mp hp).1
  have hn := freq_pos hq
  have hh := (reg le_rfl M _ hp).2
  rw [g] at hh ⊢
  exact ⟨hn.le,by nlinarith [freq_id hq]⟩

theorem switched_dim : Dimension freq 1 := by
  refine ⟨fun _ _ hp => freq_bounds hp,?_⟩
  intro a b ha hab
  have h := half_dim.total ha hab
  have ht := ((shrink ha).const_add 1).mul h
  rw [add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h ht
  · refine Eventually.of_forall fun L => sum_le_sum fun p hp => ?_
    have hq := (mem_band.mp hp).1
    unfold invN freq
    exact inv_anti₀ (sub_pos.mpr (prime_mass hq)) (sub_le_self _ zero_le_one)
  filter_upwards [he] with L hl
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hq := (mem_band.mp hp).1
  have hx := (freq_bounds (band_subset hl le_rfl hp)).2.trans (max_g hp)
  linarith [freq_id hq,mul_le_mul_of_nonneg_left hx (invN_pos hq.ne_zero).le]

theorem v_ident (s : Finset Idl) (hs : ∀ p ∈ s, Prime p) :
    V invN s * V freq s = V g s := by
  rw [V,V,V,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [g]
  linarith [freq_id (hs i hi)]

namespace Dimension

theorem dominated (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) (p : Idl) (hp : p ∈ band B L) :
    0 ≤ f p ∧ f p ≤ g p := h.bounds L p (band_subset hb le_rfl hp)

theorem regular (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) : Regular f (band B L) :=
  fun _ hi => ⟨(h.dominated hb L _ hi).1, (h.dominated hb L _ hi).2.trans (reg hb L _ hi).2⟩

theorem compare (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) :
    factor B L ≤ V f (band B L) := by
  apply prod_le_prod₀ (fun _ hi => ((reg hb L).pos hi).le)
  exact fun p hp => sub_le_sub_left (h.dominated hb L _ hp).2 _

theorem log_est (h : Dimension f k) (hb : 2 ≤ B) (L : ℝ) :
    (∑ i ∈ band B L, f i) ≤ -log (V f (band B L)) ∧
    -log (V f (band B L)) ≤ (1+2*(2*exp (-B)))*(∑ i ∈ band B L, f i) := by
  have hg := h.regular hb L
  rw [V,log_prod (fun _ hi => (hg.pos hi).ne'),← sum_neg_distrib,mul_sum]
  constructor
  · exact sum_le_sum fun i hi => (log_local (hg i hi).2).1
  exact sum_le_sum fun i hi => (log_local (hg i hi).2).2.trans
    (mul_le_mul_of_nonneg_right (by linarith [((h.dominated hb L i hi).2).trans (max_g hi)])
      (hg i hi).1)

theorem log_limit (h : Dimension f k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => -log (V f (band (a*L) (b*L)))) atTop (𝓝 (k*log (b/a))) := by
  have hl := h.total ha hab
  have ht := (((shrink ha).const_mul 2).const_add 1).mul hl
  rw [mul_zero,add_zero,one_mul] at ht
  have he := (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
  · exact he.mono fun _ hu => (h.log_est hu _).1
  exact he.mono fun _ hu => (h.log_est hu _).2

theorem ratio (h : Dimension f k) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (fun L => (V f (band (a*L) L))⁻¹) atTop (𝓝 ((1/a)^k)) := by
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (h.log_limit ha ha')
  simp only [Function.comp_def,one_mul,exp_nat_mul,exp_log (div_pos zero_lt_one ha)] at ht
  apply ht.congr'
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop (2:ℝ))] with L hl
  change 2 ≤ a*L at hl
  rw [exp_neg,exp_log (h.regular hl L).V_pos]

end Dimension

end Sieve
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Labels.lean.
open Finset Filter Topology
noncomputable section
namespace Irred30.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

-- Harmonic bins and the rounding error follow SieveCertificate.
def edge (j : ℕ) : ℝ := exp (hsum j - hsum 615)
theorem edge_pos (j : ℕ) : 0 < edge j := exp_pos _
theorem edge_last : edge 615 = 1 := by rw [edge,sub_self,exp_zero]

theorem edge_ratio (j : ℕ) : edge (j+1) / edge j = exp (1 / ((j:ℝ)+1)) := by
  rw [edge,edge,← exp_sub,hsum,sum_range_succ]
  unfold hsum
  congr 1
  ring

theorem edge_mono : Monotone edge := by
  apply monotone_nat_of_le_succ
  intro j
  rw [← one_le_div (edge_pos j),edge_ratio,one_le_exp_iff]
  positivity

theorem edge_le {j : ℕ} (hj : j ≤ 615) : 615 * edge j ≤ (j:ℝ)+1 := by
  have h : Monotone (fun i : ℕ => edge i / ((i:ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro i
    have h₁ := add_one_le_exp (1 / ((i:ℝ)+1))
    rw [← edge_ratio] at h₁
    have hp := edge_pos i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    field_simp at h₁
    linarith
  have hh := h hj
  dsimp only at hh
  rw [edge_last,div_le_div_iff₀ (by positivity) (by positivity)] at hh
  push_cast at hh
  linarith [edge_pos j]

def label (M : ℝ) (p : Idl) : ℕ :=
  if h : ∃ j : ℕ, ell p ≤ edge j * M then Nat.find h else 0

theorem label_spec (hp : ell p ≤ M) :
    ell p ≤ edge (label M p) * M ∧
    ∀ j, ell p ≤ edge j * M → label M p ≤ j := by
  have h : ∃ j : ℕ, ell p ≤ edge j * M := ⟨615,by rw [edge_last,one_mul]; exact hp⟩
  rw [label,dite_eq_left h]
  exact ⟨Nat.find_spec h,fun _ he => Nat.find_min' h he⟩

theorem label_le (hp : ell p ≤ M) : label M p ≤ 615 :=
  (label_spec hp).2 615 (by rw [edge_last,one_mul];exact hp)

theorem label_le_iff (hp : ell p ≤ M) (hm : 0 ≤ M) (j : ℕ) :
    label M p ≤ j ↔ ell p ≤ edge j * M :=
  ⟨fun h => (label_spec hp).1.trans (mul_le_mul_of_nonneg_right (edge_mono h) hm),
    (label_spec hp).2 j⟩

theorem label_zero (hp : ell p ≤ M) (hm : 0 ≤ M) :
    label M p = 0 ↔ ell p ≤ edge 0 * M := by
  simpa only [Nat.le_zero] using label_le_iff hp hm 0

end Irred30.Sieve
end

open Finset Filter Topology
noncomputable section
namespace Irred30.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

theorem label_pos (hp : ell p ≤ M) (hm : 0 ≤ M) :
    0 < label M p ↔ edge 0 * M < ell p := by
  rw [← not_le,← not_le,label_le_iff hp hm]

theorem label_succ (hp : ell p ≤ M) (hm : 0 ≤ M) (j : ℕ) :
    label M p = j+1 ↔ edge j * M < ell p ∧ ell p ≤ edge (j+1)*M := by
  rw [← not_le,← label_le_iff hp hm,← label_le_iff hp hm]
  omega

theorem edge_large : ∀ᶠ M in atTop, 0 < M ∧ 2 ≤ edge 0 * M := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop (edge_pos 0)).eventually (eventually_ge_atTop 2)] with M h h'
  exact ⟨h,h'⟩

theorem pos_set (hm : 0 < M) (hd : 2 ≤ edge 0 * M) :
    (band 2 M).filter (fun p => 0 < label M p) = band (edge 0 * M) M := by
  ext p
  rw [mem_filter,mem_band,mem_band]
  constructor
  · rintro ⟨⟨hp,h₁,h₂⟩,hh⟩
    exact ⟨hp,(label_pos h₂ hm.le).mp hh,h₂⟩
  rintro ⟨hp,h₁,h₂⟩
  exact ⟨⟨hp,hd.trans_lt h₁,h₂⟩,(label_pos h₂ hm.le).mpr h₁⟩

theorem zero_set (hm : 0 < M) :
    (band 2 M).filter (fun p => label M p = 0) = band 2 (edge 0 * M) := by
  ext p
  rw [mem_filter,mem_band,mem_band]
  have he : edge 0 * M ≤ M := mul_le_of_le_one_left hm.le
    ((edge_mono (Nat.zero_le 615)).trans_eq edge_last)
  constructor
  · rintro ⟨⟨hp,h₁,h₂⟩,hh⟩
    exact ⟨hp,h₁,(label_zero h₂ hm.le).mp hh⟩
  rintro ⟨hp,h₁,h₂⟩
  exact ⟨⟨hp,h₁,h₂.trans he⟩,(label_zero (h₂.trans he) hm.le).mpr h₂⟩

theorem succ_set (hm : 0 < M) (hd : 2 ≤ edge 0 * M) {j : ℕ} (hj : j+1 ≤ 615) :
    (band 2 M).filter (fun p => label M p = j+1) = band (edge j*M) (edge (j+1)*M) := by
  ext p
  rw [mem_filter,mem_band,mem_band]
  have he : edge (j+1)*M ≤ M := mul_le_of_le_one_left hm.le
    ((edge_mono hj).trans_eq edge_last)
  have hh : 2 ≤ edge j * M := hd.trans (mul_le_mul_of_nonneg_right
    (edge_mono (Nat.zero_le j)) hm.le)
  constructor
  · rintro ⟨⟨hp,h₁,h₂⟩,ha⟩
    exact ⟨hp,(label_succ h₂ hm.le j).mp ha⟩
  rintro ⟨hp,h₁,h₂⟩
  exact ⟨⟨hp,hh.trans_lt h₁,h₂.trans he⟩,(label_succ (h₂.trans he) hm.le j).mpr ⟨h₁,h₂⟩⟩

end Irred30.Sieve
end

open Finset Filter Topology
noncomputable section
namespace Irred30.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

end Irred30.Sieve
end

open Finset Filter Topology
noncomputable section
namespace Irred30.Sieve

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

def rent (M : ℝ) (p : Idl) : ℝ := if label M p = 0 then 615 * ell p / M else 1

theorem rent_bounds (hm : 0 < M) (hp : p ∈ band 2 M) :
    0 ≤ rent M p ∧ rent M p ≤ 1 ∧ 615*ell p ≤ ((label M p:ℝ) + rent M p) * M := by
  have hw := (mem_band.mp hp).2.2
  have he := ell_pos (mem_band.mp hp).1
  have h : 615*ell p ≤ ((label M p:ℝ) + 1)*M := by
    have hu := mul_le_mul_of_nonneg_right (edge_le (label_le hw)) hm.le
    linarith [(label_spec hw).1]
  unfold rent
  split_ifs with hh
  · rw [hh,Nat.cast_zero,zero_add,div_mul_cancel₀ _ hm.ne']
    rw [hh,Nat.cast_zero,zero_add,one_mul] at h
    exact ⟨by positivity,(div_le_one hm).mpr h,le_rfl⟩
  exact ⟨zero_le_one,le_rfl,h⟩

set_option maxRecDepth 8192 in
theorem rent_large : ∀ᶠ M in atTop, (∑ p ∈ band (edge 0 * M) M, g p) ≤ 1401/100 := by
  have ht := g_band (edge_pos 0) (edge_mono (Nat.zero_le 615))
  have he : log (edge 0) = -hsum 615 := by rw [edge,hsum_zero,zero_sub,log_exp]
  rw [edge_last,one_div,log_inv,he,neg_neg] at ht
  have hh : 2 * hsum 615 < 1401/100 := by linarith only [hsum_615]
  apply (ht.eventually_lt_const hh).mono
  intro M h
  rw [one_mul] at h
  exact h.le

theorem rent_small :
    ∀ᶠ M in atTop, (∑ p ∈ band 2 (edge 0 * M), g p * (615 * ell p / M)) ≤ 201/100 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_id.const_mul_atTop
    (edge_pos 0)).eventually (weighted_band 2)] with M hm h
  change (∑ p ∈ band 2 (edge 0 * M), ell p * g p) ≤ 201/100 * (edge 0 * M) at h
  rw [show (∑ p ∈ band 2 (edge 0 * M), g p * (615 * ell p / M)) =
      (615 * ∑ p ∈ band 2 (edge 0 * M), ell p * g p) / M by
      rw [mul_sum,sum_div]
      exact sum_congr rfl fun p _ => by ring,div_le_iff₀ hm]
  have ht := edge_le (Nat.zero_le 615)
  norm_num at ht
  linarith [mul_le_mul_of_nonneg_right ht hm.le]

theorem rent_total :
    ∀ᶠ M in atTop, (∑ p ∈ band 2 M, g p * rent M p) ≤ 161/10 := by
  filter_upwards [edge_large,rent_large,rent_small] with M hm large small
  rw [← sum_filter_add_sum_filter_not _ (fun p => label M p = 0)]
  have hu : (∑ p ∈ band 2 M with label M p = 0, g p * rent M p) ≤ 201/100 := by
    rw [← zero_set hm.1] at small
    exact le_trans (sum_le_sum fun p hp => le_of_eq (by
      rw [rent,ite_eq_left (mem_filter.mp hp).2])) small
  have hv : (∑ p ∈ band 2 M with ¬ label M p = 0, g p * rent M p) ≤ 1401/100 := by
    rw [← pos_set hm.1 hm.2] at large
    have he : (band 2 M).filter (fun p => ¬ label M p = 0) =
        (band 2 M).filter (fun p => 0 < label M p) := by
      ext p
      simp [Nat.pos_iff_ne_zero]
    rw [he]
    exact le_trans (sum_le_sum fun p hp => le_of_eq (by
      rw [rent,ite_eq_right (mem_filter.mp hp).2.ne',mul_one])) large
  linarith

end Irred30.Sieve
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Bins.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30.Sieve

open Mine41 Real SieveCertificate
variable {ι : Type*} {g : ι → ℝ}

def Minor (k D N : ℕ) (A : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 N, 0 < A n →
    (n:ℝ)*A n < ∑ j ∈ Icc 1 (min n D), k*A (n-j)

theorem pmf_general {k D N : ℕ} {A : ℕ → ℝ}
    {S : ℝ → Finset ι} {K : ℝ → ι → ℕ} {δ : ℝ → ℝ}
    (ha : Minor k D N A)
    (hr : ∀ᶠ L in atTop, Regular g (S L))
    (hi : ∀ᶠ L in atTop, A 0 ≤ pmf g (S L) (K L) 0)
    (hp : ∀ j ∈ Icc 1 D,
        Tendsto (fun L => (j:ℝ)*(∑ i ∈ S L with K L i = j, g i)) atTop (𝓝 (k:ℝ)))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ᶠ L in atTop, ∀ i ∈ S L, 0 < K L i → g i ≤ δ L) :
    ∀ᶠ L in atTop, ∀ n ≤ N, A n ≤ pmf g (S L) (K L) n := by
  have h : ∀ n ≤ N, ∀ᶠ L in atTop, A n ≤ pmf g (S L) (K L) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hz : n = 0
      · exact hz.symm ▸ hi
      by_cases hpos : 0 < A n
      · have ht : Tendsto (fun L => ∑ j ∈ Icc 1 (min n D),
              (j:ℝ) * (∑ i ∈ S L with K L i = j, g i) * (A (n-j) - δ L))
            atTop (𝓝 (∑ j ∈ Icc 1 (min n D), k*A (n-j))) := by
          apply tendsto_finsetSum
          intro j hj
          have hj' : j ∈ Icc 1 D := by
            obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
            exact mem_Icc.mpr ⟨h₁,(le_min_iff.mp h₂).2⟩
          simpa only [sub_zero] using (hp j hj').mul (hδ.const_sub (A (n-j)))
        have hpast : ∀ᶠ L in atTop, ∀ j ∈ range n, A j ≤ pmf g (S L) (K L) j :=
          (eventually_all_finset _).mpr fun j hj => ih j (mem_range.mp hj) (by
            have := mem_range.mp hj
            omega)
        filter_upwards [hr,hs,hpast,ht.eventually_const_lt
          (ha n (mem_Icc.mpr ⟨by omega,hn⟩) hpos)] with L hreg small past hlt
        have hl := pmf_lower hreg D A (n := n) (fun j hj => past j (mem_range.mpr hj)) small
        exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz) : 0 < (n:ℝ))).mp
          (hlt.le.trans hl)
      filter_upwards [hr] with L hreg
      exact (not_lt.mp hpos).trans (pmf_nonneg hreg _ _)
  simpa only [mem_range,Nat.lt_succ_iff] using
    (eventually_all_finset (range (N+1)) (p := fun n L => A n ≤ pmf g (S L) (K L) n)).mpr
      (fun n hn => h n (by simpa using hn))


end Irred30.Sieve
end

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30.Sieve

open Mine41 Real SieveCertificate

variable {k : ℕ} {f : Idl → ℝ} {Z : ℕ → ℝ}
theorem first_mass (h : Dimension f k) (hz : Z 0 < exp (-(k:ℝ)*hsum 615)) :
    ∀ᶠ M in atTop, Z 0 ≤ pmf f (band 2 M) (label M) 0 := by
  have hl := h.log_limit (edge_pos 0) (edge_mono (Nat.zero_le 615))
  have he : log (edge 0) = -hsum 615 := by rw [edge,hsum_zero,zero_sub,log_exp]
  rw [edge_last,one_div,log_inv,he,neg_neg] at hl
  have ht := Real.continuous_exp.continuousAt.tendsto.comp hl.neg
  rw [← neg_mul] at ht
  filter_upwards [edge_large,ht.eventually_const_lt hz] with M hm hi
  rw [pmf_zero (h.regular le_rfl M),pos_set hm.1 hm.2]
  dsimp only [Function.comp_apply] at hi
  rw [one_mul,neg_neg,exp_log (h.regular hm.2 M).V_pos] at hi
  exact hi.le

theorem bin_mass (h : Dimension f k) (j : ℕ) (hj : j ∈ Icc 1 615) :
    Tendsto (fun M => (j:ℝ)*(∑ p ∈ band 2 M with label M p = j, f p))
      atTop (𝓝 (k:ℝ)) := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  cases j with
  | zero => omega
  | succ j =>
    have ht := (h.total (edge_pos j) (edge_mono (Nat.le_succ j))).const_mul ((j+1:ℕ):ℝ)
    rw [edge_ratio,log_exp,Nat.cast_add,Nat.cast_one,show
      ((j:ℝ)+1) * ((k:ℝ) * (1 / (j+1:ℝ))) = k by field_simp] at ht
    apply ht.congr'
    filter_upwards [edge_large] with M hm
    rw [succ_set hm.1 hm.2 hj₂,Nat.cast_succ]

theorem masses (h : Dimension f k) (hm : Minor k 615 4000 Z)
    (hz : Z 0 < exp (-(k:ℝ)*hsum 615)) :
    ∀ᶠ M in atTop, ∀ n ≤ 4000, Z n ≤ pmf f (band 2 M) (label M) n := by
  refine pmf_general hm (Eventually.of_forall (h.regular le_rfl)) (first_mass h hz) (bin_mass h)
    (shrink (edge_pos 0)) ?_
  filter_upwards [edge_large] with M hm p hp ha
  have hx : p ∈ band (edge 0 * M) M := by rw [← pos_set hm.1 hm.2]; exact mem_filter.mpr ⟨hp,ha⟩
  exact (h.bounds M p hp).2.trans (max_g hx)


def probLow (P : ℕ → ℕ) (n : ℕ) : ℝ := ((P (n+1):ℝ) - 1000000000000) / 10000000000000000
def deltaP (P : ℕ → ℕ) := stepMass P 10000000000000000

def Valid (f : Idl → ℝ) (P : ℕ → ℕ) : Prop :=
  ∀ᶠ M in atTop, ∀ n : ℕ, n ≤ 4000 → ∀ u : ℝ, ((n:ℝ)+39)*M ≤ 615*u →
    probLow P n ≤ cdf f ell (band 2 M) u

theorem valid (h : Dimension f k) {P : ℕ → ℕ} (h₀ : P 0 = 0)
    (ha : Minor k 615 4000 (deltaP P)) (hz : deltaP P 0 < exp (-(k:ℝ)*hsum 615)) :
    Valid f P := by
  filter_upwards [masses h ha hz,rent_total,eventually_gt_atTop (0:ℝ)] with M hm hr hp
  intro n hn u hu
  have hh : (∑ p ∈ band 2 M, f p * rent M p) ≤ 161/10 :=
    le_trans (sum_le_sum fun p hq => mul_le_mul_of_nonneg_right (h.bounds M p hq).2
      (rent_bounds hp hq).1) hr
  have hc := cdf_discrete (h.regular (le_refl 2) M)
    (fun p hq => ⟨(rent_bounds hp hq).1,(rent_bounds hp hq).2.1⟩)
    hh (by norm_num : (0:ℝ) < 615) hp.le (fun p hq => (rent_bounds hp hq).2.2) hu
  have he : probLow P n = (∑ i ∈ range (n+1), deltaP P i) - 1/10000 := by
    unfold deltaP probLow
    rw [sum_step,h₀]
    push_cast
    ring
  rw [he]
  exact le_trans (sub_le_sub_right (sum_le_sum fun i hi =>
    hm i ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn)) _) hc

theorem valid_two : Valid g pTab := valid double_dim low_begin.1
  (by simpa only [Minor,Minorant,Nat.cast_ofNat,deltaP,A] using A_minorant)
  (by simpa only [Nat.cast_ofNat,neg_mul,deltaP,A] using start_lt)

end Irred30.Sieve
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Scope.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


def Covers (f : Idl → ℝ) (σ r b B : ℝ) : Prop :=
  ∀ ⦃M⦄, 0 < M → ∀ ⦃s⦄, s ⊆ band B M → ∀ ⦃y t : ℝ⦄, 0 ≤ y → r*M ≤ t →
    ∀ (a : Weight R) (m : Idl → R → Prop), Control a m f ell s y t σ b

def Bound (f : Idl → ℝ) (σ r b : ℝ) := ∀ᶠ B in atTop, Covers f σ r b B

theorem switch_set (hs : s ⊆ band B M) {M' : ℝ} :
    s \ (s ∩ band B M') ⊆ band M' M := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp (hs hp)
  exact mem_band.mpr ⟨h₁,lt_of_not_ge (fun h =>
    hn (mem_inter.mpr ⟨hp,mem_band.mpr ⟨h₁,h₂,h⟩⟩)),h₃⟩

theorem shrink_ratio (h : Dimension f k) {M' ρ : ℝ} (hb : 2 ≤ B) (hm : 2 ≤ M')
    (hs : s ⊆ band B M) (hr : (V f (band M' M))⁻¹ ≤ ρ) :
    V f (s ∩ band B M') ≤ V f s * ρ := by
  have hv := ((h.regular hb M).sub hs).V_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hv.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (h.regular hm M).V_pos]
  have hp : 0 < V f (s ∩ band B M') := ((h.regular hb M).sub (inter_subset_left.trans hs)).V_pos
  have he : V f (s \ (s ∩ band B M')) * V f (s ∩ band B M') = V f s :=
    prod_sdiff inter_subset_left
  exact (mul_le_mul_of_nonneg_left ((h.regular hm M).V_le (switch_set hs)) hp.le).trans_eq
    ((mul_comm ..).trans he)

theorem base_upper (h : Dimension f k) (v : Valid f P)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (n : ℕ) (hn : n ≤ 4000)
    (hx : ((n:ℝ)+39)*2 ≤ 615*r) (hP : 1 ≤ probLow P n * (1+b)) : Bound f 1 r b := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ)]
    with B h₁ h₂ M hm s hs y t hy ht a m
  have ht₀ := (mul_nonneg hr hm.le).trans ht
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy ht₀ (by norm_num) hb
  have hs₂ := hs.trans (band_subset h₂ le_rfl)
  refine upper ((h.regular h₂ M).sub hs) (fun p hp => weights_nn B M _ (hs hp)) hy
    (u:=t/2) (by positivity) (by linarith) (hP.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (cdf_sub (h.regular le_rfl M) (weights_nn 2 M) hs₂ (t/2))
  exact hT M (by linarith) n hn (t/2) (by linarith [mul_le_mul_of_nonneg_right hx hm.le])

theorem trivial_lower (h : Dimension f k) (_hr : 0 ≤ r) (hb : 1 ≤ b) :
    Bound f (-1) r b := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with B hB M hm s hs y t hy ht a m
  have hn := a.nonneg (fun x => bit (safe m s x)) (fun _ => bit_nonneg _)
  change 0 ≤ screened a m s at hn
  have hv := ((h.regular hB M).sub hs).V_pos
  have hc := cap_nonneg a m f ell s y t
  unfold Control
  linarith [le_mul_of_one_le_right (mul_nonneg hy hv.le) hb]

theorem via_step (h : Dimension f k) {b' : ℝ} (hσ : |σ| ≤ 1) (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ b')
    (h' : Bound f σ (r+1/50) b) (hchild : Bound f (-σ) (r-1) c)
    (hlt : ((r+1/50)/r)^k * (b+c) < b'+c) : Bound f σ r b' := by
  let α := r/(r+1/50)
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r+1/50 := by linarith
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 1 := (div_le_one hr₁).mpr (by linarith)
  have he : 1/α = (r+1/50)/r := by unfold α;field_simp
  have ht := (h.ratio ha ha').mul_const (b+c)
  rw [he] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually_lt_const hlt)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ),h',hchild,
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))]
    with B h₀ hB hC hD hA M hm s hs y t hy hy' a m
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy ((mul_pos hr₀ hm).le.trans hy') hσ hu
  have hm' : 2 ≤ α*M := le_trans hA (mul_le_mul_of_nonneg_left (le_of_not_ge hM) ha.le)
  have hv := (h.regular hB M).sub hs
  have hh : (r+1/50)*(α*M) ≤ t := by unfold α;field_simp;exact hy'
  refine step hv hy inter_subset_left (hC (by positivity) inter_subset_right hy hh a m) ?_
    (shrink_ratio h hB hm' hs le_rfl) (add_nonneg hb hc) (hT M (by linarith)).le
  intro i hi e he _
  exact hD hm (he.trans hs) (mul_nonneg hy (hv i hi).1)
    (by linarith [(mem_band.mp (hs hi)).2.2]) _ _

end Sieve
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Geometric.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


def Decay (f : Idl → ℝ) (b B : ℝ) : Prop :=
  ∀ n : ℕ, Covers f 1 (12 + 2*n) (b*(1/3)^n) B

theorem geometric (h : Dimension f k) (hb : 2 ≤ B) (hm : 0 < M) (hs : s ⊆ band B M)
    (hw : (∑ p ∈ band B M, ell p * g p) ≤ 201/100 * M) (n : ℕ) :
    1 - cdf f ell s ((6+n)*M) ≤ (1 - cdf f ell s (6*M))*(1/3)^n := by
  have he := (h.regular hb M).sub hs
  have hr (n : ℕ) := tail_recur he (fun i hi => weights_nn _ _ _ (hs hi))
    M ((6+n)*M) (fun i hi => (mem_band.mp (hs hi)).2.2)
  have hs' : (∑ p ∈ s, ell p * f p) ≤ 201/100 * M := by
    apply le_trans _ hw
    refine le_trans (b:=∑ p ∈ s, ell p * g p) (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h.dominated hb M _ (hs hi)).2 (weights_nn _ _ _ (hs hi))) ?_
    exact sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
      mul_nonneg (weights_nn B M i hi) (reg hb M i hi).1
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : 0 ≤ 1-cdf f ell s ((6+n)*M) := sub_nonneg.mpr (cdf_le_one he _ _)
    have hu : 0 ≤ 1-cdf f ell s ((6+n)*M+M) := sub_nonneg.mpr (cdf_le_one he _ _)
    rw [Nat.cast_succ,← add_assoc,add_mul,one_mul,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/3))
    apply (mul_le_mul_iff_right₀ hm).mp
    have he' := (hr n).trans (mul_le_mul_of_nonneg_right hs' hl)
    have hw' := mul_le_mul_of_nonneg_right (show (201:ℝ)/100*3*M ≤ (6+n)*M+M by
      nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]) hu
    linarith

theorem decay (h : Dimension f k) (v : Valid f P) (hb : 0 ≤ b)
    (hp : 1 ≤ probLow P 3651 * (1+b)) : ∀ᶠ B in atTop, Decay f b B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ),weighted_all]
    with B h₁ h₂ h₃ n M hm s hs y t hy ht a m
  have ht' : 2*((6+(n:ℝ))*M) ≤ t := by linarith
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy (le_trans (by positivity) ht) (by norm_num) (by positivity)
  have hsub := hs.trans (band_subset h₂ le_rfl)
  have hu : 1 ≤ cdf f ell s (6*M) * (1+b) := by
    apply hp.trans
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply le_trans _ (cdf_sub (h.regular le_rfl M) (weights_nn 2 M) hsub _)
    exact hT M (by linarith) 3651 (by norm_num) _ (by push_cast;linarith)
  have hw := h₃ M
  rw [max_eq_left hm.le] at hw
  have he := geometric h h₂ hm hs hw n
  have hv := (h.regular h₂ M).sub hs
  have hw' : ∀ p ∈ s, 0 ≤ ell p := fun _ hx => weights_nn B M _ (hs hx)
  have hc := cdf_mono hv ell (show 6*M ≤ (6+n)*M from
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hm.le)
  refine upper hv hw' hy (by positivity) ht' ?_
  have hi : 1 - cdf f ell s (6*M) ≤ cdf f ell s ((6+n)*M) * b := by
    linarith [mul_le_mul_of_nonneg_right hc hb]
  linarith [he.trans (mul_le_mul_of_nonneg_right hi (by positivity))]

theorem tail_lower (h : Dimension f k) (hB : 10 ≤ B) (hb : 0 ≤ b)
    (hd : Decay f b B) (hr : ∀ M > B, (V f (band (13/15*M) M))⁻¹ ≤ 27/20)
    (N : ℕ) (hN : M ≤ N) (hm : 0 < M) (hs : s ⊆ band B M)
    (n : ℕ) (hy : 0 ≤ y) (ht : (13+2*n)*M ≤ t) :
    Control a m f ell s y t (-1) (b*(1/3)^n) := by
  induction N generalizing M s n with
  | zero => simp only [Nat.cast_zero] at hN;linarith
  | succ N ih =>
    by_cases hM : M ≤ B
    · rw [band_empty hM,subset_empty] at hs
      rw [hs]
      exact empty a m f ell hy (le_trans (by positivity) ht) (by norm_num) (by positivity)
    have hb' : 2 ≤ B := by linarith
    have hv := (h.regular hb' M).sub hs
    have hn : 13/15*M ≤ (N:ℝ) := by push_cast at hN;linarith
    have hh : (13+2*((n+1:ℕ):ℝ))*(13/15*M) ≤ t := by
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hs' : s ∩ band B (13/15*M) ⊆ band B (13/15*M) := inter_subset_right
    have hl := ih hn (by positivity) hs' (n+1) hh
    refine step (c:=b*(1/3)^n) hv hy inter_subset_left hl ?_
      (shrink_ratio h hb' (by linarith) hs (hr M (by linarith))) (by positivity) ?_
    · intro i hi e he _
      rw [neg_neg]
      exact hd n hm (he.trans hs) (mul_nonneg hy (hv i hi).1)
        (by linarith [(mem_band.mp (hs hi)).2.2]) _ _
    · rw [pow_succ]
      linarith [show 0 ≤ b*(1/3)^n by positivity]

theorem top_lower (h : Dimension f k) (v : Valid f P) (hb : 0 ≤ b)
    (hp : 1 ≤ probLow P 3651 * (1+b))
    (hk : ((1:ℝ)/(13/15))^k < 27/20) : Bound f (-1) 13 b := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((h.ratio (a:=13/15)
    (by norm_num) (by norm_num)).eventually_lt_const hk)
  filter_upwards [decay h v hb hp,eventually_ge_atTop T,eventually_ge_atTop (10:ℝ)]
    with B hd h₁ h₂ M hm s hs y t hy ht a m
  simpa using tail_lower (a:=a) (m:=m) h h₂ hb hd
    (fun L hl => (hT L (by linarith)).le) ⌈M⌉₊ (Nat.le_ceil _) hm hs 0 hy (by simpa using ht)

end Sieve
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Pricing.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


open SieveCertificate

def passage (i : ℕ) : ℝ := ((i:ℝ)+50)/50
def charge (n : ℕ) : ℝ := n/100000000
def costAt (i : ℕ) := (i+50)*615/100-39
def pays (P : ℕ → ℕ) (n j : ℕ) : Bool :=
  Nat.ble (10000000000000000*100000000 + 1000000000000*(100000000+n)) (P (j+1)*(100000000+n))

theorem pays_spec {n j : ℕ} (h : pays P n j = true) :
    1 ≤ probLow P j * (1+charge n) := by
  unfold pays at h
  rw [Nat.ble_eq] at h
  have he : (10000000000000000:ℝ)*100000000 + 1000000000000*(100000000+n) ≤
      (P (j+1):ℝ)*(100000000+n) := by exact_mod_cast h
  unfold probLow charge
  linarith

theorem price_good (h : Dimension f k) (v : Valid f P) {i n : ℕ} (hi : i ≤ 600)
    (hp : pays P n (costAt i) = true) : Bound f 1 (passage i) (charge n) := by
  apply base_upper h v (by unfold passage;positivity) (by unfold charge;positivity)
    (costAt i) (by unfold costAt;omega) _ (pays_spec hp)
  have he : (costAt i + 39) * 100 ≤ 615 * (i+50) := by unfold costAt;omega
  have hc : ((costAt i:ℝ)+39)*100 ≤ 615*((i:ℝ)+50) := by exact_mod_cast he
  unfold passage
  linarith

def sign (l : Bool) : ℝ := if l then -1 else 1

def Grid (f : Idl → ℝ) (l : Bool) (T : ℕ → ℕ) : Prop :=
  ∀ i ≤ 600, Bound f (sign l) (passage i) (charge (T i))

theorem start_grid (h : Dimension f k) : Grid f true (fun _ => 100000000) := by
  exact fun i _ => trivial_lower h (by unfold passage;positivity) (by norm_num [charge])

def advance (k i n m c : ℕ) :=
  Nat.ble 50 i && Nat.blt ((i+51)^k * (m+c)) ((i+50)^k * (n+c))

theorem jump {i n j q : ℕ} (hp : advance k i n j q = true) :
    ((passage i+1/50)/passage i)^k * (charge j + charge q) <
      charge n + charge q := by
  simp only [advance,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hp
  have he : ((i:ℝ)+51)^k * ((j:ℝ)+q) < ((i:ℝ)+50)^k * ((n:ℝ)+q) := by
    exact_mod_cast hp.2
  have hv : (passage i+1/50)/passage i = ((i:ℝ)+51)/((i:ℝ)+50) := by
    unfold passage
    field_simp
    ring
  rw [hv,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  unfold charge
  linarith

variable {C T : ℕ → ℕ} {l : Bool}

theorem climb (h : Dimension f k) (hc : Grid f (!l) C)
    {i : ℕ} (hi : i < 600)
    (hp : advance k i (T i) (T (i+1)) (C (i-50)) = true)
    (hh : Bound f (sign l) (passage (i+1)) (charge (T (i+1)))) :
    Bound f (sign l) (passage i) (charge (T i)) := by
  have hj := jump hp
  simp only [advance,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hp
  have he := hc (i-50) (by omega)
  rw [show passage (i+1) = passage i + 1/50 by unfold passage;push_cast;ring] at hh
  rw [show passage (i-50) = passage i - 1 by unfold passage;rw [Nat.cast_sub hp.1];push_cast;ring,
      show sign (!l) = -sign l by cases l <;> norm_num [sign]] at he
  exact via_step h (by cases l <;> norm_num [sign]) (by unfold passage;linarith [Nat.cast_nonneg (α:=ℝ) i])
    (by unfold charge;positivity) (by unfold charge;positivity) (by unfold charge;positivity)
    hh he hj


def plain (P : ℕ → ℕ) (l : Bool) (i n : ℕ) :=
  if l then Nat.ble 100000000 n else pays P n (costAt i)

def inspect (k : ℕ) (P : ℕ → ℕ) (l : Bool) (C T : ℕ → ℕ) (i : ℕ) :=
  plain P l i (T i) || advance k i (T i) (T (i+1)) (C (i-50))

def passageCheck (k : ℕ) (P : ℕ → ℕ) (l : Bool) (C T : ℕ → ℕ) : Bool :=
  (if l then pays P (T 600) 3651 else pays P (T 600) (costAt 600)) &&
    everyBelow (inspect k P l C T) 600

theorem next_grid (h : Dimension f k) (v : Valid f P)
    (hk : ((1:ℝ)/(13/15))^k < 27/20) (hc : Grid f (!l) C)
    (hp : passageCheck k P l C T = true) : Grid f l T := by
  rw [passageCheck,Bool.and_eq_true] at hp
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    cases l with
    | false => exact price_good h v le_rfl hp.1
    | true =>
      rw [show passage 600 = 13 by norm_num [passage]]
      exact top_lower h v (by unfold charge;positivity) (pays_spec hp.1) hk
  | of_succ i hi ih =>
    have he := everyBelow_spec hp.2 i hi
    rw [inspect,Bool.or_eq_true] at he
    rcases he with he | he
    · cases l with
      | false => exact price_good h v hi.le he
      | true =>
        simp only [plain,ite_true,Nat.ble_eq] at he
        refine trivial_lower h (by unfold passage;positivity) ?_
        unfold charge
        have hu : (100000000:ℝ) ≤ T i := by exact_mod_cast he
        linarith
    · exact climb h hc hi he ih

theorem Grid.result {d u : ℝ} (hg : Grid f l T) (h : Dimension f k)
    (i : ℕ) (hi : i ≤ 600) (hr : passage i ≤ d) (hu : charge (T i) ≤ u) :
    Bound f (sign l) d u := by
  filter_upwards [hg i hi,eventually_ge_atTop (2:ℝ)] with B hB hb M hm s hs y t hy ht a m
  exact (hB hm hs hy ((mul_le_mul_of_nonneg_right hr hm.le).trans ht) a m).enlarge hy
    ((h.regular hb M).sub hs) hu

end Sieve
end Irred30
end
end
