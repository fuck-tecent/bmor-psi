import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.LabelTransform

/-! A label vector is enumerated once, with multiplicity the product of
binomial coefficients. We store positive and negative parts separately.
The odd digits of the class count vector are the nonprincipal counts. -/
namespace Disc35.Label
open Grid Model

set_option maxHeartbeats 2000000 in
def wp (a b : Mark) :=
  let w := dot a.bits b.bits
  Nat.sub (Nat.mod w unit) (Nat.div w unit)
set_option maxHeartbeats 2000000 in
def wn (a b : Mark) :=
  let w := dot a.bits b.bits
  Nat.sub (Nat.div w unit) (Nat.mod w unit)

set_option maxHeartbeats 2000000 in
theorem parts (a b : Mark) :
    (wp a b:ℤ) - wn a b = (weight a.bits b.bits (coeff true):ℤ) -
      weight a.bits b.bits (coeff false) ∧ wp a b * wn a b = 0 := by
  obtain ⟨h,k⟩ := binomial_transform_correct a.bits b.bits
  change ((↑(dot a.bits b.bits % unit - dot a.bits b.bits / unit : ℕ):ℤ) -
    ↑(dot a.bits b.bits / unit - dot a.bits b.bits % unit : ℕ) = _) ∧
    (dot a.bits b.bits % unit - dot a.bits b.bits / unit) *
    (dot a.bits b.bits / unit - dot a.bits b.bits % unit) = 0
  rw [h,k,Nat.mul_eq_zero]
  omega

set_option maxHeartbeats 2000000 in
def score := weightedScore wp wn

set_option maxHeartbeats 2000000 in
def precision : ℕ := 1000000000000000000000000

set_option maxHeartbeats 2000000 in
def tax (p : List ℕ) (a b : Mark) :=
  let w := ways p false a b
  bif Nat.beq w 0 then 0 else
    let x := wn a b
    bif Nat.beq x 0 then 0 else
      Nat.add 1 (Nat.div (Nat.mul w (Nat.mul x (Nat.mul x precision))) (v a b))

set_option maxHeartbeats 2000000 in
def taxTotal (p : List ℕ) := pairs p (tax p)
set_option maxHeartbeats 2000000 in
noncomputable def exactTax := exactTaxWith wn
set_option maxHeartbeats 2000000 in
noncomputable def jTotal := totalWith wn

set_option maxHeartbeats 2000000 in
theorem v_pos (a b : Mark) : 0 < v a b := Nat.add_pos_left (by decide : 0 < 1199) _

set_option maxHeartbeats 2000000 in
theorem ceil_ok (n d : ℕ) (hd : 0 < d) :
    (n:ℝ) ≤ (↑(1+n/d:ℕ):ℝ)*d := by
  have h : n ≤ (1+n/d)*d := by
    have := Nat.mod_add_div n d
    rw [add_mul,one_mul,mul_comm (n/d)]
    have := Nat.mod_lt n hd
    omega
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
theorem tax_bound (p : List ℕ) (a b : Mark) :
    0 ≤ exactTax p a b ∧ exactTax p a b * precision ≤ tax p a b := by
  unfold exactTax exactTaxWith
  refine ⟨by positivity,?_⟩
  unfold tax
  dsimp only
  cases e : Nat.beq (ways p false a b) 0 with
  | true =>
    have := Nat.eq_of_beq_eq_true e
    simp [this]
  | false =>
    rw [Bool.cond_false]
    cases h : Nat.beq (wn a b) 0 with
    | true =>
      have := Nat.eq_of_beq_eq_true h
      simp [this]
    | false =>
      rw [Bool.cond_false,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast v_pos a b : (0:ℝ) < v a b)]
      have hh := ceil_ok (ways p false a b * (wn a b*(wn a b*precision))) _ (v_pos a b)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hh
      exact le_trans (le_of_eq (by ring)) hh

set_option maxHeartbeats 2000000 in
theorem accum_bound {α : Type} {f : α → ℝ} {g : α → ℕ} (l : List α)
    (h : ∀ i, 0 ≤ f i ∧ f i * precision ≤ g i) :
    0 ≤ listSum f l ∧ listSum f l * precision ≤ accum g l := by
  induction l with
  | nil => simp [accum]
  | cons a l ih =>
    rw [listSum_cons,show accum g (a::l) = g a + accum g l from rfl,Nat.cast_add,add_mul]
    exact ⟨add_nonneg (h a).1 ih.1,add_le_add (h a).2 ih.2⟩

set_option maxHeartbeats 2000000 in
theorem conditional_label_sum (p : List ℕ) :
    0 ≤ jTotal p ∧ jTotal p * precision ≤ taxTotal p := by
  exact accum_bound _ (fun a => accum_bound _ (tax_bound p a))

set_option maxHeartbeats 2000000 in
theorem parityDen_pos (p : List ℕ) : 0 < parityDen p :=
  Nat.mul_pos (by decide : 0 < 2) (pow_pos (by decide : 0 < (2:ℕ)) _)



set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
def wellFormed (r : Row) : Bool := r.2.all fun e =>
  firstPowers (entryCode r.1 e) == r.1 && lastPowers (entryCode r.1 e) == high e.1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem rows_ok : rows.all wellFormed = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
def entries (r : Row) : List Entry := r.2.map fun e => (entryCode r.1 e,e.2)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem row_eq (u v : ℕ) (s : Bool) (r : Row) (hr : wellFormed r = true) :
    listSum (monomial u v (coeff s)) (entries r) = mon u r.1 * rowValue v (coeff s) r := by
  simp only [wellFormed,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at hr
  unfold entries rowValue
  generalize r.2 = l at *
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h,k⟩ := hr e List.mem_cons_self
    rw [List.map_cons,listSum_cons,listSum_cons,ih (fun i hi => hr i (List.mem_cons_of_mem _ hi)),
      mul_add]
    simp only [monomial,h,k,hvec,coeff]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem weight_eq (s : Bool) (a b : Mark) :
    channel s a b = weight a.bits b.bits (coeff s) := by
  have hp : termList.Perm triples := by
    have h := List.perm_insertionSort (fun a b : Entry => a.1 ≤ b.1) triples
    rw [coefficients.1] at h
    exact h
  let f := monomial a.bits b.bits (coeff s)
  have he (l : List Entry) : listSum f l = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  have hx : channel s a b = listSum f triples := by
    change listSum f termList = _
    rw [he,he,(hp.map f).sum_eq]
  rw [hx]
  have hh := rows_ok
  unfold weight
  change listSum f (rows.flatMap entries) = _
  generalize rows = l at *
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hh
    rw [List.flatMap_cons,Pack.sum_append,listSum_cons,ih hh.2]
    exact congrArg (· + _) (row_eq _ _ _ _ hh.1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem wp_eq : wp = plus := by
  funext a b
  obtain ⟨h,k⟩ := binomial_transform_correct a.bits b.bits
  change dot a.bits b.bits % unit - dot a.bits b.bits / unit = _
  rw [plus,h,k,weight_eq,weight_eq]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem wn_eq : wn = minus := by
  funext a b
  obtain ⟨h,k⟩ := binomial_transform_correct a.bits b.bits
  change dot a.bits b.bits / unit - dot a.bits b.bits % unit = _
  rw [minus,h,k,weight_eq,weight_eq]

end Disc35.Label
