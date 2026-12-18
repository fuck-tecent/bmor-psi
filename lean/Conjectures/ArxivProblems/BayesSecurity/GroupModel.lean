import Conjectures.ArxivProblems.BayesSecurity.GroupOps

/- Adapted for Goldbach from Open Math Agents PR 167944 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

namespace BidGrouping

section
namespace FixedCoverage
open Arxiv.BayesGames ComplexityTheory
def priorAt (g : GameInput) (i : ℕ) := (g.2.2[i]?.getD (0, [])).1
def delta (g : GameInput) (j : ℕ) :=
  let pair := g.2.1[j]?.getD (0, 0)
  pair.2 - pair.1
lemma prior_eq (g : GameInput) (i : Fin g.numTypes) : priorAt g i = g.prior i := by
  simp only [priorAt, GameInput.prior, List.getElem?_eq_getElem i.isLt, Option.getD_some]; rfl
lemma delta_eq (g : GameInput) (j : Fin g.numTargets) :
    delta g j = (g.defenderPayoff j).2 - (g.defenderPayoff j).1 := by
  simp only [delta, GameInput.defenderPayoff, List.getElem?_eq_getElem j.isLt, Option.getD_some]; rfl
end FixedCoverage
namespace CapacityCost
open BitstringEncoding PolyTimeLib PolyTimeRatLib ComplexityTheory Computability
open FixedCoverage
theorem product_bound (xs : List ℕ) : xs.prod ≤ 2 ^ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    have hx := ofBitsLE_lt_two_pow (encodeNat x)
    rw [ofBitsLE_encodeNat] at hx
    have hmul := Nat.mul_le_mul hx.le ih
    rw [← Nat.pow_add] at hmul
    simp only [List.prod_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq]
    exact hmul.trans (Nat.pow_le_pow_right (by decide) (by omega))
theorem fold_prod (xs : List ℕ) (a : ℕ) : xs.foldl (· * ·) a = a * xs.prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_assoc]
theorem product_poly : IsPolyTime (fun xs : List ℕ => xs.prod) := by
  let step := fun p : (Bool × ℕ) × ℕ => p.1.2 * p.2
  have hs : IsPolyTime step := combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_mulNat
  have hfold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· * ·) 1) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 1) hs (Polynomial.X + 1) ?_
    intro a done rem
    simp only [step, fold_prod, one_mul, bitEncode_nat_eq, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    apply encodeNat_length_le_of_lt_two_pow
    have hd := product_bound done
    have lt : (bitEncode done).length < (bitEncode (a,done++rem)).length + 1 := by
      simp only [bitEncode_pair, bitEncode_append, List.length_append]
      omega
    exact hd.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt)
  have combined := isPolyTime_comp (isPolyTime_pair (α := List ℕ) (isPolyTime_const false)
    isPolyTime_id) hfold
  simpa only [fold_prod, one_mul, id_eq] using combined
def denList (xs : List ℚ) := (xs.map Rat.den).prod
theorem denList_poly : IsPolyTime denList := by
  refine isPolyTime_comp (f := fun xs : List ℚ => xs.map Rat.den) ?_ product_poly
  simpa only [id_eq] using isPolyTime_mapCtx (isPolyTime_id (α := List ℚ))
    (isPolyTime_comp (isPolyTime_snd (α := List ℚ) (β := ℚ)) isPolyTime_ratDen)
end CapacityCost
namespace BoundedMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
theorem fstP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp h isPolyTime_fst
theorem sndP {f : A → B × C} (h : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp h isPolyTime_snd
def get (d : B) (l : List B) (i : ℕ) := l[i]?.getD d
theorem getP (d : B) {f : A → List B} {g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => get d (f x) (g x)) :=
  combineP hf hg (isPolyTime_listGetD d)
theorem idsP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.range (f x).length) := isPolyTime_comp (g := fun l : List B => List.range l.length) hf isPolyTime_listIndices
theorem lenP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).length) := isPolyTime_comp hf isPolyTime_listLength
theorem eqP {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x = g x)) := combineP hf hg isPolyTime_eqNat
theorem andP {f g : A → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := combineP hf hg isPolyTime_and
theorem notP {f : A → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) := isPolyTime_comp hf isPolyTime_not
end BoundedMachine
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt BoundedMachine
variable {A : Type} [BitstringEncoding A]
section Semantics
variable {n : ℕ}
lemma range_map {α : Type} (h : ℕ → α) :
    (List.range n).map h = List.ofFn (fun i : Fin n => h i.val) := by
  apply List.ext_getElem <;> simp
end Semantics
end FlowMachine
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
variable {A : Type} [BitstringEncoding A]
section SearchClock
open Computability
variable {n : ℕ}
end SearchClock
end FlowMachine
namespace FlowMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib BoundedMachine
variable {A : Type} [BitstringEncoding A]
section Augmentation
variable {n : ℕ}
end Augmentation
end FlowMachine
namespace IntegerMachine
open FlowMachine BoundedMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib Computability
section Correctness
variable {n : ℕ}
end Correctness
end IntegerMachine
namespace RecoveryMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine FlowMachine IntegerMachine CapacityCost FixedCoverage
def posSum (xs : List ℤ) := (xs.map Int.toNat).sum
def negSum (xs : List ℤ) := (xs.map fun z => (-z).toNat).sum
lemma signed_sum (xs : List ℤ) : xs.sum = (posSum xs : ℤ) - (negSum xs : ℤ) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a + xs.sum = ((a.toNat + posSum xs : ℕ) : ℤ) - (((-a).toNat + negSum xs : ℕ) : ℤ)
    rw [ih]; omega
theorem intSum_poly : IsPolyTime (fun xs : List ℤ => xs.sum) := by
  have he : (fun xs : List ℤ => xs.sum) = fun xs => (posSum xs : ℤ) - (negSum xs : ℤ) := funext signed_sum
  rw [he]
  exact combineP (isPolyTime_comp (isPolyTime_map isPolyTime_intToNat) isPolyTime_listSum)
    (isPolyTime_comp (isPolyTime_map isPolyTime_intNegToNat) isPolyTime_listSum) isPolyTime_intFromPair
def scaled (d : ℕ) (q : ℚ) : ℤ := q.num * (d / q.den : ℕ)
lemma scaled_eq {d : ℕ} {q : ℚ} (h : q.den ∣ d) : (scaled d q : ℚ) = d * q := by
  have hd : ((d / q.den : ℕ) : ℚ) * q.den = d := by exact_mod_cast Nat.div_mul_cancel h
  have hn : (q.num : ℚ) = q * q.den := (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)
  simp only [scaled, Int.cast_mul, Int.cast_natCast]
  rw [hn,← hd]
  ring
theorem ratSum_poly : IsPolyTime (fun xs : List ℚ => xs.sum) := by
  have scale : IsPolyTime (fun p : List ℚ × ℚ => scaled (denList p.1) p.2) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst denList_poly)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_divNat) isPolyTime_natToInt) isPolyTime_mulInt
  have h := combineP (isPolyTime_comp (isPolyTime_mapCtx (isPolyTime_id (α := List ℚ)) scale) intSum_poly)
    denList_poly isPolyTime_divIntRat
  convert h using 1
  funext xs
  let d := denList xs
  have positive : 0 < d := by
    unfold d denList
    exact List.prod_pos (fun b hb => by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb; exact q.den_pos)
  symm
  apply (div_eq_iff (by exact_mod_cast positive.ne' : (d : ℚ) ≠ 0)).mpr
  change (((xs.map (scaled d)).sum : ℤ) : ℚ) = xs.sum * d
  rw [Int.cast_list_sum, List.map_map]
  calc
    _ = (xs.map (fun q => (d:ℚ) * q)).sum := by
      congr 1
      apply List.map_congr_left
      intro q hq
      apply scaled_eq
      exact List.dvd_prod (List.mem_map_of_mem hq : q.den ∈ xs.map Rat.den)
    _ = _ := by
      have sumlaw (ds : ℚ) (l : List ℚ) : (l.map (fun q => ds*q)).sum = l.sum * ds := by
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
      exact sumlaw _ _
section Machines
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
end Machines
section Serialization
variable {n m : ℕ}
end Serialization
end RecoveryMachine
end

-- PinBits
section
namespace PinWalk
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
def bits {A : Type} [BitstringEncoding A] (a : A) := (bitEncode a).length
def Height (q : ℚ) (n : ℕ) := q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n
theorem pair_bits {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    bits (a,b) = 2*bits a+1+bits b := by simp [bits,bitEncode_pair,length_delimit]
theorem height_mono {q n m} (h : Height q n) (hn : n ≤ m) : Height q m :=
  let p := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  ⟨h.1.trans p,h.2.trans p⟩
theorem nat_bound (n : ℕ) : n < 2^(bits n) := by
  simpa [bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat n)
theorem height_bits (q : ℚ) : Height q (bits q) := by
  have bq := pair_bits q.num q.den
  have bn := pair_bits q.num.toNat (-q.num).toNat
  change bits q=_ at bq
  change bits q.num=_ at bn
  have h (k : ℕ) (hk : bits k ≤ bits q) := (nat_bound k).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  refine ⟨?_,h _ (by omega)⟩
  rcases le_total 0 q.num with hp|hp
  · rw [show q.num.natAbs=q.num.toNat by omega]; apply h; omega
  · rw [show q.num.natAbs=(-q.num).toNat by omega]; apply h; omega
end PinWalk
end

-- PivotMachine
section
namespace PivotMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem eqN {f h : A → ℕ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := combineP hf hh isPolyTime_eqNat
theorem leP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x≤h x)) := combineP hf hh isPolyTime_leRat
theorem ltP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x<h x)) := by
  convert isPolyTime_comp (leP hh hf) isPolyTime_not using 1
  funext x; by_cases ht : h x ≤ f x <;> simp [ht,lt_of_not_ge,not_lt_of_ge]
theorem filterCtx {f : A → List B} {p : A × B → Bool} (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (f x).filter (fun r => p (x,r))) := by
  have h := isPolyTime_flatMapCtx hf (isPolyTime_ite hp (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
    (isPolyTime_const ([] : List B)))
  convert h using 1
  funext x
  generalize f x = rs
  induction rs with
  | nil => rfl
  | cons r rs ih => cases hh : p (x,r) <;> simp [hh,ih]
end PivotMachine
end

-- PinStepCost
section
namespace PinWalk
open BoundedMachine (fstP sndP)
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem allP {l : A → List B} {f : A × B → Bool} (hl : IsPolyTime l) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (l x).all fun b => f (x,b)) := by
  have h := PivotMachine.filterCtx hl (isPolyTime_comp hf isPolyTime_not)
  have w := PivotMachine.eqN (isPolyTime_comp h isPolyTime_listLength) (isPolyTime_const 0)
  convert w using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff]
theorem ratLeP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun a => decide (f a ≤ h a)) := combineP hf hh isPolyTime_leRat
theorem mulP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun a => f a * h a) := combineP hf hh isPolyTime_mulRat
end PinWalk
end

-- EncodedPadding
section
namespace BudgetPadding
open Arxiv.BayesGames BigOperators FixedCoverage
def payAt (g : GameInput) (i j : ℕ) :=
  (((g.2.2[i]?).getD (0,[])).2[j]?).getD (0,0)
theorem pay_eq (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) :
    payAt g i j = g.attackerPayoff i j := by
  simp only [payAt,GameInput.attackerPayoff,GameInput.attackerPayoffs,
    List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl
end BudgetPadding
end

-- ProfileCheck
section
namespace BudgetPadding
open Arxiv.BayesGames FixedCoverage
open ComplexityTheory PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP lenP andP eqP)
def each (n : ℕ) (f : ℕ → Bool) := (List.range n).all f
theorem each_iff (n : ℕ) (f : ℕ → Bool) : each n f=true ↔ ∀ j : Fin n, f j.val=true := by
  simp [each,List.all_eq_true,Fin.forall_iff]
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem left {f : A → B} (h : IsPolyTime f) {C : Type} [BitstringEncoding C] :
    IsPolyTime (fun x : A × C => f x.1) := isPolyTime_comp isPolyTime_fst h
theorem ratEqP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := combineP hf hh isPolyTime_eqRat
theorem eachP {n : A → ℕ} {f : A × ℕ → Bool} (hn : IsPolyTime (fun x => List.range (n x)))
    (hf : IsPolyTime f) : IsPolyTime (fun x => each (n x) fun i => f (x,i)) := PinWalk.allP hn hf
theorem targetIds {g : A → GameInput} (h : IsPolyTime g) :
    IsPolyTime (fun x => List.range (g x).numTargets) :=
  BoundedMachine.idsP (fstP (sndP h))
theorem typeIds {g : A → GameInput} (h : IsPolyTime g) :
    IsPolyTime (fun x => List.range (g x).numTypes) :=
  BoundedMachine.idsP (sndP (sndP h))
end BudgetPadding
end

-- Kintali.StableAllocation
section
open scoped BigOperators
namespace Kintali
/-- Ordinary records have two endpoints. Outside and vacancy records have one
endpoint and rank last there. Smaller ranks are preferred. -/
structure Market (Vertex Record : Type*) [DecidableEq Vertex] where
  ends : Record → Finset Vertex
  rank : Vertex → Record → ℕ
  degree : ∀ e, (ends e).card = 1 ∨ (ends e).card = 2
  rank_injective : ∀ v e f, v ∈ ends e → v ∈ ends f → rank v e = rank v f → e = f
  slack_last : ∀ e, (ends e).card = 1 → ∀ v ∈ ends e, ∀ f, v ∈ ends f →
    f ≠ e → rank v f < rank v e
namespace Market
variable {Vertex Record : Type*} [DecidableEq Vertex]
variable (M : Market Vertex Record)
/-- An incident endpoint accepts a bid when it holds some strictly worse record. -/
def Accepts (allocation : Record → ℚ) (v : Vertex) (e : Record) : Prop :=
  ∃ f, v ∈ M.ends f ∧ M.rank v e < M.rank v f ∧ 0 < allocation f
/-- Both endpoints of an ordinary record accept it. This also tests omitted bids. -/
def Blocks (allocation : Record → ℚ) (e : Record) : Prop :=
  (M.ends e).card = 2 ∧ ∀ v ∈ M.ends e, M.Accepts allocation v e
variable [Fintype Record]
/-- Stability on the retained ordinary bids. Slack records are always available. -/
structure StableOn (retained : Finset Record) (quota : Vertex → ℚ)
    (allocation : Record → ℚ) : Prop where
  nonneg : ∀ e, 0 ≤ allocation e
  balance : ∀ v, (∑ e, if v ∈ M.ends e then allocation e else 0) = quota v
  support : ∀ e, (M.ends e).card = 2 → 0 < allocation e → e ∈ retained
  stable : ∀ e ∈ retained, ¬M.Blocks allocation e
variable {M} {retained : Finset Record} {quota quotaX quotaY : Vertex → ℚ}
variable {x y : Record → ℚ}
omit [Fintype Record] in
theorem rejects_slack (M : Market Vertex Record) {e : Record}
    (he : (M.ends e).card = 1) {v : Vertex} (hv : v ∈ M.ends e) :
    ¬M.Accepts x v e := by
  rintro ⟨f, hfv, hbetter, _⟩
  exact (not_lt_of_ge (M.slack_last e he v hv f hfv (by rintro rfl; exact lt_irrefl _ hbetter)).le)
    hbetter
def Counted (M : Market Vertex Record) (x y : Record → ℚ) (v : Vertex)
    (e : Record) : Prop :=
  v ∈ M.ends e ∧
    ((y e < x e ∧ ¬M.Accepts y v e) ∨ (x e < y e ∧ ¬M.Accepts x v e))
noncomputable def rejectionWeight (M : Market Vertex Record)
    (x y : Record → ℚ) (v : Vertex) (e : Record) : ℚ := by
  classical
  exact if M.Counted x y v e then |x e - y e| else 0
omit [Fintype Record] in
theorem no_opposite_rejections (hx : ∀ e, 0 ≤ x e)
    (hy : ∀ e, 0 ≤ y e) {v : Vertex} {e f : Record}
    (he : v ∈ M.ends e) (hf : v ∈ M.ends f)
    (hxe : y e < x e) (hyf : x f < y f)
    (hre : ¬M.Accepts y v e) (hrf : ¬M.Accepts x v f) : False := by
  have hfe : M.rank v f ≤ M.rank v e :=
    le_of_not_gt (fun h => hre ⟨f, hf, h, (hx f).trans_lt hyf⟩)
  have hef : M.rank v e ≤ M.rank v f :=
    le_of_not_gt (fun h => hrf ⟨e, he, h, (hy e).trans_lt hxe⟩)
  have hef' := M.rank_injective v e f he hf (le_antisymm hef hfe)
  subst f
  exact lt_asymm hxe hyf
/-- Counted rejections have one sign. The imbalance between the two signs
is exactly the change in quota. -/
theorem vertex_rejection_bound
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) (v : Vertex) :
    2 * (∑ e, M.rejectionWeight x y v e) ≤
      (∑ e, if v ∈ M.ends e then |x e - y e| else 0) + |quotaX v - quotaY v| := by
  classical
  let pos (e : Record) := if v ∈ M.ends e then max (x e - y e) 0 else 0
  let neg (e : Record) := if v ∈ M.ends e then max (y e - x e) 0 else 0
  have hdiff (e : Record) : pos e - neg e =
      (if v ∈ M.ends e then x e else 0) - (if v ∈ M.ends e then y e else 0) := by
    by_cases hv : v ∈ M.ends e
    · by_cases h : y e ≤ x e
      · simp [pos, neg, hv, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      · have h' := le_of_not_ge h
        simp [pos, neg, hv, max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
    · simp [pos, neg, hv]
  have habs (e : Record) :
      pos e + neg e = if v ∈ M.ends e then |x e - y e| else 0 := by
    by_cases hv : v ∈ M.ends e
    · by_cases h : y e ≤ x e
      · simp [pos, neg, hv, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]
      · have h' := le_of_not_ge h
        simp [pos, neg, hv, max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h'),
          abs_of_nonpos (sub_nonpos.mpr h')]
    · simp [pos, neg, hv]
  have hbalance : (∑ e, pos e) - (∑ e, neg e) = quotaX v - quotaY v := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib, hx.balance, hy.balance]
  have habssum : (∑ e, if v ∈ M.ends e then |x e - y e| else 0) =
      (∑ e, pos e) + (∑ e, neg e) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [habs]
  by_cases hpositive : ∃ e, v ∈ M.ends e ∧ y e < x e ∧ ¬M.Accepts y v e
  · obtain ⟨f, hf, hxf, hrf⟩ := hpositive
    have hsum : (∑ e, M.rejectionWeight x y v e) ≤ ∑ e, pos e := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : M.Counted x y v e
      · rcases he.2 with ⟨h, _⟩ | ⟨h, hr⟩
        · simp [rejectionWeight, he, pos, he.1, abs_of_nonneg (sub_nonneg.mpr h.le),
            max_eq_left (sub_nonneg.mpr h.le)]
        · exact (no_opposite_rejections hx.nonneg hy.nonneg hf he.1 hxf h hrf hr).elim
      · simpa [rejectionWeight, he, pos] using
          (show 0 ≤ if v ∈ M.ends e then max (x e - y e) 0 else 0 from
            by split <;> simp)
    linarith [le_abs_self (quotaX v - quotaY v)]
  · have hsum : (∑ e, M.rejectionWeight x y v e) ≤ ∑ e, neg e := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : M.Counted x y v e
      · rcases he.2 with ⟨h, hr⟩ | ⟨h, _⟩
        · exact (hpositive ⟨e, he.1, h, hr⟩).elim
        · simp [rejectionWeight, he, neg, he.1, abs_of_nonpos (sub_nonpos.mpr h.le),
            max_eq_left (sub_nonneg.mpr h.le)]
      · simpa [rejectionWeight, he, neg] using
          (show 0 ≤ if v ∈ M.ends e then max (y e - x e) 0 else 0 from
            by split <;> simp)
    linarith [neg_le_abs (quotaX v - quotaY v)]
variable [Fintype Vertex]
theorem record_rejection_bound
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) (e : Record) :
    |x e - y e| ≤ ∑ v, M.rejectionWeight x y v e := by
  classical
  have hnonneg : ∀ v, 0 ≤ M.rejectionWeight x y v e := by
    intro v
    unfold rejectionWeight
    split <;> simp
  rcases lt_trichotomy (y e) (x e) with h | h | h
  · suffices hrej : ∃ v, v ∈ M.ends e ∧ ¬M.Accepts y v e by
      obtain ⟨v, hv, hr⟩ := hrej
      have hc : M.Counted x y v e := ⟨hv, Or.inl ⟨h, hr⟩⟩
      simpa [rejectionWeight, hc] using
        (Finset.single_le_sum (f := fun v => M.rejectionWeight x y v e)
          (fun v _ => hnonneg v) (Finset.mem_univ v))
    rcases M.degree e with hcard | hcard
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (M.ends e).card)
      exact ⟨v, hv, M.rejects_slack hcard hv⟩
    · by_contra hn
      push Not at hn
      exact hy.stable e (hx.support e hcard ((hy.nonneg e).trans_lt h)) ⟨hcard, hn⟩
  · simp [h, Finset.sum_nonneg (fun v _ => hnonneg v)]
  · suffices hrej : ∃ v, v ∈ M.ends e ∧ ¬M.Accepts x v e by
      obtain ⟨v, hv, hr⟩ := hrej
      have hc : M.Counted x y v e := ⟨hv, Or.inr ⟨h, hr⟩⟩
      simpa [rejectionWeight, hc] using
        (Finset.single_le_sum (f := fun v => M.rejectionWeight x y v e)
          (fun v _ => hnonneg v) (Finset.mem_univ v))
    rcases M.degree e with hcard | hcard
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (M.ends e).card)
      exact ⟨v, hv, M.rejects_slack hcard hv⟩
    · by_contra hn
      push Not at hn
      exact hx.stable e (hy.support e hcard ((hx.nonneg e).trans_lt h)) ⟨hcard, hn⟩
/-- The total variation in outside and vacancy records is bounded by the
total variation of the quotas, even when the quotas differ. -/
theorem slack_variation_le
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) :
    (∑ e, if (M.ends e).card = 1 then |x e - y e| else 0) ≤
      ∑ v, |quotaX v - quotaY v| := by
  classical
  have hlower : (∑ f, |x f - y f|) ≤ ∑ f, ∑ v, M.rejectionWeight x y v f :=
    Finset.sum_le_sum (fun f _ => record_rejection_bound hx hy f)
  have hcount (f : Record) :
      (∑ v, if v ∈ M.ends f then |x f - y f| else 0) =
        ((M.ends f).card : ℚ) * |x f - y f| := by
    rw [← Finset.sum_filter]
    simp
  have hupper : 2 * (∑ f, ∑ v, M.rejectionWeight x y v f) ≤
      (∑ f, ((M.ends f).card : ℚ) * |x f - y f|) + ∑ v, |quotaX v - quotaY v| := by
    calc
      _ = 2 * (∑ v, ∑ f, M.rejectionWeight x y v f) := by rw [Finset.sum_comm]
      _ ≤ ∑ v, ((∑ f, if v ∈ M.ends f then |x f - y f| else 0) +
          |quotaX v - quotaY v|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun v _ => vertex_rejection_bound hx hy v)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        refine congrArg (· + _) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun f _ => hcount f)
  have hsplit (f : Record) : (if (M.ends f).card = 1 then |x f - y f| else 0) =
      2 * |x f - y f| - ((M.ends f).card : ℚ) * |x f - y f| := by
    rcases M.degree f with h | h
    · simp [h]
      linarith
    · simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith
theorem signed_balance (hx : M.StableOn retained quota x) (side : Vertex → ℚ) :
    (∑ v, side v * quota v) = ∑ e, (∑ v ∈ M.ends e, side v) * x e := by
  calc
    _ = ∑ v, ∑ e, if v ∈ M.ends e then side v * x e else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← hx.balance v, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul, ← Finset.sum_filter]
      simp
/-- Orient each ordinary bid between opposite signs. When quotas change
in the direction of the signs, every slack moves in its endpoint's direction.
The market application uses sign −1 for buyers and +1 for sites. -/
theorem signed_slack_change
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y)
    (side : Vertex → ℚ) (hside : ∀ v, side v = 1 ∨ side v = -1)
    (hcancel : ∀ f, (M.ends f).card = 2 → (∑ v ∈ M.ends f, side v) = 0)
    (hquota : ∀ v, |quotaX v - quotaY v| = side v * (quotaX v - quotaY v))
    {e : Record} {v : Vertex} (he : M.ends e = {v}) :
    |x e - y e| = side v * (x e - y e) := by
  classical
  let signed (f : Record) := (∑ u ∈ M.ends f, side u) * (x f - y f)
  let gap (f : Record) := (if (M.ends f).card = 1 then |x f - y f| else 0) - signed f
  have haccount : (∑ u, |quotaX u - quotaY u|) = ∑ f, signed f := by
    simp_rw [hquota, mul_sub]
    rw [Finset.sum_sub_distrib, signed_balance hx, signed_balance hy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    exact (mul_sub _ _ _).symm
  have hnonneg (f : Record) : 0 ≤ gap f := by
    rcases M.degree f with h | h
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
      rcases hside u with hs | hs
      · simpa [gap, signed, h, hu, hs, sub_nonneg] using le_abs_self (x f - y f)
      · simpa [gap, signed, h, hu, hs, sub_nonneg] using neg_le_abs (x f - y f)
    · simp [gap, signed, h, hcancel f h]
  have htotal : (∑ f, gap f) ≤ 0 := by
    dsimp only [gap]
    rw [Finset.sum_sub_distrib, ← haccount]
    exact sub_nonpos.mpr (slack_variation_le hx hy)
  have hgap : gap e = 0 := le_antisymm
    ((Finset.single_le_sum (fun f _ => hnonneg f) (Finset.mem_univ e)).trans htotal) (hnonneg e)
  apply sub_eq_zero.mp
  simpa [gap, signed, he] using hgap
end Market
end Kintali
end

-- Kintali.ContactComparison
section
open scoped BigOperators
namespace Kintali
namespace Market
variable {Vertex Record Site : Type*}
variable [DecidableEq Vertex] [Fintype Record] [Fintype Vertex]
variable {M : Market Vertex Record}
/-- At variable pressure, buyer masses stay fixed and site quotas increase
linearly with pressure. Kintali uses rate `1 / dⱼ` at site `j`. -/
def pressureQuota (isSite : Vertex → Bool) (rate mass : Vertex → ℚ)
    (pressure : ℚ) (v : Vertex) : ℚ :=
  if isSite v then rate v * pressure else mass v
/-- Each site's private buyers have combined mass σ. Coverage equals
the sum of their outside balances divided by σ. -/
def coverage (outside : Site → Finset Record) (σ : ℚ)
    (allocation : Record → ℚ) (j : Site) : ℚ :=
  (∑ e ∈ outside j, allocation e) / σ
/-- Give sites sign +1 and buyers sign −1. A zero sum on a two-ended
record says that it is an ordinary buyer–site bid. -/
def side (isSite : Vertex → Bool) (v : Vertex) : ℚ :=
  if isSite v then 1 else -1
/-- Increasing all site quotas can only decrease each buyer's outside
balance. Apply this to the private buyers to compare coverage. -/
theorem coverage_antitone
    {retained : Finset Record} {x y : Record → ℚ} {low high σ : ℚ}
    {isSite : Vertex → Bool} {rate mass : Vertex → ℚ}
    {outside : Site → Finset Record}
    (hBipartite : ∀ e, (M.ends e).card = 2 → (∑ v ∈ M.ends e, side isSite v) = 0)
    (hRate : ∀ v, 0 ≤ rate v) (hPressure : low ≤ high) (hσ : 0 < σ)
    (hOutside : ∀ j e, e ∈ outside j → ∃ v, isSite v = false ∧ M.ends e = {v})
    (hx : M.StableOn retained (pressureQuota isSite rate mass high) x)
    (hy : M.StableOn retained (pressureQuota isSite rate mass low) y) :
    coverage outside σ x ≤ coverage outside σ y := by
  have hSide (v : Vertex) : side isSite v = 1 ∨ side isSite v = -1 := by
    cases h : isSite v <;> simp [side, h]
  have hQuota (v : Vertex) :
      |pressureQuota isSite rate mass high v - pressureQuota isSite rate mass low v| =
        side isSite v * (pressureQuota isSite rate mass high v -
          pressureQuota isSite rate mass low v) := by
    cases h : isSite v
    · simp [pressureQuota, side, h]
    · have hm := mul_le_mul_of_nonneg_left hPressure (hRate v)
      simp [pressureQuota, side, h, abs_of_nonneg (sub_nonneg.mpr hm)]
  intro j
  apply div_le_div_of_nonneg_right _ hσ.le
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨v, hv, hvend⟩ := hOutside j e he
  have hSlack := signed_slack_change hx hy (side isSite) hSide hBipartite hQuota hvend
  simp [side, hv] at hSlack
  linarith [le_abs_self (x e - y e)]
/-- The equal-budget slice of a coordinatewise chain contains only
one coverage vector. -/
theorem eq_of_le_of_sum_eq [Fintype Site] {x y : Site → ℚ}
    (hle : x ≤ y) (hsum : (∑ j, x j) = ∑ j, y j) : x = y := by
  funext j
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum j (Finset.mem_univ j)
variable [DecidableEq Record]
omit [DecidableEq Record] [Fintype Record] [Fintype Vertex] in
/-- Two positive holdings rejected by the same endpoint have the same worst rank. -/
theorem rejected_positive_unique {x : Record → ℚ} {v : Vertex} {e f : Record}
    (he : v ∈ M.ends e) (hf : v ∈ M.ends f) (hxe : 0 < x e) (hxf : 0 < x f)
    (hre : ¬M.Accepts x v e) (hrf : ¬M.Accepts x v f) : e = f := by
  apply M.rank_injective v e f he hf
  exact le_antisymm (le_of_not_gt (fun h => hrf ⟨e, he, h, hxe⟩))
    (le_of_not_gt (fun h => hre ⟨f, hf, h, hxf⟩))
omit [DecidableEq Record] [Fintype Vertex] in
/-- Any collection of positive ordinary holdings in a stable allocation has
size at most its number of buyers plus sites. Charge a holding to the
buyer if the buyer refuses more, and to the site otherwise. Stability
ensures that the charged endpoint refuses more. -/
theorem positive_support_card_le
    {retained : Finset Record} {quota : Vertex → ℚ} {x : Record → ℚ}
    (hx : M.StableOn retained quota x) (holdings : Finset Record) (buyer site : Record → Vertex)
    (hPos : ∀ e ∈ holdings, 0 < x e)
    (hEnds : ∀ e ∈ holdings, M.ends e = {buyer e, site e})
    (hOrdinary : ∀ e ∈ holdings, (M.ends e).card = 2) :
    holdings.card ≤ (holdings.image buyer).card + (holdings.image site).card := by
  classical
  let buyerAccepts (e : Record) := M.Accepts x (buyer e) e
  let byBuyer := holdings.filter (fun e => ¬buyerAccepts e)
  let bySite := holdings.filter buyerAccepts
  have hBuyerInj : Set.InjOn buyer byBuyer := by
    intro e he f hf hSame
    obtain ⟨he', hre⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', hrf⟩ := Finset.mem_filter.mp hf
    apply rejected_positive_unique (M := M) (v := buyer e) (x := x)
    · simp [hEnds e he']
    · simp [hSame, hEnds f hf']
    · exact hPos e he'
    · exact hPos f hf'
    · exact hre
    · simpa [buyerAccepts, hSame] using hrf
  have hSiteReject {e : Record} (he : e ∈ holdings) (hAccepts : buyerAccepts e) :
      ¬M.Accepts x (site e) e := by
    intro hSite
    apply hx.stable e (hx.support e (hOrdinary e he) (hPos e he))
    refine ⟨hOrdinary e he, ?_⟩
    intro v hv
    rw [hEnds e he, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hAccepts
    · exact hSite
  have hSiteInj : Set.InjOn site bySite := by
    intro e he f hf hSame
    obtain ⟨he', hae⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', haf⟩ := Finset.mem_filter.mp hf
    apply rejected_positive_unique (M := M) (v := site e) (x := x)
    · simp [hEnds e he']
    · simp [hSame, hEnds f hf']
    · exact hPos e he'
    · exact hPos f hf'
    · exact hSiteReject he' hae
    · simpa [hSame] using hSiteReject hf' haf
  have hBuyerCount : byBuyer.card ≤ (holdings.image buyer).card := by
    rw [← Finset.card_image_of_injOn hBuyerInj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hSiteCount : bySite.card ≤ (holdings.image site).card := by
    rw [← Finset.card_image_of_injOn hSiteInj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  calc
    holdings.card = bySite.card + byBuyer.card :=
      (Finset.card_filter_add_card_filter_not buyerAccepts).symm
    _ ≤ _ := by omega
/-- Lemma 6. The union retains the full contact allocation's positive
ordinary holdings. If none of the new witness bids blocks, both
contact allocations are stable on the union at their respective pressures.
Comparison on that single market makes their equal-budget coverages
identical. A difference in coverage therefore identifies a witness bid
omitted by the trial and blocking its allocation. -/
theorem contact_eq_or_omitted_blocker [Fintype Site]
    {restricted full witness : Finset Record} {trial target : Record → ℚ}
    {tTrial tFull σ : ℚ} {isSite : Vertex → Bool} {rate mass : Vertex → ℚ}
    {outside : Site → Finset Record}
    (hBipartite : ∀ e, (M.ends e).card = 2 → (∑ v ∈ M.ends e, side isSite v) = 0)
    (hRate : ∀ v, 0 ≤ rate v) (hσ : 0 < σ)
    (hOutside : ∀ j e, e ∈ outside j → ∃ v, isSite v = false ∧ M.ends e = {v})
    (hTrial : M.StableOn restricted (pressureQuota isSite rate mass tTrial) trial)
    (hFull : M.StableOn full (pressureQuota isSite rate mass tFull) target)
    (hSubset : restricted ⊆ full) (hWitness : witness ⊆ full)
    (hSupport : ∀ e, (M.ends e).card = 2 → 0 < target e → e ∈ restricted ∪ witness)
    (hBudget : (∑ j, coverage outside σ trial j) = ∑ j, coverage outside σ target j) :
    coverage outside σ trial = coverage outside σ target ∨
      ∃ e ∈ witness, e ∉ restricted ∧ M.Blocks trial e := by
  classical
  by_cases hBlocker : ∃ e ∈ witness, e ∉ restricted ∧ M.Blocks trial e
  · exact Or.inr hBlocker
  apply Or.inl
  have hTrialUnion : M.StableOn (restricted ∪ witness)
      (pressureQuota isSite rate mass tTrial) trial := by
    refine ⟨hTrial.nonneg, hTrial.balance, ?_, ?_⟩
    · intro e he hp
      exact Finset.mem_union_left _ (hTrial.support e he hp)
    · intro e he
      by_cases hr : e ∈ restricted
      · exact hTrial.stable e hr
      · have hw := (Finset.mem_union.mp he).resolve_left hr
        exact fun hb => hBlocker ⟨e, hw, hr, hb⟩
  have hFullUnion : M.StableOn (restricted ∪ witness)
      (pressureQuota isSite rate mass tFull) target :=
    ⟨hFull.nonneg, hFull.balance, hSupport,
      fun e he => hFull.stable e
        ((Finset.mem_union.mp he).elim (fun hr => hSubset hr) (fun hw => hWitness hw))⟩
  rcases le_total tTrial tFull with h | h
  · exact (eq_of_le_of_sum_eq
      (coverage_antitone hBipartite hRate h hσ hOutside hFullUnion hTrialUnion) hBudget.symm).symm
  · exact eq_of_le_of_sum_eq
      (coverage_antitone hBipartite hRate h hσ hOutside hTrialUnion hFullUnion) hBudget
end Market
end Kintali
end

-- Kintali.QuotaSweep.Choices
section
open scoped BigOperators
namespace Kintali.QuotaSweep
abbrev Vertex (B S : Type*) := B ⊕ S
abbrev Record (B S E : Type*) := E ⊕ (B ⊕ S)
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
abbrev bid (e : E) : Record B S E := .inl e
abbrev outside (b : B) : Record B S E := .inr (.inl b)
abbrev vacancy (s : S) : Record B S E := .inr (.inr s)
/-- The ordinal market together with its buyer and site indices. Its record
list can contain precisely the grouped private bids retained in the book. -/
structure Book (B S E : Type*) [DecidableEq B] [DecidableEq S] [DecidableEq E] where
  market : Market (Vertex B S) (Record B S E)
  buyer : E → B
  site : E → S
  ends_bid : ∀ e, market.ends (bid e) = {.inl (buyer e), .inr (site e)}
  ends_outside : ∀ b, market.ends (outside b) = {.inl b}
  ends_vacancy : ∀ s, market.ends (vacancy s) = {.inr s}
  records : List (Record B S E)
  complete : ∀ e, e ∈ records
  retained : Finset E
namespace Book
variable (K : Book B S E)
/-- The ordinary bids admitted by this restriction. -/
def retainedRecords : Finset (Record B S E) :=
  K.retained.map ⟨bid, Sum.inl_injective⟩
@[simp] theorem mem_retainedRecords {e : E} :
    bid e ∈ K.retainedRecords ↔ e ∈ K.retained := by
  simp [retainedRecords]
@[simp] theorem buyer_mem_bid (b : B) (e : E) :
    Sum.inl b ∈ K.market.ends (bid e) ↔ b = K.buyer e := by simp [K.ends_bid]
@[simp] theorem site_mem_bid (s : S) (e : E) :
    Sum.inr s ∈ K.market.ends (bid e) ↔ s = K.site e := by simp [K.ends_bid]
@[simp] theorem bid_degree (e : E) : (K.market.ends (bid e)).card = 2 := by
  simp [K.ends_bid]
/-- Executable strict acceptance test, including an outside balance. -/
def accepts (x : Record B S E → ℚ) (v : Vertex B S) (e : Record B S E) : Bool :=
  K.records.any fun f => decide (v ∈ K.market.ends f ∧ K.market.rank v e < K.market.rank v f ∧
    0 < x f)
@[simp] theorem accepts_iff {x : Record B S E → ℚ} {v : Vertex B S} {e : Record B S E} :
    K.accepts x v e = true ↔ K.market.Accepts x v e := by
  simp [accepts, Market.Accepts, K.complete]
def holdings (x : Record B S E → ℚ) (b : B) : List (Record B S E) :=
  K.records.filter fun e => decide (.inl b ∈ K.market.ends e ∧ 0 < x e)
@[simp] theorem mem_holdings {x : Record B S E → ℚ} {b : B} {e : Record B S E} :
    e ∈ K.holdings x b ↔ Sum.inl b ∈ K.market.ends e ∧ 0 < x e := by
  simp [holdings, K.complete]
/-- A buyer releases its worst positive record. The fallback covers a buyer
of mass zero, which the short paper removes before running the sweep. -/
def worst (x : Record B S E → ℚ) (b : B) : Record B S E :=
  ((K.holdings x b).argmax (K.market.rank (.inl b))).getD (outside b)
def offers (x : Record B S E → ℚ) (s : S) : List (Record B S E) :=
  K.records.filter fun r => match r with
    | .inl e => decide (e ∈ K.retained ∧ K.site e = s) && K.accepts x (.inl (K.buyer e)) (bid e)
    | .inr _ => false
@[simp] theorem bid_mem_offers {x : Record B S E → ℚ} {s : S} {e : E} :
    bid e ∈ K.offers x s ↔ e ∈ K.retained ∧ K.site e = s ∧
      K.market.Accepts x (.inl (K.buyer e)) (bid e) := by
  simp [offers, K.complete, and_assoc]
@[simp] theorem slack_not_mem_offers (x : Record B S E → ℚ) (s : S) (v : Vertex B S) :
    Sum.inr v ∉ K.offers x s := by simp [offers]
/-- A site increases its best buyer-accepted ordinary bid, or its vacancy. -/
def proposal (x : Record B S E → ℚ) (s : S) : Record B S E :=
  ((K.offers x s).argmin (K.market.rank (.inr s))).getD (vacancy s)
theorem worst_mem {x : Record B S E → ℚ} {b : B} {e : Record B S E}
    (he : e ∈ K.holdings x b) : K.worst x b ∈ K.holdings x b := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [List.argmax_eq_none.mp h] at he
  | some f => exact List.argmax_mem (m := f) (Option.mem_def.mpr h)
theorem worst_rank {x : Record B S E → ℚ} {b : B} {e : Record B S E}
    (he : e ∈ K.holdings x b) :
    K.market.rank (.inl b) e ≤ K.market.rank (.inl b) (K.worst x b) := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [List.argmax_eq_none.mp h] at he
  | some f => exact List.le_of_mem_argmax he (Option.mem_def.mpr h)
theorem worst_incident (x : Record B S E → ℚ) (b : B) :
    Sum.inl b ∈ K.market.ends (K.worst x b) := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [K.ends_outside]
  | some f => exact (K.mem_holdings.mp (List.argmax_mem (Option.mem_def.mpr h))).1
theorem rejects_worst (x : Record B S E → ℚ) (b : B) :
    ¬K.market.Accepts x (.inl b) (K.worst x b) := by
  rintro ⟨e, hinc, hlt, hpos⟩
  exact (K.worst_rank (K.mem_holdings.mpr ⟨hinc, hpos⟩)).not_gt hlt
theorem proposal_cases (x : Record B S E → ℚ) (s : S) :
    K.proposal x s ∈ K.offers x s ∨ K.proposal x s = vacancy s := by
  unfold proposal
  cases h : (K.offers x s).argmin (K.market.rank (.inr s)) with
  | none => exact Or.inr rfl
  | some f => exact Or.inl (List.argmin_mem (Option.mem_def.mpr h))
theorem proposal_rank {x : Record B S E → ℚ} {s : S} {e : Record B S E}
    (he : e ∈ K.offers x s) :
    K.market.rank (.inr s) (K.proposal x s) ≤ K.market.rank (.inr s) e := by
  unfold proposal
  cases h : (K.offers x s).argmin (K.market.rank (.inr s)) with
  | none => simp [List.argmin_eq_none.mp h] at he
  | some f => exact List.le_of_mem_argmin he (Option.mem_def.mpr h)
theorem proposal_bid {x : Record B S E → ℚ} {s : S} {e : E}
    (h : K.proposal x s = bid e) :
    e ∈ K.retained ∧ K.site e = s ∧ K.market.Accepts x (.inl (K.buyer e)) (bid e) := by
  rcases K.proposal_cases x s with hoff | hvac
  · apply K.bid_mem_offers.mp
    simpa [h] using hoff
  · simp [h] at hvac
theorem proposal_incident (x : Record B S E → ℚ) (s : S) :
    Sum.inr s ∈ K.market.ends (K.proposal x s) := by
  rcases K.proposal_cases x s with hoff | hvac
  · cases h : K.proposal x s with
    | inl e =>
      have he := K.proposal_bid h
      exact (K.site_mem_bid s e).mpr he.2.1.symm
    | inr v => exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
  · simp [hvac, K.ends_vacancy]
end Book
end Kintali.QuotaSweep
end

-- Kintali.QuotaSweep.Routing
section
open scoped BigOperators
open Function
namespace Kintali.QuotaSweep.Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Extend the routing function by an absorbing terminal. -/
def advance (next : V → Option V) (u : Option V) : Option V := u.bind next
/-- A bounded decidable test for a positive return time. -/
def cyclic (next : V → Option V) (u : V) : Bool :=
  decide (∃ n : Fin (Fintype.card (Option V)),
    (advance next)^[n.val + 1] (some u) = some u)
theorem cyclic_iff {next : V → Option V} {u : V} :
    cyclic next u = true ↔ some u ∈ periodicPts (advance next) := by
  simp only [cyclic, decide_eq_true_eq]
  constructor
  · rintro ⟨n, h⟩
    exact mk_mem_periodicPts (Nat.succ_pos _) h
  · intro h
    let p := minimalPeriod (advance next) (some u)
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts h
    have hb : p ≤ Fintype.card (Option V) := minimalPeriod_le_card
    refine ⟨⟨p - 1, by omega⟩, ?_⟩
    change (advance next)^[p - 1 + 1] (some u) = some u
    rw [Nat.sub_add_cancel hp]
    exact isPeriodicPt_minimalPeriod _ _
/-- After at most the number of vertices, any orbit is periodic, including
an orbit absorbed at the terminal. -/
theorem periodic_after_card {W : Type*} [Fintype W] (f : W → W) (a : W) :
    f^[Fintype.card W] a ∈ periodicPts f := by
  let N := Fintype.card W
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => f^[k.val] a) (by simp [N])
  have pair {i j : Fin (N + 1)} (hlt : i < j) (hij : f^[i.val] a = f^[j.val] a) :
      f^[N] a ∈ periodicPts f := by
    have hp : IsPeriodicPt f (j.val - i.val) (f^[i.val] a) := by
      change f^[j.val - i.val] (f^[i.val] a) = f^[i.val] a
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hij]
    have hi : i.val ≤ N := by omega
    rw [← Nat.sub_add_cancel hi, iterate_add_apply]
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) (hp.apply_iterate _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact pair h heq
  · exact pair h heq.symm
def incoming (next : V → Option V) (q : V → ℚ) (v : V) : ℚ :=
  ∑ u, if next u = some v then q u else 0
/-- The rate arriving after exactly `k` arcs. This formula visits each
initial vertex once for the requested destination. -/
def arrival (next : V → Option V) (inject : V → ℚ) (k : ℕ) (v : V) : ℚ :=
  ∑ u, if (advance next)^[k] (some u) = some v then inject u else 0
@[simp] theorem arrival_zero (next : V → Option V) (inject : V → ℚ) (v : V) :
    arrival next inject 0 v = inject v := by simp [arrival]
theorem incoming_arrival (next : V → Option V) (inject : V → ℚ) (k : ℕ) (v : V) :
    incoming next (arrival next inject k) v = arrival next inject (k + 1) v := by
  unfold incoming arrival
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [iterate_succ_apply']
  cases h : (advance next)^[k] (some a) with
  | none => simp [advance]
  | some b =>
    rw [Finset.sum_eq_single b]
    · by_cases hn : next b = some v <;> simp [advance, hn]
    · intro z _ hzb
      simp [Ne.symm hzb]
    · simp
/-- Total outgoing rates along the paths from each injection, evaluated
for at most the number of vertices including the terminal. -/
def pathRate (next : V → Option V) (inject : V → ℚ) (v : V) : ℚ :=
  ∑ k ∈ Finset.range (Fintype.card (Option V)), arrival next inject k v
theorem path_nonneg {next : V → Option V} {inject : V → ℚ} (h : ∀ u, 0 ≤ inject u) (v : V) :
    0 ≤ pathRate next inject v := by
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg fun u _ => by split <;> simp_all
theorem path_conservation {next : V → Option V} (h : ∀ v, cyclic next v ≠ true)
    (inject : V → ℚ) (v : V) :
    pathRate next inject v = inject v + incoming next (pathRate next inject) v := by
  let N := Fintype.card (Option V)
  have hfinal (a : V) : (advance next)^[N] (some a) ≠ some v := by
    intro heq
    exact h v (cyclic_iff.mpr (heq ▸ periodic_after_card (advance next) (some a)))
  have hz : arrival next inject N v = 0 := by simp [arrival, hfinal]
  have hin : incoming next (pathRate next inject) v =
      ∑ k ∈ Finset.range N, arrival next inject (k + 1) v := by
    unfold incoming pathRate
    simp_rw [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => incoming_arrival next inject k v
  rw [hin, add_comm, ← arrival_zero next inject v]
  change (∑ k ∈ Finset.range N, arrival next inject k v) = _
  rw [← Finset.sum_range_succ' (fun k => arrival next inject k v), Finset.sum_range_succ, hz, add_zero]
end Kintali.QuotaSweep.Routing
end

-- Kintali.QuotaSweep.Cycle
section
open scoped BigOperators
open Function
namespace Kintali.QuotaSweep.Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Bounded orbit membership. A periodic seed visits every member of its
cycle within the number of graph vertices, including the terminal. -/
def onCycle (next : V → Option V) (seed v : V) : Bool :=
  decide (∃ k : Fin (Fintype.card (Option V)), (advance next)^[k.val] (some seed) = some v)
theorem onCycle_iff {next : V → Option V} {seed v : V} (hs : cyclic next seed = true) :
    onCycle next seed v = true ↔ ∃ k : ℕ, (advance next)^[k] (some seed) = some v := by
  simp only [onCycle, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, hi⟩
  · rintro ⟨i, hi⟩
    let p := minimalPeriod (advance next) (some seed)
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts (cyclic_iff.mp hs)
    refine ⟨⟨i % p, (Nat.mod_lt _ hp).trans_le minimalPeriod_le_card⟩, ?_⟩
    exact iterate_mod_minimalPeriod_eq.trans hi
def around (next : V → Option V) (seed v : V) : ℚ := if onCycle next seed v then 1 else 0
theorem around_seed {next : V → Option V} {seed : V} (hs : cyclic next seed = true) :
    around next seed seed = 1 := by
  simp [around, (onCycle_iff hs).mpr ⟨0, rfl⟩]
theorem around_conservation {next : V → Option V} {seed : V} (hs : cyclic next seed = true)
    (v : V) : incoming next (around next seed) v = around next seed v := by
  let f := advance next
  obtain ⟨n, hn, hp⟩ := mem_periodicPts.mp (cyclic_iff.mp hs)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hperiod {u : V} (hu : onCycle next seed u = true) : some u ∈ periodicPts f := by
    obtain ⟨k, hk⟩ := (onCycle_iff hs).mp hu
    exact hk ▸ mk_mem_periodicPts hn (hp.apply_iterate k)
  by_cases hv : onCycle next seed v = true
  · obtain ⟨k, hk⟩ := (onCycle_iff hs).mp hv
    have hreach : f^[k+p+1] (some seed) = some v := by
      rw [Nat.add_assoc, iterate_add_apply, hp.eq]
      exact hk
    rw [iterate_succ_apply'] at hreach
    cases hu : f^[k+p] (some seed) with
    | none => rw [hu] at hreach; cases hreach
    | some u =>
      rw [hu] at hreach
      have hnext : next u = some v := hreach
      have hm := (onCycle_iff hs).mpr ⟨k+p, hu⟩
      unfold incoming
      rw [Finset.sum_eq_single u]
      · simp [hnext, around, hm, hv]
      · intro z _ hzu
        by_cases hz : onCycle next seed z = true
        · have hno : next z ≠ some v := fun he =>
            hzu (Option.some.inj ((bijOn_periodicPts f).injOn (hperiod hz) (hperiod hm)
              (he.trans hnext.symm)))
          simp [hno]
        · simp [around, hz]
      · simp
  · unfold incoming
    rw [Finset.sum_eq_zero]
    · simp [around, hv]
    · intro u _
      by_cases hu : onCycle next seed u = true
      · obtain ⟨k,hk⟩ := (onCycle_iff hs).mp hu
        have hno : next u ≠ some v := by
          intro he
          apply hv ((onCycle_iff hs).mpr ⟨k+1, ?_⟩)
          rw [iterate_succ_apply', hk]
          exact he
        simp [hno]
      · simp [around, hu]
end Kintali.QuotaSweep.Routing
end

-- Kintali.QuotaSweep.Preservation
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
theorem incident_buyers_eq {b c : B} {e : Record B S E}
    (hb : Sum.inl b ∈ K.market.ends e) (hc : Sum.inl c ∈ K.market.ends e) : b = c := by
  rcases e with e | b' | s
  · exact (K.buyer_mem_bid b e).mp hb |>.trans ((K.buyer_mem_bid c e).mp hc).symm
  · change Sum.inl b ∈ K.market.ends (outside b') at hb
    change Sum.inl c ∈ K.market.ends (outside b') at hc
    simp [K.ends_outside] at hb hc
    exact hb.trans hc.symm
  · change Sum.inl b ∈ K.market.ends (vacancy s) at hb
    simp [K.ends_vacancy] at hb
theorem incident_sites_eq {s t : S} {e : Record B S E}
    (hs : Sum.inr s ∈ K.market.ends e) (ht : Sum.inr t ∈ K.market.ends e) : s = t := by
  rcases e with e | b | s'
  · exact ((K.site_mem_bid s e).mp hs).trans ((K.site_mem_bid t e).mp ht).symm
  · change Sum.inr s ∈ K.market.ends (outside b) at hs
    simp [K.ends_outside] at hs
  · change Sum.inr s ∈ K.market.ends (vacancy s') at hs
    change Sum.inr t ∈ K.market.ends (vacancy s') at ht
    simp [K.ends_vacancy] at hs ht
    exact hs.trans ht.symm
theorem buyer_accepts_proposal {x : Record B S E → ℚ} {s : S} {b : B}
    (hb : Sum.inl b ∈ K.market.ends (K.proposal x s)) :
    K.market.Accepts x (.inl b) (K.proposal x s) := by
  rcases K.proposal_cases x s with hoff | hvac
  · cases h : K.proposal x s with
    | inl e =>
      have he := K.proposal_bid h
      rw [h] at hb
      rw [(K.buyer_mem_bid b e).mp hb]
      exact he.2.2
    | inr v => exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
  · simp [hvac, K.ends_vacancy] at hb
/-- A single update, including its endpoint, can create holdings only on
a proposal chosen at the start of the update. -/
def Purchases (x y : Record B S E → ℚ) : Prop :=
  ∀ e, 0 < y e → 0 < x e ∨ ∃ s, K.proposal x s = e
theorem buyer_support {x y : Record B S E → ℚ} (h : K.Purchases x y)
    {b : B} {e : Record B S E} (he : Sum.inl b ∈ K.market.ends e) (hp : 0 < y e) :
    0 < x e ∨ K.market.Accepts x (.inl b) e := by
  rcases h e hp with h | ⟨s, rfl⟩
  · exact Or.inl h
  · exact Or.inr (K.buyer_accepts_proposal he)
theorem buyer_accepts_antitone {x y : Record B S E → ℚ} (h : K.Purchases x y)
    {b : B} {e : Record B S E} (hy : K.market.Accepts y (.inl b) e) :
    K.market.Accepts x (.inl b) e := by
  obtain ⟨f, hf, hef, hyf⟩ := hy
  rcases K.buyer_support h hf hyf with hxf | ⟨g, hg, hfg, hxg⟩
  · exact ⟨f, hf, hef, hxf⟩
  · exact ⟨g, hg, hef.trans hfg, hxg⟩
variable [Fintype B] [Fintype S] [Fintype E]
/-- Both cycle and pressure updates preserve stability. Conservation of the
computed direction and the exhaustion test supply the first two side conditions. -/
theorem stable_of_purchases
    {x y : Record B S E → ℚ} {q q' : Vertex B S → ℚ}
    (hx : K.market.StableOn K.retainedRecords q x) (hy : ∀ e, 0 ≤ y e)
    (hbalance : ∀ v, (∑ e, if v ∈ K.market.ends e then y e else 0) = q' v)
    (h : K.Purchases x y) : K.market.StableOn K.retainedRecords q' y := by
  refine ⟨hy, hbalance, ?_, ?_⟩
  · intro r hr hp
    rcases h r hp with hpos | ⟨s, hprop⟩
    · exact hx.support r hr hpos
    · rcases r with e | b | s'
      · exact K.mem_retainedRecords.mpr (K.proposal_bid hprop).1
      · change (K.market.ends (outside b)).card = 2 at hr
        simp [K.ends_outside] at hr
      · change (K.market.ends (vacancy s')).card = 2 at hr
        simp [K.ends_vacancy] at hr
  · intro r hr hblock
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hr
    change K.market.Blocks y (bid e) at hblock
    have hbuy := K.buyer_accepts_antitone h (hblock.2 (.inl (K.buyer e)) (by simp))
    obtain ⟨f, hsite, hbetter, hyf⟩ :=
      hblock.2 (.inr (K.site e)) (by simp)
    rcases h f hyf with hxf | ⟨s, hprop⟩
    · apply hx.stable (bid e) (K.mem_retainedRecords.mpr he)
      refine ⟨K.bid_degree e, ?_⟩
      intro v hv
      simp only [K.ends_bid, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hbuy
      · exact ⟨f, hsite, hbetter, hxf⟩
    · have hss : s = K.site e := K.incident_sites_eq (hprop ▸ K.proposal_incident x s) hsite
      subst s
      have hp := K.proposal_rank (K.bid_mem_offers.mpr ⟨he, rfl, hbuy⟩)
      rw [hprop] at hp
      exact hp.not_gt hbetter
/-- Records that could still be exhausted. A positive buyer holding is
present; a currently absent ordinary bid can enter only if the buyer accepts it. -/
def remaining (x : Record B S E → ℚ) : Finset (Record B S E) :=
  Finset.univ.filter fun e => ∃ b : B, Sum.inl b ∈ K.market.ends e ∧
    (0 < x e ∨ K.accepts x (.inl b) e = true)
@[simp] theorem mem_remaining {x : Record B S E → ℚ} {r : Record B S E} :
    r ∈ K.remaining x ↔ ∃ b : B, Sum.inl b ∈ K.market.ends r ∧
      (0 < x r ∨ K.market.Accepts x (.inl b) r) := by simp [remaining]
theorem remaining_subset {x y : Record B S E → ℚ} (h : K.Purchases x y) :
    K.remaining y ⊆ K.remaining x := by
  intro e he
  obtain ⟨b, hb, hp | ha⟩ := K.mem_remaining.mp he
  · exact K.mem_remaining.mpr ⟨b, hb, K.buyer_support h hb hp⟩
  · exact K.mem_remaining.mpr ⟨b, hb, Or.inr (K.buyer_accepts_antitone h ha)⟩
/-- Exhausting one worst holding strictly decreases an integer bounded
by the number of market records, including at simultaneous exhaustions. -/
theorem remaining_card_lt {x y : Record B S E → ℚ} (h : K.Purchases x y) {b : B}
    (hp : 0 < x (K.worst x b)) (hzero : y (K.worst x b) = 0) :
    (K.remaining y).card < (K.remaining x).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (K.remaining_subset h) |>.mpr ?_
  refine ⟨K.worst x b, K.mem_remaining.mpr ⟨b, K.worst_incident x b, Or.inl hp⟩, ?_⟩
  intro he
  obtain ⟨c, hc, hc' | hc'⟩ := K.mem_remaining.mp he
  · simp [hzero] at hc'
  · have hcb := K.incident_buyers_eq hc (K.worst_incident x b)
    subst c
    exact K.rejects_worst x b (K.buyer_accepts_antitone h hc')
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Rates
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
/-- The other endpoint of the record named by this vertex, with `none`
for an outside option or a vacancy. -/
def next (x : Record B S E → ℚ) : Vertex B S → Option (Vertex B S)
  | .inl b => match K.worst x b with
    | .inl e => some (.inr (K.site e))
    | .inr _ => none
  | .inr s => match K.proposal x s with
    | .inl e => some (.inl (K.buyer e))
    | .inr _ => none
theorem incoming_at_buyer (x : Record B S E → ℚ) (s : S) (b : B) :
    K.next x (.inr s) = some (.inl b) ↔ Sum.inl b ∈ K.market.ends (K.proposal x s) := by
  cases h : K.proposal x s with
  | inl e => simp [next, h, eq_comm]
  | inr v =>
    obtain hoff | hv := K.proposal_cases x s
    · exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
    · rw [hv] at h
      simp [next, hv, ← h, K.ends_vacancy]
theorem incoming_at_site (x : Record B S E → ℚ) (b : B) (s : S) :
    K.next x (.inl b) = some (.inr s) ↔ Sum.inr s ∈ K.market.ends (K.worst x b) := by
  cases h : K.worst x b with
  | inl e => simp [next, h, eq_comm]
  | inr v =>
    rcases v with c | t
    · simp [next, h, K.ends_outside]
    · have hi := K.worst_incident x b
      rw [h] at hi
      change Sum.inl b ∈ K.market.ends (vacancy t) at hi
      simp [K.ends_vacancy] at hi
@[simp] theorem no_buyer_to_buyer (x : Record B S E → ℚ) (b c : B) :
    K.next x (.inl b) ≠ some (.inl c) := by
  cases h : K.worst x b <;> simp [next, h]
@[simp] theorem no_site_to_site (x : Record B S E → ℚ) (s t : S) :
    K.next x (.inr s) ≠ some (.inr t) := by
  cases h : K.proposal x s <;> simp [next, h]
variable [Fintype B] [Fintype S] [Fintype E]
def received (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  ∑ s : S, if K.proposal x s = e then q (.inr s) else 0
def released (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  ∑ b : B, if K.worst x b = e then q (.inl b) else 0
def direction (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  K.received x q e - K.released x q e
def move (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (δ : ℚ) (e : Record B S E) : ℚ :=
  x e + δ * K.direction x q e
omit [Fintype B] [Fintype E] in
theorem received_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hq : ∀ v, 0 ≤ q v) (e : Record B S E) : 0 ≤ K.received x q e :=
  Finset.sum_nonneg fun _ _ => by split <;> simp_all
omit [Fintype S] [Fintype E] in
theorem released_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hq : ∀ v, 0 ≤ q v) (e : Record B S E) : 0 ≤ K.released x q e :=
  Finset.sum_nonneg fun _ _ => by split <;> simp_all
omit [Fintype B] [Fintype E] in
theorem received_eq_zero_of_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (b : B) :
    K.received x q (K.worst x b) = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  have hne : K.proposal x s ≠ K.worst x b := by
    intro heq
    have ha := K.buyer_accepts_proposal (heq.symm ▸ K.worst_incident x b)
    rw [heq] at ha
    exact K.rejects_worst x b ha
  simp [hne]
omit [Fintype S] [Fintype E] in
theorem released_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (b : B) :
    K.released x q (K.worst x b) = q (.inl b) := by
  unfold released
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hne
    have hrec : K.worst x c ≠ K.worst x b := fun h =>
      hne (K.incident_buyers_eq (h ▸ K.worst_incident x c) (K.worst_incident x b))
    simp [hrec]
  · simp
omit [Fintype E] in
@[simp] theorem move_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (δ : ℚ) (b : B) :
    K.move x q δ (K.worst x b) = x (K.worst x b) - δ * q (.inl b) := by
  simp [move, direction, K.received_eq_zero_of_worst, K.released_worst, sub_eq_add_neg]
omit [Fintype E] in
theorem move_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {δ : ℚ}
    (hx : ∀ e, 0 ≤ x e) (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ)
    (hmax : ∀ b, δ * q (.inl b) ≤ x (K.worst x b)) (e : Record B S E) :
    0 ≤ K.move x q δ e := by
  by_cases he : ∃ b, K.worst x b = e
  · obtain ⟨b, rfl⟩ := he
    rw [K.move_worst]
    exact sub_nonneg.mpr (hmax b)
  · have hz : K.released x q e = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      simp [show K.worst x b ≠ e from fun h => he ⟨b, h⟩]
    simp only [move, direction, hz, sub_zero]
    exact add_nonneg (hx e) (mul_nonneg hδ (K.received_nonneg hq e))
omit [Fintype E] in
theorem move_purchases {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {δ : ℚ}
    (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ) : K.Purchases x (K.move x q δ) := by
  intro e hp
  by_cases he : ∃ s, K.proposal x s = e
  · exact Or.inr he
  · have hz : K.received x q e = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [show K.proposal x s ≠ e from fun h => he ⟨s, h⟩]
    simp only [move, direction, hz, zero_sub, mul_neg, ← sub_eq_add_neg] at hp
    exact Or.inl (hp.trans_le (sub_le_self _ (mul_nonneg hδ (K.released_nonneg hq e))))
/-- Sum the quantities carried by a finite set of labelled arcs at an endpoint. -/
theorem sum_assign {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (label : A → R) (q : A → ℚ) (P : R → Prop) [DecidablePred P] :
    (∑ e : R, if P e then ∑ a : A, (if label a = e then q a else 0) else 0) =
    ∑ a : A, if P (label a) then q a else 0 := by
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (label a)]
  · simp
  · intro e _ hne
    simp [Ne.symm hne]
  · simp
def injection (rate : S → ℚ) : Vertex B S → ℚ := Sum.elim (fun _ => 0) rate
def quota (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) : Vertex B S → ℚ :=
  Sum.elim mass (fun s => rate s * t)
omit [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S] in
theorem quota_eq_pressureQuota (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) :
    quota rate mass t = Market.pressureQuota (Sum.elim (fun _ => false) (fun _ => true))
      (injection rate) (Sum.elim mass (fun _ => 0)) t := by
  funext v
  cases v <;> rfl
theorem sum_direction {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {rate : S → ℚ} {speed : ℚ}
    (hflow : ∀ v, q v = speed * injection rate v + Routing.incoming (K.next x) q v)
    (v : Vertex B S) :
    (∑ e, if v ∈ K.market.ends e then K.direction x q e else 0) = speed * injection rate v := by
  have splitSub (p : Prop) [Decidable p] (a b : ℚ) :
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    by_cases h : p <;> simp [h]
  simp only [direction, splitSub, Finset.sum_sub_distrib, received, released, sum_assign]
  rcases v with b | s
  · have hown (c : B) : Sum.inl b ∈ K.market.ends (K.worst x c) ↔ c = b :=
      ⟨fun h => K.incident_buyers_eq (K.worst_incident x c) h,
       by rintro rfl; exact K.worst_incident x c⟩
    simp_rw [← K.incoming_at_buyer, hown]
    have h := hflow (.inl b)
    simp [injection, Routing.incoming, Fintype.sum_sum_type] at h
    simp [injection, h]
  · have hown (t : S) : Sum.inr s ∈ K.market.ends (K.proposal x t) ↔ t = s :=
      ⟨fun h => K.incident_sites_eq (K.proposal_incident x t) h,
       by rintro rfl; exact K.proposal_incident x t⟩
    simp_rw [hown, ← K.incoming_at_site]
    have h := hflow (.inr s)
    simp [injection, Routing.incoming, Fintype.sum_sum_type] at h
    simp [injection, h]
/-- All balances, feasibility, support and stability hold at each point of
the affine step up to and including its first exhaustion. -/
theorem stable_move {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {rate : S → ℚ}
    {mass : B → ℚ} {t δ speed : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ)
    (hmax : ∀ b, δ * q (.inl b) ≤ x (K.worst x b))
    (hflow : ∀ v, q v = speed * injection rate v + Routing.incoming (K.next x) q v) :
    K.market.StableOn K.retainedRecords (quota rate mass (t + δ * speed)) (K.move x q δ) := by
  apply K.stable_of_purchases hx (K.move_nonneg hx.nonneg hq hδ hmax) _ (K.move_purchases hq hδ)
  intro v
  have splitMove (e : Record B S E) : (if v ∈ K.market.ends e then K.move x q δ e else 0) =
      (if v ∈ K.market.ends e then x e else 0) + δ *
        (if v ∈ K.market.ends e then K.direction x q e else 0) := by
    by_cases h : v ∈ K.market.ends e <;> simp [h, move]
  simp only [splitMove, Finset.sum_add_distrib, ← Finset.mul_sum, hx.balance, K.sum_direction hflow]
  cases v <;> simp [injection, quota]
  ring
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.GraphCycle
section
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
/-- Each buyer is listed by the position of its outside record. -/
def buyerOrder : List B :=
  K.records.filterMap fun r => match r with
    | .inr (.inl b) => some b
    | _ => none
omit [Fintype B] [Fintype S] in
theorem mem_buyerOrder (b : B) : b ∈ K.buyerOrder := by
  exact List.mem_filterMap.mpr ⟨outside b, K.complete _, rfl⟩
def cycleBuyer (x : Record B S E → ℚ) : Option B :=
  K.buyerOrder.find? fun b => Routing.cyclic (K.next x) (.inl b)
def hasCycle (x : Record B S E → ℚ) : Bool := (K.cycleBuyer x).isSome
def aroundCycle (x : Record B S E → ℚ) (v : Vertex B S) : ℚ :=
  match K.cycleBuyer x with
  | some b => Routing.around (K.next x) (.inl b) v
  | none => 0
theorem cyclic_buyer_of_vertex {x : Record B S E → ℚ} {v : Vertex B S}
    (hv : Routing.cyclic (K.next x) v = true) :
    ∃ b, Routing.cyclic (K.next x) (.inl b) = true := by
  rcases v with b | s
  · exact ⟨b, hv⟩
  · let f := Routing.advance (K.next x)
    have hb := Function.bijOn_periodicPts f
    have hp := Routing.cyclic_iff.mp hv
    have hnone : (none : Option (Vertex B S)) ∈ Function.periodicPts f :=
      Function.mk_mem_periodicPts (by decide : 0 < 1) (by rfl)
    cases hn : K.next x (.inr s) with
    | none =>
      have he : f (some (.inr s)) = f none := hn
      cases hb.injOn hp hnone he
    | some v =>
      rcases v with b | t
      · exact ⟨b, Routing.cyclic_iff.mpr (hn ▸ hb.mapsTo hp)⟩
      · exact False.elim (K.no_site_to_site x s t hn)
theorem no_cyclic_vertex {x : Record B S E → ℚ} (h : K.hasCycle x ≠ true)
    (v : Vertex B S) : Routing.cyclic (K.next x) v ≠ true := by
  intro hv
  obtain ⟨b, hb⟩ := K.cyclic_buyer_of_vertex hv
  cases hseed : K.cycleBuyer x with
  | none => exact (List.find?_eq_none.mp hseed b (K.mem_buyerOrder b)) hb
  | some c => simp [hasCycle, hseed] at h
theorem aroundCycle_conservation (x : Record B S E → ℚ) (v : Vertex B S) :
    Routing.incoming (K.next x) (K.aroundCycle x) v = K.aroundCycle x v := by
  cases hseed : K.cycleBuyer x with
  | none => simp [aroundCycle, Routing.incoming, hseed]
  | some b =>
    have hs : Routing.cyclic (K.next x) (.inl b) = true := List.find?_some (p := fun c => Routing.cyclic (K.next x) (.inl c)) hseed
    have he : K.aroundCycle x = Routing.around (K.next x) (.inl b) := by funext u; simp [aroundCycle, hseed]
    rw [he]
    exact Routing.around_conservation hs v
theorem aroundCycle_seed {x : Record B S E → ℚ} (hc : K.hasCycle x = true) :
    ∃ b, K.aroundCycle x (.inl b) = 1 := by
  cases hseed : K.cycleBuyer x with
  | none => simp [hasCycle, hseed] at hc
  | some b =>
    have hs : Routing.cyclic (K.next x) (.inl b) = true := List.find?_some (p := fun c => Routing.cyclic (K.next x) (.inl c)) hseed
    exact ⟨b, by simp [aroundCycle, hseed, Routing.around_seed hs]⟩
theorem aroundCycle_zero_or_one (x : Record B S E → ℚ) (v : Vertex B S) :
    K.aroundCycle x v = 0 ∨ K.aroundCycle x v = 1 := by
  cases h : K.cycleBuyer x with
  | none => simp [aroundCycle, h]
  | some b => by_cases hu : Routing.onCycle (K.next x) (.inl b) v <;> simp [aroundCycle, h, Routing.around, hu]
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Events
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
def speed (x : Record B S E → ℚ) : ℚ := if K.hasCycle x then 0 else 1
def through (x : Record B S E → ℚ) (rate : S → ℚ) (v : Vertex B S) : ℚ :=
  if K.hasCycle x then K.aroundCycle x v
  else Routing.pathRate (K.next x) (injection rate) v
theorem through_nonneg {rate : S → ℚ} (hr : ∀ s, 0 ≤ rate s) (x : Record B S E → ℚ)
    (v : Vertex B S) : 0 ≤ K.through x rate v := by
  unfold through
  split
  · rcases K.aroundCycle_zero_or_one x v with h | h <;> simp [h]
  · exact Routing.path_nonneg (fun u => by cases u <;> simp [injection, hr]) v
theorem through_conservation (x : Record B S E → ℚ) (rate : S → ℚ) (v : Vertex B S) :
    K.through x rate v = K.speed x * injection rate v +
      Routing.incoming (K.next x) (K.through x rate) v := by
  by_cases h : K.hasCycle x = true
  · have he : K.through x rate = K.aroundCycle x := funext fun z => by simp [through, h]
    simpa [he, speed, h] using (K.aroundCycle_conservation x v).symm
  · have h' := K.no_cyclic_vertex h
    have he : K.through x rate = Routing.pathRate (K.next x) (injection rate) :=
      funext fun z => by simp [through, h]
    simpa [he, speed, h] using Routing.path_conservation h' (injection rate) v
theorem cycle_buyer {x : Record B S E → ℚ} (hc : K.hasCycle x = true) (rate : S → ℚ) :
    ∃ b, 0 < K.through x rate (.inl b) := by
  obtain ⟨b, hb⟩ := K.aroundCycle_seed hc
  exact ⟨b, by simp [through, hc, hb]⟩
/-- Even a book with zero-mass dummy buyers works. Positive release flow at
a buyer comes from an ordinary proposal that the buyer accepts. -/
theorem worst_positive_of_flow {x : Record B S E → ℚ} {rate : S → ℚ}
    (hr : ∀ s, 0 ≤ rate s) {b : B} (hb : 0 < K.through x rate (.inl b)) :
    0 < x (K.worst x b) := by
  have hflow := K.through_conservation x rate (.inl b)
  simp [injection, Routing.incoming, Fintype.sum_sum_type] at hflow
  rw [hflow] at hb
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun s _ => by
    split <;> simp [K.through_nonneg hr])).mp hb
  by_cases hn : K.next x (.inr s) = some (.inl b)
  · obtain ⟨e, he, _, hp⟩ := K.buyer_accepts_proposal ((K.incoming_at_buyer x s b).mp hn)
    exact (K.mem_holdings.mp (K.worst_mem (K.mem_holdings.mpr ⟨he, hp⟩))).2
  · simp [hn] at hs
def exhaustions (x : Record B S E → ℚ) (rate : S → ℚ) : Finset ℚ :=
  (Finset.univ.filter fun b => 0 < K.through x rate (.inl b)).image
    (fun b => x (K.worst x b) / K.through x rate (.inl b))
@[simp] theorem mem_exhaustions {x : Record B S E → ℚ} {rate : S → ℚ} {d : ℚ} :
    d ∈ K.exhaustions x rate ↔ ∃ b, 0 < K.through x rate (.inl b) ∧
      x (K.worst x b) / K.through x rate (.inl b) = d := by
  simp [exhaustions]
def times (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) : Finset ℚ :=
  if K.hasCycle x then K.exhaustions x rate else insert (upper - t) (K.exhaustions x rate)
theorem times_nonempty (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    (K.times x rate t upper).Nonempty := by
  by_cases hc : K.hasCycle x = true
  · obtain ⟨b, hb⟩ := K.cycle_buyer hc rate
    refine ⟨x (K.worst x b) / K.through x rate (.inl b), ?_⟩
    simpa only [times, hc, ↓reduceIte, K.mem_exhaustions] using
      (show ∃ c, 0 < K.through x rate (.inl c) ∧
        x (K.worst x c) / K.through x rate (.inl c) =
          x (K.worst x b) / K.through x rate (.inl b) from ⟨b, hb, rfl⟩)
  · simp [times, hc]
/-- Exact end of the current graph stage, before applying a budget stop. -/
def duration (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) : ℚ :=
  (K.times x rate t upper).min' (K.times_nonempty x rate t upper)
theorem duration_mem (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    K.duration x rate t upper ∈ K.times x rate t upper :=
  Finset.min'_mem _ _
theorem duration_pos {x : Record B S E → ℚ} {rate : S → ℚ} {t upper : ℚ}
    (hw : ∀ b, 0 < K.through x rate (.inl b) → 0 < x (K.worst x b)) (ht : t < upper) :
    0 < K.duration x rate t upper := by
  have hp {d : ℚ} (hd : d ∈ K.exhaustions x rate) : 0 < d := by
    obtain ⟨b, hb, rfl⟩ := K.mem_exhaustions.mp hd
    exact div_pos (hw b hb) hb
  have hd := K.duration_mem x rate t upper
  by_cases hc : K.hasCycle x = true
  · exact hp (by simpa [times, hc] using hd)
  · simp only [times, Bool.not_eq_true _ |>.mp hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hd
    exact hd.elim (fun h => h ▸ sub_pos.mpr ht) hp
theorem no_overdraft {x : Record B S E → ℚ} {rate : S → ℚ} {t upper δ : ℚ}
    (hx : ∀ e, 0 ≤ x e) (hr : ∀ s, 0 ≤ rate s) (hδ : δ ≤ K.duration x rate t upper) (b : B) :
    δ * K.through x rate (.inl b) ≤ x (K.worst x b) := by
  by_cases hb : 0 < K.through x rate (.inl b)
  · apply (le_div_iff₀ hb).mp
    apply hδ.trans (Finset.min'_le _ _ ?_)
    have hm := K.mem_exhaustions.mpr (show ∃ c, 0 < K.through x rate (.inl c) ∧
      x (K.worst x c) / K.through x rate (.inl c) =
        x (K.worst x b) / K.through x rate (.inl b) from ⟨b, hb, rfl⟩)
    by_cases hc : K.hasCycle x = true <;> simp [times, hc, hm]
  · rw [le_antisymm (le_of_not_gt hb) (K.through_nonneg hr x (.inl b)), mul_zero]
    exact hx _
theorem pressure_le_upper {x : Record B S E → ℚ} {rate : S → ℚ} {t upper : ℚ}
    (ht : t ≤ upper) :
    t + K.duration x rate t upper * K.speed x ≤ upper := by
  by_cases hc : K.hasCycle x = true
  · simpa [speed, hc] using ht
  · have h : K.duration x rate t upper ≤ upper - t :=
      Finset.min'_le _ _ (by simp [times, hc])
    simpa [speed, hc] using (by linarith : t + K.duration x rate t upper ≤ upper)
theorem upper_or_exhaustion (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    t + K.duration x rate t upper * K.speed x = upper ∨
    ∃ b, 0 < K.through x rate (.inl b) ∧
      K.move x (K.through x rate) (K.duration x rate t upper) (K.worst x b) = 0 := by
  let δ := K.duration x rate t upper
  have exhaustion (he : δ ∈ K.exhaustions x rate) :
      ∃ b, 0 < K.through x rate (.inl b) ∧ K.move x (K.through x rate) δ (K.worst x b) = 0 := by
    obtain ⟨b, hb, hδ⟩ := K.mem_exhaustions.mp he
    exact ⟨b, hb, by simp [← hδ, hb.ne']⟩
  have hd : δ ∈ K.times x rate t upper := K.duration_mem x rate t upper
  by_cases hc : K.hasCycle x = true
  · exact Or.inr (exhaustion (by simpa [times, hc] using hd))
  · simp only [times, Bool.not_eq_true _ |>.mp hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hd
    rcases hd with h | he
    · exact Or.inl (by change t + δ * K.speed x = upper; simp [h, speed, hc])
    · exact Or.inr (exhaustion he)
theorem stable_segment [Fintype E] {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ}
    {t upper δ : ℚ} (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hr : ∀ s, 0 ≤ rate s) (hδ : 0 ≤ δ) (hle : δ ≤ K.duration x rate t upper) :
    K.market.StableOn K.retainedRecords (quota rate mass (t + δ * K.speed x))
      (K.move x (K.through x rate) δ) :=
  K.stable_move hx (K.through_nonneg hr x) hδ (K.no_overdraft hx.nonneg hr hle)
    (K.through_conservation x rate)
end Kintali.QuotaSweep.Book
end

-- QuotaMarket
section
namespace QuotaMarket
open BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
abbrev Bid := ℕ × ℕ × ℕ
abbrev Input := ℕ × List ℚ × List ℚ × List Bid × ℚ
def buys (z : Input) := z.2.1
def rates (z : Input) := z.2.2.1
def bids (z : Input) := z.2.2.2.1
def target (z : Input) := z.2.2.2.2
abbrev Edge (z : Input) := Fin (bids z).length
def buyer (z : Input) (e : Edge z) := ((bids z).get e).1
def site (z : Input) (e : Edge z) := ((bids z).get e).2.1
def rank (z : Input) (e : Edge z) := ((bids z).get e).2.2
structure Valid (z : Input) : Prop where
  buys_pos : ∀ a ∈ buys z, 0<a
  sites_pos : ∀ d ∈ rates z, 0<d
  indices : ∀ e : Edge z, buyer z e<(buys z).length ∧ site z e<(rates z).length
  prefs : ∀ i j : Edge z, i≠j → buyer z i=buyer z j → rank z i≠rank z j ∧ buyer z i<z.1
  pos : 0<target z
  high : target z < ∑ e : Edge z, if z.1≤buyer z e then (buys z)[buyer z e]?.getD 0 else 0
def edgeVal {z : Input} (a : List ℚ) (e : Edge z) := a[e.val]?.getD 0
end QuotaMarket
end

-- Kintali.QuotaSweep.Endpoints
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] [Fintype E] (K : Book B S E)
def initial (mass : B → ℚ) : Record B S E → ℚ
  | .inl _ => 0
  | .inr (.inl b) => mass b
  | .inr (.inr _) => 0
theorem initial_stable (rate : S → ℚ) {mass : B → ℚ} (hm : ∀ b, 0 ≤ mass b) :
    K.market.StableOn K.retainedRecords (quota rate mass 0) (initial mass) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (e | b | s) <;> simp [initial, hm]
  · rintro (b | s) <;>
      simp [Fintype.sum_sum_type, initial, K.ends_outside, quota]
  · rintro (e | b | s) he hpos
    · simp [initial] at hpos
    · change (K.market.ends (outside b)).card = 2 at he
      simp [K.ends_outside] at he
    · simp [initial] at hpos
  · intro r hr hb
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hr
    have hsite : Sum.inr (K.site e) ∈ K.market.ends (bid e) := by simp
    obtain ⟨f, hf, _, hp⟩ := hb.2 (.inr (K.site e)) hsite
    rcases f with f | b | s
    · simp [initial] at hp
    · change Sum.inr (K.site e) ∈ K.market.ends (outside b) at hf
      simp [K.ends_outside] at hf
    · simp [initial] at hp
/-- The budget variable is the sum of private outside balances. The paper's
target for it is `σ*r`, since total purchased private mass is `σ*(m₊-r)`. -/
def privateOutside (privateBuyers : Finset B) (x : Record B S E → ℚ) : ℚ :=
  ∑ b ∈ privateBuyers, x (outside b)
omit [Fintype E] in
theorem privateOutside_move (p : Finset B) (x : Record B S E → ℚ)
    (q : Vertex B S → ℚ) (δ : ℚ) :
    privateOutside p (K.move x q δ) = privateOutside p x +
      δ * privateOutside p (K.direction x q) := by
  simp [privateOutside, move, Finset.sum_add_distrib, Finset.mul_sum]
/-- Purchases of all ordinary bids at a site. -/
def sitePurchases (s : S) (x : Record B S E → ℚ) : ℚ :=
  ∑ e : E, if K.site e = s then x (bid e) else 0
theorem vacancy_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (s : S) :
    K.sitePurchases s x + x (vacancy s) = rate s * t := by
  have h := hx.balance (.inr s)
  simpa [Fintype.sum_sum_type, sitePurchases, K.ends_bid, K.ends_outside, K.ends_vacancy,
    quota, eq_comm] using h
/-- Vacancy forces the outside balance of each buyer with a retained bid at
this site to vanish if that buyer would strictly prefer the bid to outside. -/
theorem private_filled_of_vacancy {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hx : K.market.StableOn K.retainedRecords q x) {e : E} (he : e ∈ K.retained)
    (hv : 0 < x (vacancy (K.site e))) : x (outside (K.buyer e)) = 0 := by
  apply le_antisymm _ (hx.nonneg _)
  by_contra! hp
  apply hx.stable (bid e) (K.mem_retainedRecords.mpr he)
  refine ⟨K.bid_degree e, ?_⟩
  intro v h
  simp only [K.ends_bid, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · refine ⟨outside (K.buyer e), by simp [K.ends_outside], ?_, hp⟩
    exact K.market.slack_last _ (by simp [K.ends_outside]) _ (by simp [K.ends_outside]) _
      (by simp) (by simp)
  · refine ⟨vacancy (K.site e), by simp [K.ends_vacancy], ?_, hv⟩
    exact K.market.slack_last _ (by simp [K.ends_vacancy]) _ (by simp [K.ends_vacancy]) _
      (by simp) (by simp)
theorem buyer_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (b : B) :
    (∑ e : E, if K.buyer e = b then x (bid e) else 0) + x (outside b) = mass b := by
  have h := hx.balance (.inl b)
  simpa [Fintype.sum_sum_type, K.ends_bid, K.ends_outside, K.ends_vacancy, quota, eq_comm] using h
/-- Counting each bid in its buyer row bounds a site's purchases by the
combined masses of its incident buyers, including all private buyers there. -/
theorem sitePurchases_le_mass {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (s : S)
    (buyers : Finset B) (hin : ∀ e, K.site e = s → K.buyer e ∈ buyers) :
    K.sitePurchases s x ≤ ∑ b ∈ buyers, mass b := by
  have hsum : K.sitePurchases s x = ∑ b ∈ buyers, ∑ e : E,
      if K.buyer e = b then (if K.site e = s then x (bid e) else 0) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : K.site e = s
    · simp [he, hin e he]
    · simp [he]
  rw [hsum]
  apply Finset.sum_le_sum
  intro b _
  have hbound : (∑ e : E, if K.buyer e = b then
      (if K.site e = s then x (bid e) else 0) else 0) ≤
      ∑ e : E, if K.buyer e = b then x (bid e) else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases hb : K.buyer e = b <;> by_cases hs : K.site e = s <;> simp [hb, hs, hx.nonneg]
  exact hbound.trans ((le_add_of_nonneg_right (hx.nonneg (outside b))).trans_eq
    (K.buyer_balance hx b))
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Run

end BidGrouping
