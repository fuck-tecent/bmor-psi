import Conjectures.ArxivProblems.BayesSecurity.AllocationOps

/- Adapted for Goldbach from Open Math Agents PR 167719 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

/- Subtype encoding adapted from the Formal Conjectures Authors, copyright 2026.
   See Model for the source revision and the Apache 2.0 license. -/
namespace BitstringEncoding

abbrev ofSubtype {α : Type*} {p : α → Prop} [BitstringEncoding α] [DecidablePred p] :
    BitstringEncoding (Subtype p) where
  encode x := bitEncode x.val
  decode input := (bitDecode input).bind fun a => if h : p a then some ⟨a, h⟩ else none
  decode_encode x := by simp [x.property]

end BitstringEncoding

namespace BidMarket

section
namespace KintaliPolyExt
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib PolyTimeRatLib
theorem isPolyTime_addRat : IsPolyTime (fun p : ℚ × ℚ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => p.1 - (-p.2)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negRat))
      isPolyTime_subRat
  have heq : (fun p : ℚ × ℚ => p.1 - (-p.2)) = (fun p : ℚ × ℚ => p.1 + p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1
theorem isPolyTime_leInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + (-p.2).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat))
      isPolyTime_addNat
  have hR : IsPolyTime (fun p : ℤ × ℤ => p.2.toNat + (-p.1).toNat) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat))
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) :=
    isPolyTime_comp (isPolyTime_pair hL hR) isPolyTime_leNat
  have heq : (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) =
      (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · have h' : a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat := by omega
      simp [h, h']
    · have h' : ¬ (a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat) := by omega
      simp [h, h']
  exact heq ▸ h1
theorem isPolyTime_leRat : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have hR : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt))
      isPolyTime_mulInt
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) :=
    isPolyTime_comp (isPolyTime_pair hL hR) isPolyTime_leInt
  have heq : (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) =
      (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    have hiff : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) ↔ a ≤ b := by
      have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
      have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
      have hda : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr a.den_pos
      have hdb : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr b.den_pos
      conv_rhs => rw [ha, hb]
      rw [div_le_div_iff₀ hda hdb]
      exact_mod_cast Iff.rfl
    by_cases h : a ≤ b
    · simp [h, hiff.mpr h]
    · have h' : ¬ (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)) := fun hc => h (hiff.mp hc)
      simp [h, h']
  exact heq ▸ h1
end KintaliPolyExt
namespace FixedCoverage
open Arxiv.BayesGames ComplexityTheory
def tab {α : Type} (n : ℕ) (f : ℕ → α) := (List.range n).map f
lemma tab_get {α : Type} (n : ℕ) (f : ℕ → α) (i : Fin n) (d : α) :
    ((tab n f)[i.val]?).getD d = f i.val := by simp [tab, i.isLt]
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
  have hs : IsPolyTime step := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_mulNat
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
  isPolyTime_comp (isPolyTime_pair hf hg) (isPolyTime_listGetD d)
theorem idsP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.range (f x).length) := isPolyTime_comp (g := fun l : List B => List.range l.length) hf isPolyTime_listIndices
theorem lenP {f : A → List B} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (f x).length) := isPolyTime_comp hf isPolyTime_listLength
theorem eqP {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x = g x)) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_eqNat
theorem andP {f g : A → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_and
theorem notP {f : A → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) := isPolyTime_comp hf isPolyTime_not
def size1 (x : A) := (bitEncode x).length + 1
theorem sizeP : IsPolyTime (size1 (A := A)) := by
  unfold size1
  simpa only [List.length_replicate] using lenP (isPolyTime_unaryBitLenSucc (α := A))
def clip (budget : A) (fallback : B) (v : B) :=
  if size1 v ≤ size1 budget then v else fallback
theorem clipP : IsPolyTime (fun p : (A × B) × B => clip p.1.1 p.1.2 p.2) := by
  have test := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_snd (α := A × B) (β := B)) sizeP)
    (isPolyTime_comp (fstP (isPolyTime_fst (α := A × B) (β := B))) sizeP)) isPolyTime_leNat
  simpa only [clip, decide_eq_true_eq] using isPolyTime_ite test isPolyTime_snd (sndP isPolyTime_fst)
def boundedFold (init : A → B) (step : (A × B) × C → B) (budget : A → List Bool)
    (a : A) (ticks : List C) :=
  ticks.foldl (fun b t => clip (budget a) (init a) (step ((a,b),t))) (init a)
theorem boundedFold_poly {init : A → B} {step : (A × B) × C → B} {budget : A → List Bool}
    (hi : IsPolyTime init) (hs : IsPolyTime step) (hp : IsPolyTime budget) :
    IsPolyTime (fun p : A × List C => boundedFold init step budget p.1 p.2) := by
  let packed := fun a => ((a, init a), budget a)
  let upd := fun p : ((((A × B) × List Bool) × B) × C) =>
    clip p.1.1.2 p.1.1.1.2 (step ((p.1.1.1.1,p.1.2),p.2))
  have hctx : IsPolyTime packed := isPolyTime_pair (isPolyTime_pair isPolyTime_id hi) hp
  have hv : IsPolyTime (fun p : ((((A × B) × List Bool) × B) × C) => p.1.1) := fstP isPolyTime_fst
  have hu : IsPolyTime upd := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_pair (sndP hv) (sndP (fstP hv)))
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (fstP (fstP hv)) (sndP isPolyTime_fst))
      isPolyTime_snd) hs)) clipP
  have hfold := isPolyTime_foldlCtx (sndP (isPolyTime_fst (α := A × B) (β := List Bool)))
    hu Polynomial.X (by
      intro p done rem
      let bound := max (bitEncode p.1.2).length (bitEncode p.2).length
      have h : (bitEncode (done.foldl (fun b t => upd ((p,b),t)) p.1.2)).length ≤ bound := by
        induction done using List.reverseRecOn with
        | nil => exact le_max_left _ _
        | append_singleton l t ih =>
          rw [List.foldl_append]
          let v := step ((p.1.1,l.foldl (fun b t => upd ((p,b),t)) p.1.2),t)
          change (bitEncode (clip p.2 p.1.2 v)).length ≤ bound
          by_cases hv : size1 v ≤ size1 p.2
          · rw [clip, ite_eq_left hv]
            exact (Nat.le_of_succ_le_succ hv).trans (le_max_right _ _)
          · rw [clip, ite_eq_right hv]
            exact le_max_left _ _
      apply h.trans
      rcases p with ⟨⟨a,b⟩,pad⟩
      simp only [Polynomial.eval_X, bound, bitEncode_pair, List.length_append, length_delimit]
      omega)
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hctx) isPolyTime_snd) hfold
omit [BitstringEncoding A] [BitstringEncoding C] in
theorem boundedFold_eq {init : A → B} {step : (A × B) × C → B} {budget : A → List Bool}
    (a : A) (ticks : List C) (safe : ∀ pre tail t, ticks = pre ++ t :: tail →
      size1 (step ((a,pre.foldl (fun b t => step ((a,b),t)) (init a)),t)) ≤ size1 (budget a)) :
    boundedFold init step budget a ticks = ticks.foldl (fun b t => step ((a,b),t)) (init a) := by
  induction ticks using List.reverseRecOn with
  | nil => rfl
  | append_singleton l t ih =>
    simp only [boundedFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change clip _ _ (step ((a,boundedFold init step budget a l),t)) = _
    rw [ih (fun pre tail x he => safe pre (tail ++ [t]) x (by simp [he, List.append_assoc]))]
    exact ite_eq_left (safe l [] t rfl)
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
lemma list_bits {α : Type} [BitstringEncoding α] (xs : List α) (k : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ k) :
    (bitEncode xs).length ≤ xs.length * (2*k+1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [bitEncode_cons,List.length_append,length_delimit,List.length_cons]
    rw [Nat.succ_mul xs.length (2*k+1)]
    omega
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
def largest (xs : List ℕ) := xs.foldl max 0
lemma fold_max_mem (xs : List ℕ) (a : ℕ) : xs.foldl max a = a ∨ xs.foldl max a ∈ xs := by
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    obtain h | h := ih (max a b)
    · rcases le_total a b with hab | hba
      · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans (max_eq_right hab))))
      · exact Or.inl (h.trans (max_eq_left hba))
    · exact Or.inr (List.mem_cons_of_mem _ h)
lemma fold_max_le (xs : List ℕ) (a k : ℕ) :
    xs.foldl max a ≤ k ↔ a ≤ k ∧ ∀ x ∈ xs, x ≤ k := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih => simp [ih, and_assoc]
theorem largest_poly : IsPolyTime largest := by
  have hmax : IsPolyTime (fun p : (Bool × ℕ) × ℕ => max p.1.2 p.2) := by
    have test := isPolyTime_comp (isPolyTime_pair (sndP (isPolyTime_fst (α := Bool × ℕ) (β := ℕ))) isPolyTime_snd) isPolyTime_leNat
    simpa only [max_def,decide_eq_true_eq] using isPolyTime_ite test isPolyTime_snd (sndP isPolyTime_fst)
  have h := isPolyTime_foldlCtx (isPolyTime_const 0) hmax Polynomial.X (by
    intro a done rem
    obtain eq | mem := fold_max_mem done 0
    · change (bitEncode (done.foldl max 0)).length ≤ _
      rw [eq]; exact Nat.zero_le _
    · have b := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem mem)
      exact b.trans (by simp [bitEncode_pair]))
  exact isPolyTime_comp (f := fun xs : List ℕ => (false,xs)) (g := fun p : Bool × List ℕ => p.2.foldl max 0) (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) h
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
  exact isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_map isPolyTime_intToNat) isPolyTime_listSum)
    (isPolyTime_comp (isPolyTime_map isPolyTime_intNegToNat) isPolyTime_listSum)) isPolyTime_intFromPair
def scaled (d : ℕ) (q : ℚ) : ℤ := q.num * (d / q.den : ℕ)
lemma scaled_eq {d : ℕ} {q : ℚ} (h : q.den ∣ d) : (scaled d q : ℚ) = d * q := by
  have hd : ((d / q.den : ℕ) : ℚ) * q.den = d := by exact_mod_cast Nat.div_mul_cancel h
  have hn : (q.num : ℚ) = q * q.den := (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)
  simp only [scaled, Int.cast_mul, Int.cast_natCast]
  rw [hn,← hd]
  ring
theorem ratSum_poly : IsPolyTime (fun xs : List ℚ => xs.sum) := by
  have scale : IsPolyTime (fun p : List ℚ × ℚ => scaled (denList p.1) p.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst denList_poly)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)) isPolyTime_divNat) isPolyTime_natToInt)) isPolyTime_mulInt
  have h := isPolyTime_comp (isPolyTime_pair
    (isPolyTime_comp (isPolyTime_mapCtx (isPolyTime_id (α := List ℚ)) scale) intSum_poly)
    denList_poly) isPolyTime_divIntRat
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

-- EndpointSource
section
namespace KintaliCramer
open Arxiv.BayesGames BigOperators BitstringEncoding
lemma natAbs_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
/-- Vertex Cramér minimization: on a nonempty bounded integer polytope `A x ≤ b` with entry bound
`B`, there exists a rational vertex `xQ : Fin k → ℚ` minimizing `x coord` with
`(xQ coord).den ≤ k! * B^k`. -/
lemma polytope_min_cramer {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℤ)
    (coord : Fin k) (B : ℕ) (hA_bd : ∀ i j, (A i j).natAbs ≤ B)
    (R : ℝ)
    (hP_ne : ∃ x : Fin k → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ))
    (hP_bdd : ∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → ∀ j, |x j| ≤ R) :
    ∃ xQ : Fin k → ℚ,
      (∀ i, ∑ j, (A i j : ℚ) * xQ j ≤ (b i : ℚ)) ∧
      (∀ x : Fin k → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) → (xQ coord : ℝ) ≤ x coord) ∧
      (xQ coord).den ≤ Nat.factorial k * B ^ k := by
  classical
  let P : Set (Fin k → ℝ) := {x | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)}
  have hP_comp : IsCompact P := by
    have hBox : IsCompact (Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : P ⊆ Set.pi Set.univ fun _ : Fin k => Set.Icc (-R) R := fun x hx j _ =>
      abs_le.mp (hP_bdd x hx j)
    have hclosed : IsClosed P := by
      have heq : P = ⋂ i : Fin m, {x : Fin k → ℝ | ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)} := by
        ext x; simp [P]
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))
          continuous_const
    exact hBox.of_isClosed_subset hclosed hsub
  obtain ⟨x0, hx0P, hx0min⟩ := hP_comp.exists_isMinOn hP_ne (continuous_apply coord).continuousOn
  let Mval : ℝ := x0 coord
  let F : Set (Fin k → ℝ) := {x ∈ P | x coord = Mval}
  have hF_ne : F.Nonempty := ⟨x0, hx0P, rfl⟩
  let Arow : Fin m → (Fin k → ℝ) := fun i j => (A i j : ℝ)
  let tight (x : Fin k → ℝ) : Finset (Fin m) :=
    Finset.univ.filter fun i => ∑ j, (A i j : ℝ) * x j = (b i : ℝ)
  let rk (x : Fin k → ℝ) : ℕ :=
    Module.finrank ℝ (Submodule.span ℝ (Arow '' (tight x : Set (Fin m))))
  have hrk_le : ∀ x, rk x ≤ k := fun x => by
    have := Submodule.finrank_le (Submodule.span ℝ (Arow '' (tight x : Set (Fin m))))
    simpa [Module.finrank_fin_fun] using this
  let rkSet : Finset ℕ := (Finset.range (k + 1)).filter fun r => ∃ x ∈ F, rk x = r
  have hrkSet_ne : rkSet.Nonempty :=
    ⟨rk x0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x0)), x0, ⟨hx0P, rfl⟩, rfl⟩⟩
  obtain ⟨xstar, hxstarF, hxstar_rk⟩ := (Finset.mem_filter.mp (Finset.max'_mem rkSet hrkSet_ne)).2
  have hxstar_maxrk : ∀ x ∈ F, rk x ≤ rk xstar := by
    intro x hxF
    rw [hxstar_rk]
    exact Finset.le_max' rkSet (rk x)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le x)), x, hxF, rfl⟩)
  have hrk_full : rk xstar = k := by
    by_contra hne
    have hlt : rk xstar < k := lt_of_le_of_ne (hrk_le xstar) hne
    let S := Submodule.span ℝ (Arow '' (tight xstar : Set (Fin m)))
    let L' : (Fin k → ℝ) →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
      { toFun := fun d =>
          { toFun := fun v => ∑ j, v.1 j * d j
            map_add' := fun v1 v2 => by simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
        map_add' := fun d1 d2 => by ext v; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c d => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L') := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L'
      have h2 : Module.finrank ℝ (LinearMap.range L') ≤ Module.finrank ℝ (S →ₗ[ℝ] ℝ) :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℝ (S →ₗ[ℝ] ℝ) = Module.finrank ℝ S := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      have h4 : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
      have hltS : Module.finrank ℝ S < k := hlt
      omega
    have hker_ne : LinearMap.ker L' ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hd_orth : ∀ v ∈ S, ∑ j, v j * d j = 0 := fun v hv => by
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hd_ker) ⟨v, hv⟩
      simpa [L'] using this
    have hd_tight : ∀ i ∈ tight xstar, ∑ j, (A i j : ℝ) * d j = 0 := fun i hi =>
      hd_orth (Arow i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hd_coord : d coord = 0 := by
      by_contra hne0
      let Slack := (Finset.univ \ tight xstar).filter fun i => ∑ j, (A i j : ℝ) * d j ≠ 0
      let t0 : ℝ := if hSl : Slack.Nonempty then
          (Slack.image fun i => ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j|).min'
            (hSl.image _)
        else 1
      have ht0_pos : 0 < t0 := by
        by_cases hSl : Slack.Nonempty
        · have hmem : t0 ∈ Slack.image fun i =>
              ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
            simp only [t0, dite_eq_left hSl]; exact Finset.min'_mem _ _
          obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hmem
          have hnt : i ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
          have hne_ad : ∑ j, (A i j : ℝ) * d j ≠ 0 := (Finset.mem_filter.mp hi).2
          have hlt_i : ∑ j, (A i j : ℝ) * xstar j < (b i : ℝ) :=
            lt_of_le_of_ne (hxstarF.1 i) fun h => hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [← hi_eq]
          exact div_pos (by linarith) (abs_pos.mpr hne_ad)
        · simp only [t0, dite_eq_right hSl]; exact zero_lt_one
      let sgn : ℝ := if 0 < d coord then -1 else 1
      let xnew : Fin k → ℝ := fun j => xstar j + (sgn * t0) * d j
      have hxnewP : xnew ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xnew j =
            (∑ j, (A i j : ℝ) * xstar j) + (sgn * t0) * ∑ j, (A i j : ℝ) * d j := by
          simp only [xnew, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
        · by_cases had : ∑ j, (A i j : ℝ) * d j = 0
          · rw [had, mul_zero, add_zero]; exact hxstarF.1 i
          · have hiSl : i ∈ Slack :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, had⟩
            have hle_t0 : t0 ≤ ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / |∑ j, (A i j : ℝ) * d j| := by
              have hSl : Slack.Nonempty := ⟨i, hiSl⟩
              simp only [t0, dite_eq_left hSl]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiSl)
            have h1 : t0 * |∑ j, (A i j : ℝ) * d j| ≤ (b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j :=
              (le_div_iff₀ (abs_pos.mpr had)).mp hle_t0
            have h2 : (sgn * t0) * ∑ j, (A i j : ℝ) * d j ≤ t0 * |∑ j, (A i j : ℝ) * d j| := by
              have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> simp
              calc (sgn * t0) * ∑ j, (A i j : ℝ) * d j
                  ≤ |(sgn * t0) * ∑ j, (A i j : ℝ) * d j| := le_abs_self _
                _ = |sgn| * |t0| * |∑ j, (A i j : ℝ) * d j| := by simp [abs_mul]
                _ = t0 * |∑ j, (A i j : ℝ) * d j| := by rw [hsgn, abs_of_pos ht0_pos, one_mul]
            linarith
      have hlt_M : xnew coord < Mval := by
        have hneg_prod : sgn * d coord < 0 := by
          dsimp only [sgn]; split_ifs with h
          · linarith
          · have : d coord < 0 := lt_of_le_of_ne (not_lt.mp h) hne0; linarith
        dsimp only [xnew]; rw [hxstarF.2]
        have : (sgn * t0) * d coord < 0 := by
          have : (sgn * t0) * d coord = t0 * (sgn * d coord) := by ring
          rw [this]; exact mul_neg_of_pos_of_neg ht0_pos hneg_prod
        linarith
      have hge_M : Mval ≤ xnew coord := hx0min hxnewP
      linarith
    let PosRows := (Finset.univ \ tight xstar).filter fun i => 0 < ∑ j, (A i j : ℝ) * d j
    have hPos_ne : PosRows.Nonempty := by
      by_contra hempty
      have hle0 : ∀ i, ∑ j, (A i j : ℝ) * d j ≤ 0 := by
        intro i
        by_cases hit : i ∈ tight xstar
        · rw [hd_tight i hit]
        · by_contra hgt; push Not at hgt
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hgt⟩⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, d j0 ≠ 0 := by
        by_contra h; push Not at h; exact hd_ne (funext h)
      let T : ℝ := (R + |xstar j0| + 1) / |d j0|
      have hT_nn : 0 ≤ T := by
        have hR0 : 0 ≤ R := le_trans (abs_nonneg (xstar j0)) (hP_bdd xstar hxstarF.1 j0)
        exact div_nonneg (by linarith [abs_nonneg (xstar j0)]) (abs_nonneg (d j0))
      let xT : Fin k → ℝ := fun j => xstar j + T * d j
      have hxTP : xT ∈ P := by
        intro i
        have hcalc : ∑ j, (A i j : ℝ) * xT j =
            (∑ j, (A i j : ℝ) * xstar j) + T * ∑ j, (A i j : ℝ) * d j := by
          simp only [xT, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcalc]
        have : T * ∑ j, (A i j : ℝ) * d j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT_nn (hle0 i)
        linarith [hxstarF.1 i]
      have hbddT := hP_bdd xT hxTP j0
      have hcalcT : T * |d j0| = R + |xstar j0| + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hj0)
      have htri : T * |d j0| ≤ |xT j0| + |xstar j0| := by
        have : T * d j0 = xT j0 - xstar j0 := by simp [xT]
        calc T * |d j0| = |T * d j0| := by rw [abs_mul, abs_of_nonneg hT_nn]
          _ = |xT j0 - xstar j0| := by rw [this]
          _ ≤ |xT j0| + |xstar j0| := abs_sub _ _
      linarith
    let stepLen : Fin m → ℝ := fun i =>
      ((b i : ℝ) - ∑ j, (A i j : ℝ) * xstar j) / (∑ j, (A i j : ℝ) * d j)
    obtain ⟨ihit, hihit_mem, hihit_min⟩ := PosRows.exists_min_image stepLen hPos_ne
    have hihit_nt : ihit ∉ tight xstar := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hihit_mem).1).2
    have hihit_pos : 0 < ∑ j, (A ihit j : ℝ) * d j := (Finset.mem_filter.mp hihit_mem).2
    let tstar : ℝ := stepLen ihit
    have htstar_pos : 0 < tstar := by
      have hlt_i : ∑ j, (A ihit j : ℝ) * xstar j < (b ihit : ℝ) :=
        lt_of_le_of_ne (hxstarF.1 ihit) fun h => hihit_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, h⟩)
      exact div_pos (by linarith) hihit_pos
    let x' : Fin k → ℝ := fun j => xstar j + tstar * d j
    have hx'P : x' ∈ P := by
      intro i
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      by_cases hit : i ∈ tight xstar
      · rw [hd_tight i hit, mul_zero, add_zero]; exact hxstarF.1 i
      · by_cases hpos : 0 < ∑ j, (A i j : ℝ) * d j
        · have hiPos : i ∈ PosRows :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hit⟩, hpos⟩
          have hle := hihit_min i hiPos
          have := (le_div_iff₀ hpos).mp hle
          linarith
        · have hle0 : ∑ j, (A i j : ℝ) * d j ≤ 0 := not_lt.mp hpos
          have : tstar * ∑ j, (A i j : ℝ) * d j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hle0
          linarith [hxstarF.1 i]
    have hx'F : x' ∈ F := ⟨hx'P, by simp [x', hd_coord, hxstarF.2]⟩
    have htight_sub : tight xstar ⊆ tight x' := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      have hcalc : ∑ j, (A i j : ℝ) * x' j =
          (∑ j, (A i j : ℝ) * xstar j) + tstar * ∑ j, (A i j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc, hd_tight i hi, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hi).2
    have hihit_tight' : ihit ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ihit, ?_⟩
      have hcalc : ∑ j, (A ihit j : ℝ) * x' j =
          (∑ j, (A ihit j : ℝ) * xstar j) + tstar * ∑ j, (A ihit j : ℝ) * d j := by
        simp only [x', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcalc]
      have hmul : tstar * ∑ j, (A ihit j : ℝ) * d j = (b ihit : ℝ) - ∑ j, (A ihit j : ℝ) * xstar j :=
        div_mul_cancel₀ _ (ne_of_gt hihit_pos)
      linarith
    have hS_lt : S < Submodule.span ℝ (Arow '' (tight x' : Set (Fin m))) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))) ?_
      intro heq
      have hmemS : Arow ihit ∈ S := heq ▸ Submodule.subset_span ⟨ihit, hihit_tight', rfl⟩
      linarith [hd_orth (Arow ihit) hmemS]
    have hrk_lt : rk xstar < rk x' := Submodule.finrank_lt_finrank_of_lt hS_lt
    linarith [hxstar_maxrk x' hx'F]
  have hspan_top : Submodule.span ℝ (Arow '' (tight xstar : Set (Fin m))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrk_full)
  obtain ⟨s_sub, hs_sub, hs_basis⟩ :=
    exists_linearIndependent ℝ (Arow '' (tight xstar : Set (Fin m)))
  have hs_span : Submodule.span ℝ s_sub = ⊤ := by rw [hs_basis.1, hspan_top]
  have hs_fin : s_sub.Finite := ((tight xstar).finite_toSet.image Arow).subset hs_sub
  let _ : Fintype s_sub := hs_fin.fintype
  let bas : Module.Basis s_sub ℝ (Fin k → ℝ) :=
    Module.Basis.mk hs_basis.2 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])
  have hs_card : Fintype.card s_sub = k := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at this; exact this.symm
  let eBasis : Fin k ≃ s_sub := (Fintype.equivFinOfCardEq hs_card).symm
  have hchoose : ∀ r : Fin k, ∃ i ∈ tight xstar, Arow i = (eBasis r).1 := fun r => by
    obtain ⟨i, hi, heq⟩ := hs_sub (eBasis r).2; exact ⟨i, hi, heq⟩
  choose σ hσ_tight hσ_eq using hchoose
  let Mℤ : Matrix (Fin k) (Fin k) ℤ := fun r j => A (σ r) j
  let Mℝ : Matrix (Fin k) (Fin k) ℝ := fun r j => (A (σ r) j : ℝ)
  let rhsℤ : Fin k → ℤ := fun r => b (σ r)
  let rhsℝ : Fin k → ℝ := fun r => (b (σ r) : ℝ)
  have hMℝ_eq : Mℝ = Mℤ.map (Int.castRingHom ℝ) := by ext r j; rfl
  have hMℝ_li : LinearIndependent ℝ (fun r : Fin k => Mℝ r) := by
    have hfun : (fun r : Fin k => Mℝ r) = (fun v : s_sub => v.1) ∘ eBasis := by
      ext r j; exact congrFun (hσ_eq r) j
    rw [hfun]; exact hs_basis.2.comp eBasis eBasis.injective
  have hMℝ_det : Mℝ.det ≠ 0 := by
    intro hdet0
    have hnot : ¬ LinearIndependent ℝ Mℝ.row := by
      rw [Matrix.linearIndependent_row_iff_isUnit]
      intro hu
      obtain ⟨Bmat, hBmat⟩ := hu.exists_left_inv
      have h1 := congrArg Matrix.det hBmat
      rw [Matrix.det_mul, Matrix.det_one, hdet0, mul_zero] at h1
      exact one_ne_zero h1.symm
    exact hnot hMℝ_li
  have hMℤ_det : Mℤ.det ≠ 0 := by
    intro h0
    have hmap : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    rw [h0, Int.cast_zero] at hmap; exact hMℝ_det hmap.symm
  have hmul_xstar : Mℝ.mulVec xstar = rhsℝ := by
    ext r; simp only [Matrix.mulVec, dotProduct, Mℝ, rhsℝ]
    exact (Finset.mem_filter.mp (hσ_tight r)).2
  have hcramer_eq : Mℝ.det • xstar = Mℝ.cramer rhsℝ := by
    have h1 : Mℝ.mulVec (Mℝ.cramer rhsℝ) = Mℝ.det • rhsℝ := Matrix.mulVec_cramer Mℝ rhsℝ
    have h2 : Mℝ.mulVec (Mℝ.det • xstar) = Mℝ.det • rhsℝ := by rw [Matrix.mulVec_smul, hmul_xstar]
    have h3 : Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) = 0 := by
      rw [Matrix.mulVec_sub, h2, h1, sub_self]
    have hinv : Mℝ⁻¹ * Mℝ = 1 := Matrix.nonsing_inv_mul Mℝ (isUnit_iff_ne_zero.mpr hMℝ_det)
    have h4 : Mℝ.det • xstar - Mℝ.cramer rhsℝ = 0 := by
      calc Mℝ.det • xstar - Mℝ.cramer rhsℝ
          = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by simp
        _ = (Mℝ⁻¹ * Mℝ).mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ) := by rw [hinv]
        _ = Mℝ⁻¹.mulVec (Mℝ.mulVec (Mℝ.det • xstar - Mℝ.cramer rhsℝ)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h3, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h4
  let xQ : Fin k → ℚ := fun j => Rat.divInt (Mℤ.cramer rhsℤ j) Mℤ.det
  have hxQ_val : ∀ j : Fin k, (xQ j : ℝ) = xstar j := by
    intro j
    have hcram_cast : ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) = Mℝ.cramer rhsℝ j := by
      simp only [Matrix.cramer_apply]
      have hupd : Mℝ.updateCol j rhsℝ = (Mℤ.updateCol j rhsℤ).map (Int.castRingHom ℝ) := by
        ext r col
        simp only [Matrix.map_apply, Matrix.updateCol_apply, Int.coe_castRingHom]
        by_cases hj : col = j <;> simp [hj, rhsℝ, rhsℤ, Mℝ, Mℤ]
      rw [hupd]; exact (Int.castRingHom ℝ).map_det (Mℤ.updateCol j rhsℤ)
    have hdet_cast : ((Mℤ.det : ℤ) : ℝ) = Mℝ.det := by
      rw [hMℝ_eq]; exact (Int.castRingHom ℝ).map_det Mℤ
    have hcoord : Mℝ.det * xstar j = Mℝ.cramer rhsℝ j := by simpa using congrFun hcramer_eq j
    have hdiv : (xQ j : ℝ) = ((Mℤ.cramer rhsℤ j : ℤ) : ℝ) / ((Mℤ.det : ℤ) : ℝ) := by
      simp only [xQ, Rat.divInt_eq_div]; push_cast; rfl
    rw [hdiv, hcram_cast, hdet_cast, ← hcoord, mul_div_cancel_left₀ _ hMℝ_det]
  have hdet_bound : Mℤ.det.natAbs ≤ Nat.factorial k * B ^ k := by
    rw [Matrix.det_apply]
    calc (∑ π : Equiv.Perm (Fin k), Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs
        ≤ ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs :=
            Int.natAbs_sum_le _ _
      _ ≤ ∑ _π : Equiv.Perm (Fin k), B ^ k := by
            refine Finset.sum_le_sum fun π _ => ?_
            have hsign : (Equiv.Perm.sign π • ∏ r : Fin k, Mℤ (π r) r).natAbs =
                (∏ r : Fin k, Mℤ (π r) r).natAbs := by
              rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
              rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
            rw [hsign, natAbs_finset_prod]
            calc ∏ r : Fin k, (Mℤ (π r) r).natAbs
                ≤ ∏ _r : Fin k, B := Finset.prod_le_prod
                    (fun r _ => hA_bd (σ (π r)) r)
              _ = B ^ k := by simp
      _ = Nat.factorial k * B ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hq_den : (xQ coord).den ≤ Nat.factorial k * B ^ k := by
    have hdvd : ((xQ coord).den : ℤ) ∣ Mℤ.det := Rat.den_dvd (Mℤ.cramer rhsℤ coord) Mℤ.det
    have hdvd_nat : (xQ coord).den ∣ Mℤ.det.natAbs := Int.ofNat_dvd_left.mp hdvd
    exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hMℤ_det) hdvd_nat) hdet_bound
  refine ⟨xQ, fun i => ?_, fun x hx => ?_, hq_den⟩
  · have hreal : ∑ j, (A i j : ℝ) * (xQ j : ℝ) ≤ (b i : ℝ) := by
      simp_rw [hxQ_val]; exact hxstarF.1 i
    exact_mod_cast hreal
  · rw [hxQ_val coord, hxstarF.2]; exact hx0min hx
end KintaliCramer
end

-- EndpointBisection
section
open Turing Computability ComplexityTheory StateTransition BitstringEncoding
namespace OMA.Helpers
theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)
theorem bitEncode_listBool_length (u : List Bool) :
    (bitEncode u).length = 3 * u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (delimit [b] ++ bitEncode u).length = 3 * (u.length + 1)
    rw [List.length_append, length_delimit, List.length_singleton, ih]; omega
theorem bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]
theorem isPolyTime_iter {α : Type} [BitstringEncoding α]
    (step : α → α) (hstep : IsPolyTime step) (S : Polynomial ℕ)
    (hbound : ∀ (u : List Bool) (x : α) (k : ℕ), k ≤ u.length →
      (bitEncode (step^[k] x)).length ≤ S.eval (bitEncode (u, x)).length) :
    IsPolyTime (fun p : List Bool × α => step^[p.1.length] p.2) := by
  let upd (p : (α × α) × Bool) := step p.1.2
  have hu : IsPolyTime upd := PolyTimeLib.isPolyTime_comp (f:=fun p : (α × α) × Bool => p.1.2) (g:=step)
    (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_fst PolyTimeLib.isPolyTime_snd) hstep
  have law (xs : List Bool) (x : α) : xs.foldl (fun y _ => step y) x = step^[xs.length] x := by
    induction xs generalizing x with
    | nil => rfl
    | cons b t ih => exact ih (step x)
  have fold := PolyTimeLib.isPolyTime_foldlCtx (init:=id) (step:=upd)
    isPolyTime_id hu (S.comp (2*Polynomial.X+1)) (by
      intro x done rem
      change (bitEncode (done.foldl (fun y _ => step y) x)).length ≤ _
      rw [law]
      apply (hbound (done++rem) x done.length (by simp)).trans
      rw [Polynomial.eval_comp]
      apply poly_mono
      simp only [bitEncode_pair_len,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat,Polynomial.eval_one]
      omega)
  have swap := PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_snd (α:=List Bool) (β:=α)) PolyTimeLib.isPolyTime_fst
  simpa only [upd,law,id_eq] using PolyTimeLib.isPolyTime_comp swap fold
theorem isPolyTime_ofSubtype_out {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : β → Prop} [DecidablePred P] (f : α → β) (hf : IsPolyTime f) (hP : ∀ x, P (f x)) :
    @IsPolyTime α (Subtype P) _ (BitstringEncoding.ofSubtype (p := P))
      (fun x => ⟨f x, hP x⟩) := by
  let _ : BitstringEncoding (Subtype P) := BitstringEncoding.ofSubtype (p := P)
  obtain ⟨Tf⟩ := hf
  exact ⟨{ tm := Tf.tm, inputAlphabet := Tf.inputAlphabet, outputAlphabet := Tf.outputAlphabet,
           time := Tf.time, outputsFun := Tf.outputsFun }⟩
theorem encodeNat_bit1 (n : ℕ) : encodeNat (2 * n + 1) = true :: encodeNat n := by
  have h1 : ∀ p : PosNum, ((PosNum.bit1 p : ℕ) : Num) = Num.pos (PosNum.bit1 p) := fun p => by
    simpa [PosNum.cast_to_num] using Num.of_to_nat (Num.pos p.bit1)
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    subst hn; rfl
  | pos p =>
    have hn : n = (p : ℕ) := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    have h2 : 2 * n + 1 = (PosNum.bit1 p : ℕ) := by
      rw [hn]; simp; omega
    simp only [encodeNat, h2, h1, h, encodeNum, encodePosNum]
theorem encodeNat_bit0 {n : ℕ} (hn : n ≠ 0) : encodeNat (2 * n) = false :: encodeNat n := by
  have h1 : ∀ p : PosNum, ((PosNum.bit0 p : ℕ) : Num) = Num.pos (PosNum.bit0 p) := fun p => by
    simpa [PosNum.cast_to_num] using Num.of_to_nat (Num.pos p.bit0)
  cases h : (n : Num) with
  | zero =>
    exfalso; apply hn
    have := congrArg (fun m : Num => (m : ℕ)) h
    simpa [Num.to_of_nat] using this
  | pos p =>
    have hn' : n = (p : ℕ) := by
      have := congrArg (fun m : Num => (m : ℕ)) h
      simpa [Num.to_of_nat] using this
    have h2 : 2 * n = (PosNum.bit0 p : ℕ) := by
      rw [hn']; simp; omega
    simp only [encodeNat, h2, h1, h, encodeNum, encodePosNum]
theorem length_encodeNat (n : ℕ) : (encodeNat n).length = n.size := by
  have hpos : ∀ p : PosNum, (encodePosNum p).length = p.natSize := by
    intro p; induction p <;> simp_all [encodePosNum, PosNum.natSize]
  have hnum : ∀ m : Num, (encodeNum m).length = m.natSize := by
    intro m; cases m with
    | zero => rfl
    | pos p => exact hpos p
  calc (encodeNat n).length = (n : Num).natSize := hnum (n : Num)
    _ = n.size := by rw [Num.natSize_to_nat, Num.to_of_nat]
theorem lt_two_pow_length_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [length_encodeNat]; exact Nat.lt_size_self n
theorem length_encodeNat_le {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  rw [length_encodeNat]; exact Nat.size_le.mpr h
abbrev CoprimePair : Type := { p : ℕ × ℕ // p.2 ≠ 0 ∧ Nat.Coprime p.1 p.2 }
instance instBitstringCoprimePair : BitstringEncoding CoprimePair :=
  BitstringEncoding.ofSubtype (p := fun p : ℕ × ℕ => p.2 ≠ 0 ∧ Nat.Coprime p.1 p.2)
theorem isPolyTime_coprimeToRat :
    IsPolyTime (fun p : CoprimePair => (p.val.1 : ℚ) / (p.val.2 : ℚ)) := by
  have div := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
    (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_fst (α:=ℕ) (β:=ℕ)) PolyTimeRatLib.isPolyTime_natToInt)
    PolyTimeLib.isPolyTime_snd) PolyTimeRatLib.isPolyTime_divIntRat
  apply PolyTimeRatLib.isPolyTime_of_bitEncode_eq_dom (enc:=fun p : CoprimePair => p.val) div
  · intro p; rfl
  · intro p; simp
theorem isPolyTime_natIsZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair isPolyTime_id (PolyTimeLib.isPolyTime_const 0)) PolyTimeRatLib.isPolyTime_eqNat
theorem isPolyTime_natDiv2 : IsPolyTime (fun n : ℕ => n / 2) := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair isPolyTime_id (PolyTimeLib.isPolyTime_const 2)) PolyTimeRatLib.isPolyTime_divNat
theorem isPolyTime_natMul2Add :
    IsPolyTime (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) := by
  have d := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 2)
    (PolyTimeLib.isPolyTime_fst (α:=ℕ) (β:=Bool))) PolyTimeLib.isPolyTime_mulNat
  exact PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair d
    (PolyTimeLib.isPolyTime_ite PolyTimeLib.isPolyTime_snd (PolyTimeLib.isPolyTime_const 1) (PolyTimeLib.isPolyTime_const 0))) PolyTimeLib.isPolyTime_addNat
theorem isPolyTime_unaryLen {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate (bitEncode x).length false) := by
  let skip (n : ℕ) : List Bool := if n=0 then [] else [false]
  have skipP : IsPolyTime skip := by
    change IsPolyTime (fun n => skip n)
    simpa only [skip,decide_eq_true_eq] using PolyTimeLib.isPolyTime_ite isPolyTime_natIsZero
      (PolyTimeLib.isPolyTime_const ([]:List Bool)) (PolyTimeLib.isPolyTime_const [false])
  have eqn (n : ℕ) : (List.range (n+1)).flatMap skip = List.replicate n false := by
    induction n with
    | zero => simp [skip]
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih]; simp [skip,List.replicate_succ']
  have ix := PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_unaryBitLenSucc (α:=α)) PolyTimeRatLib.isPolyTime_listIndices
  simpa only [List.length_replicate,eqn] using PolyTimeRatLib.isPolyTime_flatMapCtx ix
    (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd skipP)
theorem lt_two_pow_bitEncode_nat (n : ℕ) : n < 2 ^ (bitEncode n).length :=
  lt_two_pow_length_encodeNat n
theorem isPolyTime_boolOr : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h : (fun p : Bool × Bool => p.1 || p.2) = fun p => if p.1 then true else p.2 := by
    funext ⟨a, b⟩; cases a <;> rfl
  rw [h]
  exact PolyTimeLib.isPolyTime_ite PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_const true) PolyTimeLib.isPolyTime_snd
theorem isPolyTime_unarySucc : IsPolyTime (fun u : List Bool => false :: u) := by
  simpa [id] using PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const [false]) isPolyTime_id) PolyTimeLib.isPolyTime_append
def unaryMulStep (p : List Bool × List Bool) : List Bool × List Bool :=
  (p.1, p.1 ++ p.2)
theorem unaryMulStep_iter (k : ℕ) (v acc : List Bool) :
    (unaryMulStep^[k] (v, acc)).1 = v ∧
    (unaryMulStep^[k] (v, acc)).2.length = k * v.length + acc.length := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [unaryMulStep]
    obtain ⟨h1, h2⟩ := ih (v ++ acc)
    refine ⟨h1, ?_⟩
    rw [h2, List.length_append, Nat.succ_mul]; omega
theorem unaryMulStep_replicate (k m : ℕ) :
    (unaryMulStep^[k] (List.replicate m false, [])).2 = List.replicate (k * m) false := by
  suffices h : ∀ a, (unaryMulStep^[k] (List.replicate m false, List.replicate a false)).2 =
      List.replicate (k * m + a) false by
    simpa using h 0
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [Function.iterate_succ_apply]
    show (unaryMulStep^[k] (List.replicate m false, List.replicate m false ++ List.replicate a false)).2 = _
    rw [← List.replicate_add, ih (m + a)]
    congr 1; rw [Nat.succ_mul]; omega
theorem isPolyTime_uRepeat :
    IsPolyTime (fun p : List Bool × List Bool => (unaryMulStep^[p.1.length] (p.2, [])).2) := by
  have hstep : IsPolyTime unaryMulStep :=
    PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst PolyTimeLib.isPolyTime_append
  have hiter : IsPolyTime (fun q : List Bool × (List Bool × List Bool) =>
      unaryMulStep^[q.1.length] q.2) := by
    refine isPolyTime_iter unaryMulStep hstep (3 * Polynomial.X * Polynomial.X + 4 * Polynomial.X + 4)
      (fun u ⟨v, acc⟩ k hk => ?_)
    obtain ⟨h1, h2⟩ := unaryMulStep_iter k v acc
    rw [bitEncode_pair_len, h1, bitEncode_listBool_length, bitEncode_listBool_length, h2]
    set L := (bitEncode (u, (v, acc))).length
    have hL : L = 2 * (3 * u.length) + 1 + (2 * (3 * v.length) + 1 + 3 * acc.length) := by
      dsimp only [L]
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length,
        bitEncode_listBool_length, bitEncode_listBool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hkv : k * v.length ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
    have h3L : 3 * L * L = 3 * (L * L) := by ring
    omega
  exact PolyTimeLib.isPolyTime_comp
    (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_snd (PolyTimeLib.isPolyTime_const [])))
      hiter)
    PolyTimeLib.isPolyTime_snd
theorem isPolyTime_polyUnary {α : Type} [BitstringEncoding α] (p : Polynomial ℕ) :
    IsPolyTime (fun x : α => List.replicate (p.eval (bitEncode x).length) false) := by
  have hpow : ∀ n : ℕ, IsPolyTime (fun x : α => List.replicate ((bitEncode x).length ^ n) false) := by
    intro n; induction n with
    | zero => simpa using (PolyTimeLib.isPolyTime_const (α := α) [false])
    | succ n ih =>
      have hfn : (fun x : α => List.replicate ((bitEncode x).length ^ (n + 1)) false) =
          fun x => (unaryMulStep^[(List.replicate ((bitEncode x).length ^ n) false).length]
            (List.replicate (bitEncode x).length false, [])).2 := by
        funext x
        rw [List.length_replicate, unaryMulStep_replicate, pow_succ]
      rw [hfn]
      simpa using PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair ih isPolyTime_unaryLen) isPolyTime_uRepeat
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfn : (fun x : α => List.replicate ((p + q).eval (bitEncode x).length) false) =
        fun x => List.replicate (p.eval (bitEncode x).length) false ++
          List.replicate (q.eval (bitEncode x).length) false := by
      funext x; rw [Polynomial.eval_add, List.replicate_add]
    rw [hfn]
    exact PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hp hq) PolyTimeLib.isPolyTime_append
  | monomial n c =>
    have hfn : (fun x : α => List.replicate ((Polynomial.monomial n c).eval (bitEncode x).length) false) =
        fun x => (unaryMulStep^[(List.replicate c false).length]
          (List.replicate ((bitEncode x).length ^ n) false, [])).2 := by
      funext x
      rw [Polynomial.eval_monomial, List.length_replicate, unaryMulStep_replicate]
    rw [hfn]
    simpa using PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const (List.replicate c false)) (hpow n))
      isPolyTime_uRepeat
def natDivMod (p : ℕ × ℕ) : ℕ × ℕ :=
  if decide (p.2 = 0) then (0, p.1) else (p.1 / p.2, p.1 % p.2)
theorem isPolyTime_natDivMod : IsPolyTime natDivMod := by
  change IsPolyTime (fun p => natDivMod p)
  have h := PolyTimeLib.isPolyTime_pair PolyTimeRatLib.isPolyTime_divNat PolyTimeRatLib.isPolyTime_modNat
  simpa only [natDivMod,decide_eq_true_eq] using PolyTimeLib.isPolyTime_ite
    (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd isPolyTime_natIsZero)
    (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0) PolyTimeLib.isPolyTime_fst) h
section SearchAndCF
variable {α : Type} [BitstringEncoding α]
theorem coprime_odd_pow2 (a k : ℕ) : Nat.Coprime (2 * a + 1) (2 ^ k) :=
  Nat.Coprime.pow_right k (by
    rw [Nat.coprime_comm]
    exact Nat.coprime_two_left.mpr ⟨a, rfl⟩)
def bsIntStep (dec : α × ℚ → Bool) (s : α × (ℕ × ℕ)) : α × (ℕ × ℕ) :=
  let cand := s.2.1 + s.2.2
  if dec (s.1, (cand : ℚ)) then (s.1, (cand, s.2.2 / 2)) else (s.1, (s.2.1, s.2.2 / 2))
omit [BitstringEncoding α] in
theorem bsIntStep_bound (dec : α × ℚ → Bool) (k : ℕ) (x : α) (a step : ℕ) :
    ((bsIntStep dec)^[k] (x, (a, step))).1 = x ∧
    ((bsIntStep dec)^[k] (x, (a, step))).2.2 ≤ step ∧
    ((bsIntStep dec)^[k] (x, (a, step))).2.1 + 2 * ((bsIntStep dec)^[k] (x, (a, step))).2.2 ≤
      a + 2 * step := by
  induction k generalizing a step with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : dec (x, ((a + step : ℕ) : ℚ)) = true
    · have hs : bsIntStep dec (x, (a, step)) = (x, (a + step, step / 2)) := by
        simp only [bsIntStep, h, ↓reduceIte]
      rw [hs]
      obtain ⟨h1, h2, h3⟩ := ih (a + step) (step / 2)
      refine ⟨h1, le_trans h2 (Nat.div_le_self step 2), by omega⟩
    · have hf : dec (x, ((a + step : ℕ) : ℚ)) = false := by cases h' : dec (x, ((a + step : ℕ) : ℚ)) <;> simp_all
      have hs : bsIntStep dec (x, (a, step)) = (x, (a, step / 2)) := by
        simp only [bsIntStep, hf, Bool.false_eq_true, ↓reduceIte]
      rw [hs]
      obtain ⟨h1, h2, h3⟩ := ih a (step / 2)
      refine ⟨h1, le_trans h2 (Nat.div_le_self step 2), by omega⟩
theorem isPolyTime_bsIntIter (dec : α × ℚ → Bool) (hdec : IsPolyTime dec) :
    IsPolyTime (fun p : List Bool × (α × (ℕ × ℕ)) => (bsIntStep dec)^[p.1.length] p.2) := by
  have hstep : IsPolyTime (bsIntStep dec) := by
    have hcand : IsPolyTime (fun s : α × (ℕ × ℕ) => s.2.1 + s.2.2) :=
      PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_addNat
    have hcop : IsPolyTime (fun s : α × (ℕ × ℕ) =>
        (⟨(s.2.1 + s.2.2, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun s : α × (ℕ × ℕ) => (s.2.1 + s.2.2, 1))
        (PolyTimeLib.isPolyTime_pair hcand (PolyTimeLib.isPolyTime_const 1))
        (fun s => ⟨one_ne_zero, Nat.coprime_one_right _⟩)
    have hrat : IsPolyTime (fun s : α × (ℕ × ℕ) => ((s.2.1 + s.2.2 : ℕ) : ℚ)) := by
      have hfn : (fun s : α × (ℕ × ℕ) => ((s.2.1 + s.2.2 : ℕ) : ℚ)) =
          fun s => ((⟨(s.2.1 + s.2.2, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.1 : ℚ) /
            ((⟨(s.2.1 + s.2.2, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.2 : ℚ) := by
        funext s; simp
      rw [hfn]
      exact PolyTimeLib.isPolyTime_comp hcop isPolyTime_coprimeToRat
    have hcond : IsPolyTime (fun s : α × (ℕ × ℕ) => dec (s.1, ((s.2.1 + s.2.2 : ℕ) : ℚ))) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst hrat) hdec
    have hdiv : IsPolyTime (fun s : α × (ℕ × ℕ) => s.2.2 / 2) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_snd) isPolyTime_natDiv2
    exact PolyTimeLib.isPolyTime_ite hcond
      (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair hcand hdiv))
      (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst) hdiv))
  refine isPolyTime_iter (bsIntStep dec) hstep (4 * Polynomial.X + 8) (fun u ⟨x, a, step⟩ k _ => ?_)
  obtain ⟨h1, h2, h3⟩ := bsIntStep_bound dec k x a step
  set st := (bsIntStep dec)^[k] (x, (a, step))
  have hstep_len : (bitEncode st.2.2).length ≤ (bitEncode step).length :=
    length_encodeNat_le (lt_of_le_of_lt h2 (lt_two_pow_length_encodeNat step))
  have ha_len : (bitEncode st.2.1).length ≤ max (bitEncode a).length ((bitEncode step).length + 1) + 1 := by
    have hlt_a : a < 2 ^ (bitEncode a).length := lt_two_pow_bitEncode_nat a
    have hlt_s : 2 * step < 2 ^ ((bitEncode step).length + 1) := by
      rw [pow_succ]; have := lt_two_pow_bitEncode_nat step; omega
    have hm1 : 2 ^ (bitEncode a).length ≤ 2 ^ max (bitEncode a).length ((bitEncode step).length + 1) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hm2 : 2 ^ ((bitEncode step).length + 1) ≤
        2 ^ max (bitEncode a).length ((bitEncode step).length + 1) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h3' : st.2.1 + 2 * st.2.2 ≤ a + 2 * step := h3
    have hlt : st.2.1 < 2 ^ (max (bitEncode a).length ((bitEncode step).length + 1) + 1) := by
      rw [pow_succ]; omega
    exact length_encodeNat_le hlt
  have hL : (bitEncode (u, (x, (a, step)))).length =
      2 * (3 * u.length) + 1 + (2 * (bitEncode x).length + 1 +
        (2 * (bitEncode a).length + 1 + (bitEncode step).length)) := by
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
  have hst_len : (bitEncode st).length =
      2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + (bitEncode st.2.2).length) := by
    rw [bitEncode_pair_len, bitEncode_pair_len]
  have h1' : st.1 = x := h1
  change (bitEncode st).length ≤ _
  rw [hst_len, h1']
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
omit [BitstringEncoding α] in
theorem bsIntStep_spec (dec : α × ℚ → Bool) (x : α) (q : ℚ) (B : ℕ)
    (hq0 : 0 ≤ q) (hqM : q < ((2 ^ B : ℕ) : ℚ))
    (hor : ∀ lam : ℚ, 0 ≤ lam → lam ≤ ((2 ^ B : ℕ) : ℚ) → (dec (x, lam) = true ↔ lam ≤ q)) :
    ∀ k ≤ B,
      let st := (bsIntStep dec)^[k] (x, (0, 2 ^ B / 2))
      st.1 = x ∧
      st.2.1 + 2 ^ (B - k) ≤ 2 ^ B ∧
      (st.2.1 : ℚ) ≤ q ∧
      q < ((st.2.1 + 2 ^ (B - k) : ℕ) : ℚ) ∧
      (k < B → st.2.2 = 2 ^ (B - 1 - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, zero_add, Nat.cast_zero]
    refine ⟨trivial, le_rfl, hq0, hqM, fun hB => ?_⟩
    have hpow : 2 ^ B = 2 ^ (B - 1) * 2 := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ]
    rw [hpow, Nat.mul_div_cancel _ (by omega)]
  | succ k ih =>
    intro hk
    obtain ⟨hx, hle, hlo, hhi, hstep_eq⟩ := ih (by omega)
    have hltB : k < B := by omega
    have hs_eq : ((bsIntStep dec)^[k] (x, (0, 2 ^ B / 2))).2.2 = 2 ^ (B - 1 - k) := hstep_eq hltB
    set st := (bsIntStep dec)^[k] (x, (0, 2 ^ B / 2))
    have hpow2 : 2 ^ (B - k) = 2 ^ (B - 1 - k) + 2 ^ (B - 1 - k) := by
      have hexp : B - k = (B - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]; ring
    have hnext_exp : B - (k + 1) = B - 1 - k := by omega
    have hcand_le : st.2.1 + 2 ^ (B - 1 - k) ≤ 2 ^ B := by omega
    have hcand_le_q : ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ) ≤ ((2 ^ B : ℕ) : ℚ) := by
      exact_mod_cast hcand_le
    have hdiv_step : (2 ^ (B - 1 - k)) / 2 = if k + 1 < B then 2 ^ (B - 1 - (k + 1)) else 0 := by
      split_ifs with hlt
      · have hexp : B - 1 - k = (B - 1 - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ, Nat.mul_div_cancel _ (by omega)]
      · have heq0 : B - 1 - k = 0 := by omega
        rw [heq0]; rfl
    rw [Function.iterate_succ_apply']
    change let st' := bsIntStep dec st; _
    by_cases hdec_t : dec (x, ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ)) = true
    · have hst' : bsIntStep dec st = (x, (st.2.1 + 2 ^ (B - 1 - k), 2 ^ (B - 1 - k) / 2)) := by
        simp only [bsIntStep, hx, hs_eq, hdec_t, ↓reduceIte]
      have hq_ge : ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ) ≤ q :=
        (hor _ (Nat.cast_nonneg _) hcand_le_q).mp hdec_t
      dsimp only
      rw [hst', hnext_exp]
      refine ⟨rfl, by dsimp only; omega, hq_ge, ?_, fun hlt => by rw [hdiv_step, ite_eq_left hlt]⟩
      dsimp only
      rw [show st.2.1 + 2 ^ (B - 1 - k) + 2 ^ (B - 1 - k) = st.2.1 + 2 ^ (B - k) by rw [hpow2]; ring]
      exact hhi
    · have hdec_f : dec (x, ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ)) = false := by
        cases h' : dec (x, ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ)) <;> simp_all
      have hst' : bsIntStep dec st = (x, (st.2.1, 2 ^ (B - 1 - k) / 2)) := by
        simp only [bsIntStep, hx, hs_eq, hdec_f, Bool.false_eq_true, ↓reduceIte]
      have hq_lt : q < ((st.2.1 + 2 ^ (B - 1 - k) : ℕ) : ℚ) := by
        by_contra hnot
        push Not at hnot
        exact hdec_t ((hor _ (Nat.cast_nonneg _) hcand_le_q).mpr hnot)
      dsimp only
      rw [hst', hnext_exp]
      exact ⟨rfl, by omega, hlo, hq_lt, fun hlt => by rw [hdiv_step, ite_eq_left hlt]⟩
def bsFracStep (dec : α × ℚ → Bool) (s : α × (ℕ × List Bool)) : α × (ℕ × List Bool) :=
  let lam : ℚ := ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ)
  (s.1, (2 * s.2.1 + if dec (s.1, lam) then 1 else 0, false :: s.2.2))
omit [BitstringEncoding α] in
theorem bsFracStep_bound (dec : α × ℚ → Bool) (k : ℕ) (x : α) (a : ℕ) (ud : List Bool) :
    ((bsFracStep dec)^[k] (x, (a, ud))).1 = x ∧
    ((bsFracStep dec)^[k] (x, (a, ud))).2.2.length = ud.length + k ∧
    (bitEncode ((bsFracStep dec)^[k] (x, (a, ud))).2.1).length ≤ (bitEncode a).length + k := by
  induction k generalizing a ud with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set b := dec (x, ((2 * a + 1 : ℕ) : ℚ) / ((2 ^ ud.length : ℕ) : ℚ))
    have hs : bsFracStep dec (x, (a, ud)) = (x, (2 * a + if b then 1 else 0, false :: ud)) := rfl
    rw [hs]
    obtain ⟨h1, h2, h3⟩ := ih (2 * a + if b then 1 else 0) (false :: ud)
    have halen : (bitEncode (2 * a + if b then 1 else 0)).length ≤ (bitEncode a).length + 1 := by
      cases b with
      | true =>
        change (encodeNat (2 * a + 1)).length ≤ (encodeNat a).length + 1
        rw [encodeNat_bit1, List.length_cons]
      | false =>
        by_cases ha : a = 0
        · subst ha; simp [PolyTimeLib.bitEncode_nat_eq, PolyTimeLib.encodeNat_zero]
        · change (encodeNat (2 * a)).length ≤ (encodeNat a).length + 1
          rw [encodeNat_bit0 ha, List.length_cons]
    refine ⟨h1, by rw [h2, List.length_cons]; omega, by omega⟩
theorem isPolyTime_bsFracIter (dec : α × ℚ → Bool) (hdec : IsPolyTime dec) :
    IsPolyTime (fun p : List Bool × (α × (ℕ × List Bool)) => (bsFracStep dec)^[p.1.length] p.2) := by
  have hstep : IsPolyTime (bsFracStep dec) := by
    have hnum : IsPolyTime (fun s : α × (ℕ × List Bool) => 2 * s.2.1 + 1) := by
      have h : (fun s : α × (ℕ × List Bool) => 2 * s.2.1 + 1) =
          fun s => 2 * s.2.1 + if true then 1 else 0 := rfl
      rw [h]
      simpa using PolyTimeLib.isPolyTime_comp
        (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst) (PolyTimeLib.isPolyTime_const true))
        isPolyTime_natMul2Add
    have hden : IsPolyTime (fun s : α × (ℕ × List Bool) => 2 ^ s.2.2.length) :=
      PolyTimeLib.isPolyTime_comp (f := fun s : α × (ℕ × List Bool) => s.2.2) (g := fun u : List Bool => 2 ^ u.length)
        (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_snd) PolyTimeLib.isPolyTime_pow2Len
    have hcop : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        (⟨(2 * s.2.1 + 1, 2 ^ s.2.2.length), by positivity,
          coprime_odd_pow2 s.2.1 s.2.2.length⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun s : α × (ℕ × List Bool) => (2 * s.2.1 + 1, 2 ^ s.2.2.length))
        (PolyTimeLib.isPolyTime_pair hnum hden)
        (fun s => ⟨by positivity, coprime_odd_pow2 s.2.1 s.2.2.length⟩)
    have hlam : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ)) :=
      PolyTimeLib.isPolyTime_comp hcop isPolyTime_coprimeToRat
    have hans : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        dec (s.1, ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ))) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst hlam) hdec
    have hna : IsPolyTime (fun s : α × (ℕ × List Bool) =>
        2 * s.2.1 + if dec (s.1, ((2 * s.2.1 + 1 : ℕ) : ℚ) / ((2 ^ s.2.2.length : ℕ) : ℚ))
          then 1 else 0) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst) hans)
        isPolyTime_natMul2Add
    have hnu : IsPolyTime (fun s : α × (ℕ × List Bool) => false :: s.2.2) :=
      PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_snd) isPolyTime_unarySucc
    exact PolyTimeLib.isPolyTime_pair PolyTimeLib.isPolyTime_fst (PolyTimeLib.isPolyTime_pair hna hnu)
  refine isPolyTime_iter (bsFracStep dec) hstep (6 * Polynomial.X + 8) (fun u ⟨x, a, ud⟩ k hk => ?_)
  obtain ⟨h1, h2, h3⟩ := bsFracStep_bound dec k x a ud
  set st := (bsFracStep dec)^[k] (x, (a, ud))
  have hL : (bitEncode (u, (x, (a, ud)))).length =
      2 * (3 * u.length) + 1 + (2 * (bitEncode x).length + 1 +
        (2 * (bitEncode a).length + 1 + 3 * ud.length)) := by
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
      bitEncode_listBool_length, bitEncode_listBool_length]
  have hst_len : (bitEncode st).length =
      2 * (bitEncode st.1).length + 1 + (2 * (bitEncode st.2.1).length + 1 + 3 * st.2.2.length) := by
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_length]
  have h1' : st.1 = x := h1
  have h2' : st.2.2.length = ud.length + k := h2
  have h3' : (bitEncode st.2.1).length ≤ (bitEncode a).length + k := h3
  change (bitEncode st).length ≤ _
  rw [hst_len, h1', h2']
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
omit [BitstringEncoding α] in
theorem bsFracStep_spec (dec : α × ℚ → Bool) (x : α) (q : ℚ) (B a0 : ℕ)
    (ha0_lt : a0 < 2 ^ B) (hlo0 : (a0 : ℚ) ≤ q) (hhi0 : q < ((a0 + 1 : ℕ) : ℚ))
    (hor : ∀ lam : ℚ, 0 ≤ lam → lam ≤ ((2 ^ B : ℕ) : ℚ) → (dec (x, lam) = true ↔ lam ≤ q)) :
    ∀ k : ℕ,
      let st := (bsFracStep dec)^[k] (x, (a0, [false]))
      st.1 = x ∧
      st.2.2.length = k + 1 ∧
      st.2.1 < 2 ^ (B + k) ∧
      (st.2.1 : ℚ) / ((2 ^ k : ℕ) : ℚ) ≤ q ∧
      q < ((st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
  intro k
  induction k with
  | zero =>
    dsimp only
    simp only [Function.iterate_zero, id_eq, List.length_singleton, pow_zero, Nat.cast_one, div_one,
      Nat.add_zero]
    exact ⟨trivial, trivial, ha0_lt, hlo0, hhi0⟩
  | succ k ih =>
    obtain ⟨hx, hud, hlt, hlo, hhi⟩ := ih
    set st := (bsFracStep dec)^[k] (x, (a0, [false]))
    set lam : ℚ := ((2 * st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ)
    have hlam0 : 0 ≤ lam := by positivity
    have hlamM : lam ≤ ((2 ^ B : ℕ) : ℚ) := by
      have hnum_le : 2 * st.2.1 + 1 ≤ 2 ^ B * 2 ^ (k + 1) := by
        rw [← pow_add, show B + (k + 1) = (B + k) + 1 by omega, pow_succ]; omega
      have hpos : (0 : ℚ) < ((2 ^ (k + 1) : ℕ) : ℚ) := by positivity
      rw [div_le_iff₀ hpos]
      exact_mod_cast hnum_le
    rw [Function.iterate_succ_apply']
    change let st' := bsFracStep dec st; _
    have hstep_lam : ((2 * st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ st.2.2.length : ℕ) : ℚ) = lam := by
      rw [hud]
    have hpow_q : ((2 ^ (k + 1) : ℕ) : ℚ) = 2 * ((2 ^ k : ℕ) : ℚ) := by
      push_cast; rw [pow_succ]; ring
    by_cases hdec_t : dec (x, lam) = true
    · have hst' : bsFracStep dec st = (x, (2 * st.2.1 + 1, false :: st.2.2)) := by
        simp only [bsFracStep, hx, hstep_lam, hdec_t, ↓reduceIte]
      have hq_ge : lam ≤ q := (hor lam hlam0 hlamM).mp hdec_t
      dsimp only
      rw [hst']
      refine ⟨rfl, by rw [List.length_cons, hud], ?_, hq_ge, ?_⟩
      · dsimp only
        have hlt' : st.2.1 < 2 ^ (B + k) := hlt
        rw [show B + (k + 1) = (B + k) + 1 by omega, pow_succ]; omega
      · have heq_hi : (((2 * st.2.1 + 1 + 1 : ℕ) : ℚ)) / ((2 ^ (k + 1) : ℕ) : ℚ) =
            ((st.2.1 + 1 : ℕ) : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
          rw [hpow_q]; push_cast; ring
        rw [heq_hi]; exact hhi
    · have hdec_f : dec (x, lam) = false := by cases h' : dec (x, lam) <;> simp_all
      have hst' : bsFracStep dec st = (x, (2 * st.2.1, false :: st.2.2)) := by
        simp only [bsFracStep, hx, hstep_lam, hdec_f, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hq_lt : q < lam := by
        by_contra hnot; push Not at hnot
        exact hdec_t ((hor lam hlam0 hlamM).mpr hnot)
      dsimp only
      rw [hst']
      refine ⟨rfl, by rw [List.length_cons, hud], ?_, ?_, hq_lt⟩
      · dsimp only
        have hlt' : st.2.1 < 2 ^ (B + k) := hlt
        rw [show B + (k + 1) = (B + k) + 1 by omega, pow_succ]; omega
      · have heq_lo : ((2 * st.2.1 : ℕ) : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) =
            (st.2.1 : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
          rw [hpow_q]; push_cast; ring
        rw [heq_lo]; exact hlo
abbrev CFState : Type := Bool × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
abbrev cfDone (s : CFState) : Bool := s.1
abbrev cfR0 (s : CFState) : ℕ := s.2.1
abbrev cfR1 (s : CFState) : ℕ := s.2.2.1
abbrev cfPp (s : CFState) : ℕ := s.2.2.2.1
abbrev cfPc (s : CFState) : ℕ := s.2.2.2.2.1
abbrev cfQp (s : CFState) : ℕ := s.2.2.2.2.2.1
abbrev cfQc (s : CFState) : ℕ := s.2.2.2.2.2.2.1
abbrev cfM (s : CFState) : ℕ := s.2.2.2.2.2.2.2
def cfStep (s : CFState) : CFState :=
  if (cfDone s || decide (cfR1 s = 0)) then
    (true, (cfR0 s, (cfR1 s, (cfPp s, (cfPc s, (cfQp s, (cfQc s, cfM s)))))))
  else
    let dm := natDivMod (cfR0 s, cfR1 s)
    let t := dm.1
    let rn := dm.2
    let pn := t * cfPc s + cfPp s
    let qn := t * cfQc s + cfQp s
    if decide (qn ≤ cfM s) then
      (false, (cfR1 s, (rn, (cfPc s, (pn, (cfQc s, (qn, cfM s)))))))
    else
      (true, (cfR0 s, (cfR1 s, (cfPp s, (cfPc s, (cfQp s, (cfQc s, cfM s)))))))
theorem cfStep_universal_bound (k : ℕ) (s : CFState) :
    let sk := cfStep^[k] s
    cfM sk = cfM s ∧
    max (cfR0 sk) (cfR1 sk) ≤ max (cfR0 s) (cfR1 s) ∧
    cfQc sk ≤ max (cfQc s) (cfM s) ∧
    cfQp sk ≤ max (cfQp s) (max (cfQc s) (cfM s)) ∧
    cfPc sk * cfR0 sk + cfPp sk * cfR1 sk = cfPc s * cfR0 s + cfPp s * cfR1 s ∧
    cfPc sk ≤ max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s) ∧
    cfPp sk ≤ max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s) := by
  induction k with
  | zero =>
    dsimp only
    simp only [Function.iterate_zero, id_eq]
    exact ⟨trivial, le_rfl, le_max_left _ _, le_max_left _ _, trivial, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨hM, hR, hQc, hQp, hE, hPc, hPp⟩ := ih
    set sk := cfStep^[k] s
    rw [Function.iterate_succ_apply']
    change let sk' := cfStep sk; _
    by_cases hstop : cfDone sk || decide (cfR1 sk = 0)
    · have hsk' : cfStep sk =
          (true, (cfR0 sk, (cfR1 sk, (cfPp sk, (cfPc sk, (cfQp sk, (cfQc sk, cfM sk))))))) := by
        simp [cfStep, hstop]
      dsimp only
      rw [hsk']
      exact ⟨hM, hR, hQc, hQp, hE, hPc, hPp⟩
    · have hr1_ne : cfR1 sk ≠ 0 := by
        intro hz
        have : (cfDone sk || decide (cfR1 sk = 0)) = true := by simp [hz]
        exact hstop this
      have hdm : natDivMod (cfR0 sk, cfR1 sk) = (cfR0 sk / cfR1 sk, cfR0 sk % cfR1 sk) := by
        simp [natDivMod, hr1_ne]
      set t := cfR0 sk / cfR1 sk
      set rn := cfR0 sk % cfR1 sk
      set pn := t * cfPc sk + cfPp sk
      set qn := t * cfQc sk + cfQp sk
      by_cases hqle : qn ≤ cfM sk
      · have hsk' : cfStep sk = (false, (cfR1 sk, (rn, (cfPc sk, (pn, (cfQc sk, (qn, cfM sk))))))) := by
          simp only [cfStep, hstop, Bool.false_eq_true, ↓reduceIte, hdm, decide_eq_true hqle, t, rn, pn, qn]
        dsimp only
        rw [hsk']
        have hrn_lt : rn < cfR1 sk := Nat.mod_lt _ (Nat.pos_of_ne_zero hr1_ne)
        have hE' : pn * cfR1 sk + cfPc sk * rn = cfPc sk * cfR0 sk + cfPp sk * cfR1 sk := by
          have hdiv : cfR1 sk * t + rn = cfR0 sk := Nat.div_add_mod (cfR0 sk) (cfR1 sk)
          calc pn * cfR1 sk + cfPc sk * rn
              = (t * cfPc sk + cfPp sk) * cfR1 sk + cfPc sk * rn := rfl
            _ = cfPc sk * (cfR1 sk * t + rn) + cfPp sk * cfR1 sk := by ring
            _ = cfPc sk * cfR0 sk + cfPp sk * cfR1 sk := by rw [hdiv]
        have hpn_le : pn ≤ pn * cfR1 sk := Nat.le_mul_of_pos_right pn (Nat.pos_of_ne_zero hr1_ne)
        refine ⟨hM, ?_, ?_, ?_, hE'.trans hE, ?_, hPc⟩
        · simp only [cfR0, cfR1]
          have h1 : cfR1 sk ≤ max (cfR0 s) (cfR1 s) := le_trans (le_max_right _ _) hR
          exact max_le h1 (le_trans (le_of_lt hrn_lt) h1)
        · simp only [cfQc]; exact le_trans hqle (by rw [hM]; exact le_max_right _ _)
        · simp only [cfQp]; exact le_trans hQc (le_max_right _ _)
        · change pn ≤ max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s)
          have hE_tot : pn * cfR1 sk + cfPc sk * rn = cfPc s * cfR0 s + cfPp s * cfR1 s := hE'.trans hE
          omega
      · have hsk' : cfStep sk =
            (true, (cfR0 sk, (cfR1 sk, (cfPp sk, (cfPc sk, (cfQp sk, (cfQc sk, cfM sk))))))) := by
          simp [cfStep, hstop, hdm, hqle, t, rn, qn]
        dsimp only
        rw [hsk']
        exact ⟨hM, hR, hQc, hQp, hE, hPc, hPp⟩
theorem isPolyTime_cfDone : IsPolyTime cfDone :=
  PolyTimeLib.isPolyTime_fst (α := Bool) (β := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
theorem isPolyTime_cfT1 : IsPolyTime (fun s : CFState => s.2) := PolyTimeLib.isPolyTime_snd
theorem isPolyTime_cfR0 : IsPolyTime cfR0 :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2) (g := Prod.fst) isPolyTime_cfT1 PolyTimeLib.isPolyTime_fst
theorem isPolyTime_cfT2 : IsPolyTime (fun s : CFState => s.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2) (g := Prod.snd) isPolyTime_cfT1 PolyTimeLib.isPolyTime_snd
theorem isPolyTime_cfR1 : IsPolyTime cfR1 :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2) (g := Prod.fst) isPolyTime_cfT2 PolyTimeLib.isPolyTime_fst
theorem isPolyTime_cfT3 : IsPolyTime (fun s : CFState => s.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2) (g := Prod.snd) isPolyTime_cfT2 PolyTimeLib.isPolyTime_snd
theorem isPolyTime_cfPp : IsPolyTime cfPp :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2) (g := Prod.fst) isPolyTime_cfT3 PolyTimeLib.isPolyTime_fst
theorem isPolyTime_cfT4 : IsPolyTime (fun s : CFState => s.2.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2) (g := Prod.snd) isPolyTime_cfT3 PolyTimeLib.isPolyTime_snd
theorem isPolyTime_cfPc : IsPolyTime cfPc :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2) (g := Prod.fst) isPolyTime_cfT4 PolyTimeLib.isPolyTime_fst
theorem isPolyTime_cfT5 : IsPolyTime (fun s : CFState => s.2.2.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2) (g := Prod.snd) isPolyTime_cfT4 PolyTimeLib.isPolyTime_snd
theorem isPolyTime_cfQp : IsPolyTime cfQp :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2) (g := Prod.fst) isPolyTime_cfT5 PolyTimeLib.isPolyTime_fst
theorem isPolyTime_cfT6 : IsPolyTime (fun s : CFState => s.2.2.2.2.2.2) :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2) (g := Prod.snd) isPolyTime_cfT5 PolyTimeLib.isPolyTime_snd
theorem isPolyTime_cfQc : IsPolyTime cfQc :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2.2) (g := Prod.fst) isPolyTime_cfT6 PolyTimeLib.isPolyTime_fst
theorem isPolyTime_cfM : IsPolyTime cfM :=
  PolyTimeLib.isPolyTime_comp (f := fun s : CFState => s.2.2.2.2.2.2) (g := Prod.snd) isPolyTime_cfT6 PolyTimeLib.isPolyTime_snd
theorem isPolyTime_cfStep : IsPolyTime cfStep := by
  have hDone := isPolyTime_cfDone
  have hR0 := isPolyTime_cfR0
  have hR1 := isPolyTime_cfR1
  have hPp := isPolyTime_cfPp
  have hPc := isPolyTime_cfPc
  have hQp := isPolyTime_cfQp
  have hQc := isPolyTime_cfQc
  have hM := isPolyTime_cfM
  have hStop : IsPolyTime (fun s : CFState => cfDone s || decide (cfR1 s = 0)) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hDone (PolyTimeLib.isPolyTime_comp hR1 isPolyTime_natIsZero)) isPolyTime_boolOr
  have hFreeze : IsPolyTime (fun s : CFState =>
      (true, (cfR0 s, (cfR1 s, (cfPp s, (cfPc s, (cfQp s, (cfQc s, cfM s)))))))) :=
    PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const true) PolyTimeLib.isPolyTime_snd
  have hDM : IsPolyTime (fun s : CFState => natDivMod (cfR0 s, cfR1 s)) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hR0 hR1) isPolyTime_natDivMod
  have hT : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).1) :=
    PolyTimeLib.isPolyTime_comp hDM PolyTimeLib.isPolyTime_fst
  have hRn : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).2) :=
    PolyTimeLib.isPolyTime_comp hDM PolyTimeLib.isPolyTime_snd
  have hPn : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).1 * cfPc s + cfPp s) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hT hPc) PolyTimeLib.isPolyTime_mulNat) hPp)
      PolyTimeLib.isPolyTime_addNat
  have hQn : IsPolyTime (fun s : CFState => (natDivMod (cfR0 s, cfR1 s)).1 * cfQc s + cfQp s) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hT hQc) PolyTimeLib.isPolyTime_mulNat) hQp)
      PolyTimeLib.isPolyTime_addNat
  have hQle : IsPolyTime (fun s : CFState =>
      decide ((natDivMod (cfR0 s, cfR1 s)).1 * cfQc s + cfQp s ≤ cfM s)) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair hQn hM) PolyTimeLib.isPolyTime_leNat
  have hAdv : IsPolyTime (fun s : CFState =>
      (false, (cfR1 s, ((natDivMod (cfR0 s, cfR1 s)).2, (cfPc s,
        ((natDivMod (cfR0 s, cfR1 s)).1 * cfPc s + cfPp s, (cfQc s,
          ((natDivMod (cfR0 s, cfR1 s)).1 * cfQc s + cfQp s, cfM s)))))))) :=
    PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const false)
      (PolyTimeLib.isPolyTime_pair hR1 (PolyTimeLib.isPolyTime_pair hRn (PolyTimeLib.isPolyTime_pair hPc
        (PolyTimeLib.isPolyTime_pair hPn (PolyTimeLib.isPolyTime_pair hQc (PolyTimeLib.isPolyTime_pair hQn hM))))))
  exact PolyTimeLib.isPolyTime_ite hStop hFreeze (PolyTimeLib.isPolyTime_ite hQle hAdv hFreeze)
theorem isPolyTime_cfIter :
    IsPolyTime (fun p : List Bool × CFState => cfStep^[p.1.length] p.2) := by
  refine isPolyTime_iter cfStep isPolyTime_cfStep (32 * Polynomial.X + 40) (fun u s k _ => ?_)
  obtain ⟨hM, hR, hQc, hQp, _, hPc, hPp⟩ := cfStep_universal_bound k s
  set sk := cfStep^[k] s
  have hLs : (bitEncode s).length =
      2 * 1 + 1 + (2 * (bitEncode (cfR0 s)).length + 1 +
        (2 * (bitEncode (cfR1 s)).length + 1 +
          (2 * (bitEncode (cfPp s)).length + 1 +
            (2 * (bitEncode (cfPc s)).length + 1 +
              (2 * (bitEncode (cfQp s)).length + 1 +
                (2 * (bitEncode (cfQc s)).length + 1 + (bitEncode (cfM s)).length)))))) := by
    simp only [cfR0, cfR1, cfPp, cfPc, cfQp, cfQc, cfM]
    repeat rw [bitEncode_pair_len]
    rfl
  have hL : (bitEncode (u, s)).length = 2 * (3 * u.length) + 1 + (bitEncode s).length := by
    rw [bitEncode_pair_len, bitEncode_listBool_length]
  have hlen_le_of : ∀ {x y : ℕ}, x ≤ y → (bitEncode x).length ≤ (bitEncode y).length := by
    intro x y hxy
    exact length_encodeNat_le (lt_of_le_of_lt hxy (lt_two_pow_length_encodeNat y))
  have hlen_max : ∀ a b : ℕ, (bitEncode (max a b)).length ≤ max (bitEncode a).length (bitEncode b).length := by
    intro a b; rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  have hL_r0 : (bitEncode (cfR0 sk)).length ≤ (bitEncode s).length := by
    have := le_trans (hlen_le_of (le_trans (le_max_left _ _) hR)) (hlen_max (cfR0 s) (cfR1 s))
    omega
  have hL_r1 : (bitEncode (cfR1 sk)).length ≤ (bitEncode s).length := by
    have := le_trans (hlen_le_of (le_trans (le_max_right _ _) hR)) (hlen_max (cfR0 s) (cfR1 s))
    omega
  have hL_qc : (bitEncode (cfQc sk)).length ≤ (bitEncode s).length := by
    have := le_trans (hlen_le_of hQc) (hlen_max (cfQc s) (cfM s))
    omega
  have hL_qp : (bitEncode (cfQp sk)).length ≤ (bitEncode s).length := by
    have h1 := le_trans (hlen_le_of hQp) (hlen_max (cfQp s) (max (cfQc s) (cfM s)))
    have h2 := hlen_max (cfQc s) (cfM s)
    omega
  have hL_m : (bitEncode (cfM sk)).length ≤ (bitEncode s).length := by
    rw [hM]; omega
  have hBnd_p : max (cfPc s) (cfPp s) + (cfPc s * cfR0 s + cfPp s * cfR1 s) <
      2 ^ (2 * (bitEncode s).length + 2) := by
    have h1 : max (cfPc s) (cfPp s) < 2 ^ (bitEncode s).length := by
      have ha := lt_two_pow_bitEncode_nat (cfPc s)
      have hb := lt_two_pow_bitEncode_nat (cfPp s)
      have hpa : 2 ^ (bitEncode (cfPc s)).length ≤ 2 ^ (bitEncode s).length :=
        Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega)
      have hpb : 2 ^ (bitEncode (cfPp s)).length ≤ 2 ^ (bitEncode s).length :=
        Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega)
      omega
    have h2 : cfPc s * cfR0 s < 2 ^ (2 * (bitEncode s).length) := by
      rw [two_mul, pow_add]
      have ha : cfPc s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      have hb : cfR0 s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      exact Nat.mul_lt_mul'' ha hb
    have h3 : cfPp s * cfR1 s < 2 ^ (2 * (bitEncode s).length) := by
      rw [two_mul, pow_add]
      have ha : cfPp s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      have hb : cfR1 s < 2 ^ (bitEncode s).length := lt_of_lt_of_le (lt_two_pow_bitEncode_nat _)
        (Nat.pow_le_pow_right (by omega) (by rw [hLs]; omega))
      exact Nat.mul_lt_mul'' ha hb
    have hp : 2 ^ (bitEncode s).length ≤ 2 ^ (2 * (bitEncode s).length) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ, pow_succ]; omega
  have hL_pc : (bitEncode (cfPc sk)).length ≤ 2 * (bitEncode s).length + 2 :=
    length_encodeNat_le (lt_of_le_of_lt hPc hBnd_p)
  have hL_pp : (bitEncode (cfPp sk)).length ≤ 2 * (bitEncode s).length + 2 :=
    length_encodeNat_le (lt_of_le_of_lt hPp hBnd_p)
  have hLsk : (bitEncode sk).length =
      2 * 1 + 1 + (2 * (bitEncode (cfR0 sk)).length + 1 +
        (2 * (bitEncode (cfR1 sk)).length + 1 +
          (2 * (bitEncode (cfPp sk)).length + 1 +
            (2 * (bitEncode (cfPc sk)).length + 1 +
              (2 * (bitEncode (cfQp sk)).length + 1 +
                (2 * (bitEncode (cfQc sk)).length + 1 + (bitEncode (cfM sk)).length)))))) := by
    simp only [cfR0, cfR1, cfPp, cfPc, cfQp, cfQc, cfM]
    repeat rw [bitEncode_pair_len]
    rfl
  change (bitEncode sk).length ≤ _
  rw [hLsk]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
def cfInit (a B : ℕ) : CFState :=
  (false, (a, (2 ^ (3 * B + 1), (0, (1, (1, (0, 2 ^ B)))))))
/-- Core loop invariants of `cfStep^[k] (cfInit a B)`:
Bézout determinant `±1`, exact linear combinations for `(a, D)`, denominator bounds,
and exponential growth `q_curr ≥ 2 ^ ((k - 1) / 2)` while active. -/
theorem cfStep_inv (a B : ℕ) :
    ∀ k : ℕ,
      let st := cfStep^[k] (cfInit a B)
      cfM st = 2 ^ B ∧
      ((cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ) = 1 ∨
       (cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ) = -1) ∧
      cfPc st * cfR0 st + cfPp st * cfR1 st = a ∧
      cfQc st * cfR0 st + cfQp st * cfR1 st = 2 ^ (3 * B + 1) ∧
      cfQc st ≤ 2 ^ B ∧
      (1 ≤ k → 1 ≤ cfQc st) ∧
      (1 ≤ k → cfDone st = false → cfR1 st < cfR0 st) ∧
      (1 ≤ k → cfDone st = false → cfQp st ≤ cfQc st) ∧
      (2 ≤ k → cfDone st = false → 2 ^ ((k - 1) / 2) ≤ cfQc st ∧ 2 ^ ((k - 2) / 2) ≤ cfQp st) ∧
      (cfDone st = true →
        cfR1 st = 0 ∨
        (0 < cfR1 st ∧ 2 ^ B < (cfR0 st / cfR1 st) * cfQc st + cfQp st)) := by
  intro k
  induction k with
  | zero =>
    dsimp only
    simp only [Function.iterate_zero, id_eq, cfInit, cfM, cfPc, cfQp, cfQc, cfPp, cfR0, cfR1, cfDone]
    exact ⟨trivial, Or.inl (by norm_num), by ring, by ring, Nat.zero_le _,
      fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => Bool.noConfusion h⟩
  | succ k ih =>
    obtain ⟨hM, hdet, ha_eq, hD_eq, hQc_le, hQc_pos, hr_lt, hqp_le, hgrow, hdone⟩ := ih
    set st := cfStep^[k] (cfInit a B)
    rw [Function.iterate_succ_apply']
    change let st' := cfStep st; _
    by_cases hstop : cfDone st || decide (cfR1 st = 0)
    · have hst' : cfStep st =
          (true, (cfR0 st, (cfR1 st, (cfPp st, (cfPc st, (cfQp st, (cfQc st, cfM st))))))) := by
        simp [cfStep, hstop]
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        simp [st, cfInit, cfDone, cfR1] at hstop
      dsimp only
      rw [hst']
      refine ⟨hM, hdet, ha_eq, hD_eq, hQc_le, fun _ => hQc_pos hk1,
        fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd, fun _ => ?_⟩
      cases hst_d : cfDone st with
      | true => exact hdone hst_d
      | false =>
        simp [hst_d] at hstop
        exact Or.inl hstop
    · have hd_false : cfDone st = false := by
        cases h : cfDone st <;> simp_all
      have hr1_ne : cfR1 st ≠ 0 := by
        intro hz; simp [hz] at hstop
      have hdm : natDivMod (cfR0 st, cfR1 st) = (cfR0 st / cfR1 st, cfR0 st % cfR1 st) := by
        simp [natDivMod, hr1_ne]
      set t := cfR0 st / cfR1 st
      set rn := cfR0 st % cfR1 st
      set pn := t * cfPc st + cfPp st
      set qn := t * cfQc st + cfQp st
      by_cases hqle : qn ≤ cfM st
      · have hst' : cfStep st = (false, (cfR1 st, (rn, (cfPc st, (pn, (cfQc st, (qn, cfM st))))))) := by
          simp only [cfStep, hstop, Bool.false_eq_true, ↓reduceIte, hdm, decide_eq_true hqle, t, rn, pn, qn]
        dsimp only
        rw [hst']
        have hdiv : cfR1 st * t + rn = cfR0 st := Nat.div_add_mod (cfR0 st) (cfR1 st)
        have hdet' : (pn : ℤ) * (cfQc st : ℤ) - (qn : ℤ) * (cfPc st : ℤ) = 1 ∨
            (pn : ℤ) * (cfQc st : ℤ) - (qn : ℤ) * (cfPc st : ℤ) = -1 := by
          have hid : (pn : ℤ) * (cfQc st : ℤ) - (qn : ℤ) * (cfPc st : ℤ) =
              -((cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ)) := by
            simp only [pn, qn]; push_cast; ring
          rcases hdet with hd1 | hd2
          · right; linarith
          · left; linarith
        have ha' : pn * cfR1 st + cfPc st * rn = a := by
          calc pn * cfR1 st + cfPc st * rn
              = cfPc st * (cfR1 st * t + rn) + cfPp st * cfR1 st := by simp only [pn]; ring
            _ = cfPc st * cfR0 st + cfPp st * cfR1 st := by rw [hdiv]
            _ = a := ha_eq
        have hD' : qn * cfR1 st + cfQc st * rn = 2 ^ (3 * B + 1) := by
          calc qn * cfR1 st + cfQc st * rn
              = cfQc st * (cfR1 st * t + rn) + cfQp st * cfR1 st := by simp only [qn]; ring
            _ = cfQc st * cfR0 st + cfQp st * cfR1 st := by rw [hdiv]
            _ = 2 ^ (3 * B + 1) := hD_eq
        have hqn_pos : 1 ≤ qn := by
          cases k with
          | zero =>
            simp only [st, Function.iterate_zero, id_eq, cfInit, cfQc, cfQp, qn]; omega
          | succ k' =>
            have ht1 : 1 ≤ t := Nat.div_pos (le_of_lt (hr_lt (by omega) hd_false))
              (Nat.pos_of_ne_zero hr1_ne)
            have hqc1 : 1 ≤ cfQc st := hQc_pos (by omega)
            have : 1 ≤ t * cfQc st := Nat.mul_pos ht1 hqc1
            omega
        have hqc_le_qn : cfQc st ≤ qn := by
          cases k with
          | zero =>
            simp only [st, Function.iterate_zero, id_eq, cfInit, cfQc, cfQp, qn]; omega
          | succ k' =>
            have ht1 : 1 ≤ t := Nat.div_pos (le_of_lt (hr_lt (by omega) hd_false))
              (Nat.pos_of_ne_zero hr1_ne)
            have : cfQc st ≤ t * cfQc st := Nat.le_mul_of_pos_left _ ht1
            omega
        refine ⟨hM, hdet', ha', hD', by dsimp only [cfQc]; omega, fun _ => hqn_pos,
          fun _ _ => Nat.mod_lt _ (Nat.pos_of_ne_zero hr1_ne),
          fun _ _ => hqc_le_qn, fun hk2 _ => ?_, fun hd => Bool.noConfusion hd⟩
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            simp only [Nat.add_sub_cancel]
            exact ⟨hqn_pos, hQc_pos (by omega)⟩
          | succ k'' =>
            obtain ⟨hg1, hg2⟩ := hgrow (by omega) hd_false
            have ht1 : 1 ≤ t := Nat.div_pos (le_of_lt (hr_lt (by omega) hd_false))
              (Nat.pos_of_ne_zero hr1_ne)
            have hqn_ge : cfQc st + cfQp st ≤ qn := by
              have : cfQc st ≤ t * cfQc st := Nat.le_mul_of_pos_left _ ht1
              show cfQc st + cfQp st ≤ t * cfQc st + cfQp st; omega
            refine ⟨?_, hg1⟩
            have hq2 : 2 * cfQp st ≤ qn := by
              have := hqp_le (by omega) hd_false; omega
            have hexp : (k'' + 1 + 1 + 1 - 1) / 2 = (k'' + 1 + 1 - 2) / 2 + 1 := by omega
            dsimp only [cfQc]
            rw [hexp, pow_succ]
            omega
      · have hst' : cfStep st =
            (true, (cfR0 st, (cfR1 st, (cfPp st, (cfPc st, (cfQp st, (cfQc st, cfM st))))))) := by
          simp [cfStep, hstop, hdm, hqle, t, rn, qn]
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0
          have hqn1 : qn = 1 := by
            simp [qn, st, cfInit, cfQc, cfQp]
          have hM1 : 1 ≤ cfM st := by rw [hM]; exact Nat.one_le_two_pow
          exact hqle (by rw [hqn1]; exact hM1)
        dsimp only
        rw [hst']
        exact ⟨hM, hdet, ha_eq, hD_eq, hQc_le, fun _ => hQc_pos hk1,
          fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd, fun _ hd => Bool.noConfusion hd,
          fun _ => Or.inr ⟨Nat.pos_of_ne_zero hr1_ne, by dsimp only [cfR0, cfR1, cfQc, cfQp, qn, t] at hqle ⊢; omega⟩⟩
/-- After `2 * B + 3` steps, `cfStep` has unconditionally halted (`cfDone = true`) with
coprime denominator `≥ 1`. -/
theorem cfStep_halts (a B : ℕ) :
    let st := cfStep^[2 * B + 3] (cfInit a B)
    cfDone st = true ∧ cfQc st ≠ 0 ∧ Nat.Coprime (cfPc st) (cfQc st) := by
  obtain ⟨_, hdet, _, _, hQc_le, hQc_pos, _, _, hgrow, _⟩ := cfStep_inv a B (2 * B + 3)
  set st := cfStep^[2 * B + 3] (cfInit a B)
  have hdone : cfDone st = true := by
    by_contra hnot
    have hdf : cfDone st = false := by cases h : cfDone st <;> simp_all
    obtain ⟨hg, _⟩ := hgrow (by omega) hdf
    have hexp : (2 * B + 3 - 1) / 2 = B + 1 := by omega
    rw [hexp, pow_succ] at hg
    have hQc_le' : cfQc st ≤ 2 ^ B := hQc_le
    have : 0 < 2 ^ B := by positivity
    omega
  have hqnz : cfQc st ≠ 0 := by have := hQc_pos (by omega); omega
  have hcop : Nat.Coprime (cfPc st) (cfQc st) := by
    rw [← Int.natAbs_natCast (cfPc st), ← Int.natAbs_natCast (cfQc st), ← Int.isCoprime_iff_nat_coprime]
    rcases hdet with hd | hd
    · exact ⟨(cfQp st : ℤ), -(cfPp st : ℤ), by linarith⟩
    · exact ⟨-(cfQp st : ℤ), (cfPp st : ℤ), by linarith⟩
  exact ⟨hdone, hqnz, hcop⟩
/-- Exact rational recovery from a `1 / (2 * M^3)` bracket via the 5-line integer triangle
inequality (no ContinuedFraction library needed). -/
theorem cfStep_recovers (a B : ℕ) (q : ℚ)
    (hq0 : 0 ≤ q) (hqden : q.den ≤ 2 ^ B)
    (hlo : (a : ℚ) / ((2 ^ (3 * B + 1) : ℕ) : ℚ) ≤ q)
    (hhi : q < ((a + 1 : ℕ) : ℚ) / ((2 ^ (3 * B + 1) : ℕ) : ℚ)) :
    let st := cfStep^[2 * B + 3] (cfInit a B)
    ((cfPc st : ℚ) / (cfQc st : ℚ)) = q := by
  obtain ⟨_, hdet, ha_eq, hD_eq, hQc_le, _, _, _, _, hdone_spec⟩ := cfStep_inv a B (2 * B + 3)
  obtain ⟨hdone, hqnz, _⟩ := cfStep_halts a B
  set st := cfStep^[2 * B + 3] (cfInit a B)
  set M : ℕ := 2 ^ B
  set D : ℕ := 2 ^ (3 * B + 1)
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have hD_eq_M : D = 2 * M ^ 3 := by
    simp only [D, M]; rw [pow_succ, ← pow_mul, mul_comm B 3]; ring
  set u : ℕ := q.num.toNat
  set v : ℕ := q.den
  have hv_pos : 1 ≤ v := q.pos
  have hq_eq : q = (u : ℚ) / (v : ℚ) := by
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hu_int : (u : ℤ) = q.num := Int.toNat_of_nonneg hnum_nn
    rw [← Rat.num_div_den q, ← hu_int]; push_cast; rfl
  -- Bracket in integer form: |a * v - D * u| < v
  have hbr_lo : (a : ℤ) * (v : ℤ) ≤ (D : ℤ) * (u : ℤ) := by
    have hpos : (0 : ℚ) < (D : ℚ) * (v : ℚ) := by positivity
    have h1 : (a : ℚ) / (D : ℚ) ≤ (u : ℚ) / (v : ℚ) := by rw [← hq_eq]; exact hlo
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have h2 : (a : ℚ) * (v : ℚ) ≤ (D : ℚ) * (u : ℚ) := by linarith
    exact_mod_cast h2
  have hbr_hi : (D : ℤ) * (u : ℤ) < ((a : ℤ) + 1) * (v : ℤ) := by
    have h1 : (u : ℚ) / (v : ℚ) < ((a + 1 : ℕ) : ℚ) / (D : ℚ) := by rw [← hq_eq]; exact hhi
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have h2 : (u : ℚ) * (D : ℚ) < ((a : ℚ) + 1) * (v : ℚ) := by push_cast at h1; exact h1
    have h3 : (D : ℚ) * (u : ℚ) < ((a : ℚ) + 1) * (v : ℚ) := by linarith
    exact_mod_cast h3
  have habs_br : |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| < (v : ℤ) := by
    rw [abs_lt]; constructor <;> linarith
  -- Key identity: |a * q_curr - D * p_curr| = r_1
  have hdiff_r1 : |(a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ)| = (cfR1 st : ℤ) := by
    have hid : (a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ) =
        -((cfPc st : ℤ) * (cfQp st : ℤ) - (cfQc st : ℤ) * (cfPp st : ℤ)) * (cfR1 st : ℤ) := by
      have ha_z : (a : ℤ) = (cfPc st : ℤ) * (cfR0 st : ℤ) + (cfPp st : ℤ) * (cfR1 st : ℤ) := by
        exact_mod_cast ha_eq.symm
      have hD_z : (D : ℤ) = (cfQc st : ℤ) * (cfR0 st : ℤ) + (cfQp st : ℤ) * (cfR1 st : ℤ) := by
        exact_mod_cast hD_eq.symm
      rw [ha_z, hD_z]; ring
    rw [hid]
    rcases hdet with hd | hd
    · rw [hd]; simp
    · rw [hd]; simp
  -- Cross-multiplication identity
  have hcross : (D : ℤ) * ((cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)) =
      (cfQc st : ℤ) * ((a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)) -
      (v : ℤ) * ((a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ)) := by ring
  have htri : (D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| ≤
      (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| + (v : ℤ) * (cfR1 st : ℤ) := by
    have hD_nn : (0 : ℤ) ≤ (D : ℤ) := by positivity
    calc (D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)|
        = |(D : ℤ) * ((cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ))| := by
            rw [abs_mul, abs_of_nonneg hD_nn]
      _ = |(cfQc st : ℤ) * ((a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)) -
            (v : ℤ) * ((a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ))| := by rw [hcross]
      _ ≤ |(cfQc st : ℤ) * ((a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ))| +
            |(v : ℤ) * ((a : ℤ) * (cfQc st : ℤ) - (D : ℤ) * (cfPc st : ℤ))| := abs_sub _ _
      _ = (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| + (v : ℤ) * (cfR1 st : ℤ) := by
            rw [abs_mul, abs_mul,
              show |(cfQc st : ℤ)| = (cfQc st : ℤ) from abs_of_nonneg (Nat.cast_nonneg _),
              show |(v : ℤ)| = (v : ℤ) from abs_of_nonneg (Nat.cast_nonneg _), hdiff_r1]
  have hpcv_eq : (cfPc st : ℤ) * (v : ℤ) = (cfQc st : ℤ) * (u : ℤ) := by
    suffices hlt1 : |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| < 1 by
      have hz : |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| = 0 := by
        have := abs_nonneg ((cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)); omega
      have := abs_eq_zero.mp hz; omega
    have hM_z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_pos
    have hD_z : (D : ℤ) = 2 * (M : ℤ) ^ 3 := by exact_mod_cast hD_eq_M
    have hqc_z : (cfQc st : ℤ) ≤ (M : ℤ) := by exact_mod_cast hQc_le
    have hqc_pos_z : (1 : ℤ) ≤ (cfQc st : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero hqnz)
    have hv_z : (v : ℤ) ≤ (M : ℤ) := by exact_mod_cast hqden
    have hv_pos_z : (1 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv_pos
    have hterm1 : (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| < (M : ℤ) ^ 2 := by
      have h1 : (cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)| < (cfQc st : ℤ) * (v : ℤ) :=
        mul_lt_mul_of_pos_left habs_br (by linarith)
      have h2 : (cfQc st : ℤ) * (v : ℤ) ≤ (M : ℤ) ^ 2 := by
        rw [sq]; exact mul_le_mul hqc_z hv_z (by linarith) (by linarith)
      linarith
    rcases hdone_spec hdone with hr1_zero | ⟨_, hqn_gt⟩
    · have hD_pos_z : (0 : ℤ) < (D : ℤ) := by positivity
      have hM2_le_D : (M : ℤ) ^ 2 ≤ (D : ℤ) := by
        rw [hD_z]
        have h1 : (M : ℤ) ^ 2 * 1 ≤ (M : ℤ) ^ 2 * (2 * (M : ℤ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        linarith [show (M : ℤ) ^ 2 * (2 * (M : ℤ)) = 2 * (M : ℤ) ^ 3 by ring]
      have hbound : (D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| < (D : ℤ) * 1 := by
        rw [hr1_zero] at htri; simp only [Nat.cast_zero, mul_zero, add_zero] at htri
        linarith
      exact lt_of_mul_lt_mul_left hbound (le_of_lt hD_pos_z)
    · set qn : ℕ := (cfR0 st / cfR1 st) * cfQc st + cfQp st
      have hqn_r1 : qn * cfR1 st ≤ D := by
        have hdiv : cfR1 st * (cfR0 st / cfR1 st) + cfR0 st % cfR1 st = cfR0 st :=
          Nat.div_add_mod (cfR0 st) (cfR1 st)
        have h1 : D = qn * cfR1 st + cfQc st * (cfR0 st % cfR1 st) := by
          calc D = cfQc st * cfR0 st + cfQp st * cfR1 st := hD_eq.symm
            _ = cfQc st * (cfR1 st * (cfR0 st / cfR1 st) + cfR0 st % cfR1 st) +
                  cfQp st * cfR1 st := by rw [hdiv]
            _ = qn * cfR1 st + cfQc st * (cfR0 st % cfR1 st) := by simp only [qn]; ring
        omega
      have hqn_z : (M : ℤ) + 1 ≤ (qn : ℤ) := by exact_mod_cast hqn_gt
      have hqn_r1_z : (qn : ℤ) * (cfR1 st : ℤ) ≤ (D : ℤ) := by exact_mod_cast hqn_r1
      have hvr1 : ((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ)) ≤ (M : ℤ) * (D : ℤ) := by
        have hr1_nn : (0 : ℤ) ≤ (cfR1 st : ℤ) := Nat.cast_nonneg _
        have h1 : ((M : ℤ) + 1) * (cfR1 st : ℤ) ≤ (D : ℤ) :=
          le_trans (mul_le_mul_of_nonneg_right hqn_z hr1_nn) hqn_r1_z
        have h2 : (v : ℤ) * (((M : ℤ) + 1) * (cfR1 st : ℤ)) ≤ (M : ℤ) * (D : ℤ) :=
          mul_le_mul hv_z h1 (mul_nonneg (by linarith) hr1_nn) (by linarith)
        linarith
      have hpos_f : (0 : ℤ) < 2 * (M : ℤ) * ((M : ℤ) + 1) :=
        mul_pos (by linarith) (by linarith)
      have hD_pos : (0 : ℤ) < (D : ℤ) := by positivity
      have hbig : (2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ)) *
          |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| <
          (2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ)) * 1 := by
        have hmul_tri := mul_le_mul_of_nonneg_left htri (le_of_lt hpos_f)
        have h1 : 2 * (M : ℤ) * ((M : ℤ) + 1) *
            ((cfQc st : ℤ) * |(a : ℤ) * (v : ℤ) - (D : ℤ) * (u : ℤ)|) <
            ((M : ℤ) + 1) * (D : ℤ) := by
          have := mul_lt_mul_of_pos_left hterm1 hpos_f
          have heq : 2 * (M : ℤ) * ((M : ℤ) + 1) * (M : ℤ) ^ 2 = ((M : ℤ) + 1) * (D : ℤ) := by
            rw [hD_z]; ring
          linarith
        have h2 : 2 * (M : ℤ) * ((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ)) ≤
            2 * (M : ℤ) ^ 2 * (D : ℤ) := by
          have := mul_le_mul_of_nonneg_left hvr1 (show (0 : ℤ) ≤ 2 * (M : ℤ) by linarith)
          linarith [show 2 * (M : ℤ) * ((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ)) =
              2 * (M : ℤ) * (((M : ℤ) + 1) * ((v : ℤ) * (cfR1 st : ℤ))) by ring,
            show 2 * (M : ℤ) * ((M : ℤ) * (D : ℤ)) = 2 * (M : ℤ) ^ 2 * (D : ℤ) by ring]
        have h3 : ((M : ℤ) + 1) * (D : ℤ) + 2 * (M : ℤ) ^ 2 * (D : ℤ) ≤
            2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ) := by
          have hcoef : ((M : ℤ) + 1 + 2 * (M : ℤ) ^ 2) * (D : ℤ) ≤
              (2 * (M : ℤ) * ((M : ℤ) + 1)) * (D : ℤ) :=
            mul_le_mul_of_nonneg_right (by linarith [show 2 * (M : ℤ) * ((M : ℤ) + 1) =
              2 * (M : ℤ) ^ 2 + 2 * (M : ℤ) by ring]) (le_of_lt hD_pos)
          linarith
        linarith [show (2 * (M : ℤ) * ((M : ℤ) + 1) * (D : ℤ)) *
            |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)| =
            2 * (M : ℤ) * ((M : ℤ) + 1) *
              ((D : ℤ) * |(cfPc st : ℤ) * (v : ℤ) - (cfQc st : ℤ) * (u : ℤ)|) by ring]
      exact lt_of_mul_lt_mul_left hbig (le_of_lt (mul_pos hpos_f hD_pos))
  rw [hq_eq, div_eq_div_iff (by positivity) (by positivity)]
  have hpcv_eq' : (cfPc st : ℤ) * (v : ℤ) = (u : ℤ) * (cfQc st : ℤ) := by linarith
  exact_mod_cast hpcv_eq'
end SearchAndCF
end OMA.Helpers
open BitstringEncoding ComplexityTheory OMA.Helpers
theorem EndpointSearch.search_verified :
  ∀ {α : Type} [BitstringEncoding α] (dec : α × ℚ → Bool) (p : Polynomial ℕ),
    IsPolyTime dec →
    ∃ search : α → ℚ, IsPolyTime search ∧
      ∀ (x : α) (q : ℚ),
        let M : ℕ := 2 ^ p.eval (BitstringEncoding.bitEncode x).length
        0 ≤ q → q ≤ (M : ℚ) → q.den ≤ M →
        (∀ lam : ℚ, 0 ≤ lam → lam ≤ (M : ℚ) → (dec (x, lam) = true ↔ lam ≤ q)) →
        search x = q := by
  intro α _ dec p hdec
  let uB : α → List Bool := fun x => List.replicate (p.eval (bitEncode x).length) false
  let Mfn : α → ℕ := fun x => 2 ^ (uB x).length
  let Dfn : α → ℕ := fun x => 2 ^ (3 * (uB x).length + 1)
  let aInt : α → ℕ := fun x => ((bsIntStep dec)^[(uB x).length] (x, (0, Mfn x / 2))).2.1
  let uFrac : α → List Bool := fun x => uB x ++ uB x ++ uB x ++ [false]
  let aFrac : α → ℕ := fun x => ((bsFracStep dec)^[(uFrac x).length] (x, (aInt x, [false]))).2.1
  let uCF : α → List Bool := fun x => uB x ++ uB x ++ [false, false, false]
  let cfRes : α → CFState := fun x =>
    cfStep^[(uCF x).length] (false, (aFrac x, (Dfn x, (0, (1, (1, (0, Mfn x)))))))
  let search : α → ℚ := fun x =>
    if dec (x, (Mfn x : ℚ)) then (Mfn x : ℚ)
    else ((cfPc (cfRes x) : ℚ) / (cfQc (cfRes x) : ℚ))
  -- 1. Prove `IsPolyTime search` by composing our polytime building blocks.
  have huB : IsPolyTime uB := isPolyTime_polyUnary p
  have hMfn : IsPolyTime Mfn := PolyTimeLib.isPolyTime_comp (f := uB) (g := fun u : List Bool => 2 ^ u.length) huB PolyTimeLib.isPolyTime_pow2Len
  have huFrac : IsPolyTime uFrac :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
      (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
        (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair huB huB) PolyTimeLib.isPolyTime_append) huB) PolyTimeLib.isPolyTime_append)
      (PolyTimeLib.isPolyTime_const [false])) PolyTimeLib.isPolyTime_append
  have hDfn : IsPolyTime Dfn := by
    have hEq : Dfn = fun x => 2 ^ (uFrac x).length := by
      funext x; simp only [Dfn, uFrac, List.length_append, List.length_singleton]; congr 1; omega
    rw [hEq]
    exact PolyTimeLib.isPolyTime_comp (f := uFrac) (g := fun u : List Bool => 2 ^ u.length) huFrac PolyTimeLib.isPolyTime_pow2Len
  have huCF : IsPolyTime uCF :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair
      (PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair huB huB) PolyTimeLib.isPolyTime_append)
      (PolyTimeLib.isPolyTime_const [false, false, false])) PolyTimeLib.isPolyTime_append
  have hMrat : IsPolyTime (fun x => (Mfn x : ℚ)) := by
    have hcop : IsPolyTime (fun x =>
        (⟨(Mfn x, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun x => (Mfn x, 1)) (PolyTimeLib.isPolyTime_pair hMfn (PolyTimeLib.isPolyTime_const 1))
        (fun x => ⟨one_ne_zero, Nat.coprime_one_right _⟩)
    have hEq : (fun x => (Mfn x : ℚ)) = fun x =>
        ((⟨(Mfn x, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.1 : ℚ) /
        ((⟨(Mfn x, 1), one_ne_zero, Nat.coprime_one_right _⟩ : CoprimePair).val.2 : ℚ) := by
      funext x; simp
    rw [hEq]
    exact PolyTimeLib.isPolyTime_comp hcop isPolyTime_coprimeToRat
  have hCheckM : IsPolyTime (fun x => dec (x, (Mfn x : ℚ))) :=
    PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair isPolyTime_id hMrat) hdec
  have haInt : IsPolyTime aInt := by
    have hprep : IsPolyTime (fun x => (uB x, (x, (0, Mfn x / 2)))) :=
      PolyTimeLib.isPolyTime_pair huB (PolyTimeLib.isPolyTime_pair isPolyTime_id
        (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0) (PolyTimeLib.isPolyTime_comp hMfn isPolyTime_natDiv2)))
    exact PolyTimeLib.isPolyTime_comp
      (f := fun x => (bsIntStep dec)^[(uB x).length] (x, (0, Mfn x / 2)))
      (g := fun s : α × (ℕ × ℕ) => s.2.1)
      (PolyTimeLib.isPolyTime_comp (f := fun x => (uB x, (x, (0, Mfn x / 2))))
        (g := fun p : List Bool × (α × (ℕ × ℕ)) => (bsIntStep dec)^[p.1.length] p.2)
        hprep (isPolyTime_bsIntIter dec hdec))
      (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst)
  have haFrac : IsPolyTime aFrac := by
    have hprep : IsPolyTime (fun x => (uFrac x, (x, (aInt x, [false])))) :=
      PolyTimeLib.isPolyTime_pair huFrac (PolyTimeLib.isPolyTime_pair isPolyTime_id
        (PolyTimeLib.isPolyTime_pair haInt (PolyTimeLib.isPolyTime_const [false])))
    exact PolyTimeLib.isPolyTime_comp
      (f := fun x => (bsFracStep dec)^[(uFrac x).length] (x, (aInt x, [false])))
      (g := fun s : α × (ℕ × List Bool) => s.2.1)
      (PolyTimeLib.isPolyTime_comp (f := fun x => (uFrac x, (x, (aInt x, [false]))))
        (g := fun p : List Bool × (α × (ℕ × List Bool)) => (bsFracStep dec)^[p.1.length] p.2)
        hprep (isPolyTime_bsFracIter dec hdec))
      (PolyTimeLib.isPolyTime_comp PolyTimeLib.isPolyTime_snd PolyTimeLib.isPolyTime_fst)
  have hcfRes : IsPolyTime cfRes := by
    have hinit : IsPolyTime (fun x =>
        (false, (aFrac x, (Dfn x, (0, (1, (1, (0, Mfn x)))))))) :=
      PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const false)
        (PolyTimeLib.isPolyTime_pair haFrac (PolyTimeLib.isPolyTime_pair hDfn (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0)
          (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 1) (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 1)
            (PolyTimeLib.isPolyTime_pair (PolyTimeLib.isPolyTime_const 0) hMfn))))))
    exact PolyTimeLib.isPolyTime_comp (PolyTimeLib.isPolyTime_pair huCF hinit) isPolyTime_cfIter
  have hcfRat : IsPolyTime (fun x => ((cfPc (cfRes x) : ℚ) / (cfQc (cfRes x) : ℚ))) := by
    have hPc : IsPolyTime (fun x => cfPc (cfRes x)) := PolyTimeLib.isPolyTime_comp (f := cfRes) (g := cfPc) hcfRes isPolyTime_cfPc
    have hQc : IsPolyTime (fun x => cfQc (cfRes x)) := PolyTimeLib.isPolyTime_comp (f := cfRes) (g := cfQc) hcfRes isPolyTime_cfQc
    have hcop_all : ∀ x, cfQc (cfRes x) ≠ 0 ∧ Nat.Coprime (cfPc (cfRes x)) (cfQc (cfRes x)) := by
      intro x
      have hlen : (uCF x).length = 2 * (uB x).length + 3 := by
        simp only [uCF, List.length_append, List.length_cons, List.length_nil]; omega
      have hst_eq : cfRes x = cfStep^[2 * (uB x).length + 3] (cfInit (aFrac x) (uB x).length) := by
        dsimp only [cfRes, cfInit, Dfn, Mfn]; rw [hlen]
      rw [hst_eq]
      obtain ⟨_, hqnz, hcop⟩ := cfStep_halts (aFrac x) (uB x).length
      exact ⟨hqnz, hcop⟩
    have hsub : IsPolyTime (fun x =>
        (⟨(cfPc (cfRes x), cfQc (cfRes x)), hcop_all x⟩ : CoprimePair)) :=
      isPolyTime_ofSubtype_out (fun x => (cfPc (cfRes x), cfQc (cfRes x)))
        (PolyTimeLib.isPolyTime_pair hPc hQc) hcop_all
    exact PolyTimeLib.isPolyTime_comp hsub isPolyTime_coprimeToRat
  have hsearch_pt : IsPolyTime search := PolyTimeLib.isPolyTime_ite hCheckM hMrat hcfRat
  -- 2. Prove correctness on every valid `(x, q)`.
  refine ⟨search, hsearch_pt, fun x q hq0 hqM hqden hor => ?_⟩
  set B : ℕ := p.eval (bitEncode x).length
  have huB_len : (uB x).length = B := List.length_replicate
  have hM_eq : Mfn x = 2 ^ B := by simp only [Mfn, huB_len]
  dsimp only [search]
  by_cases htop : dec (x, (Mfn x : ℚ)) = true
  · rw [ite_eq_left htop, hM_eq]
    have hge : ((2 ^ B : ℕ) : ℚ) ≤ q := by
      rw [hM_eq] at htop
      exact (hor ((2 ^ B : ℕ) : ℚ) (Nat.cast_nonneg _) le_rfl).mp htop
    exact le_antisymm hge hqM
  · rw [ite_eq_right htop]
    have hq_ltM : q < ((2 ^ B : ℕ) : ℚ) := by
      by_contra hnot; push Not at hnot
      have hle_t : dec (x, ((2 ^ B : ℕ) : ℚ)) = true :=
        (hor ((2 ^ B : ℕ) : ℚ) (Nat.cast_nonneg _) le_rfl).mpr hnot
      rw [hM_eq] at htop; exact htop hle_t
    obtain ⟨_, haInt_le, haInt_lo, haInt_hi, _⟩ :=
      bsIntStep_spec dec x q B hq0 hq_ltM hor B le_rfl
    simp only [Nat.sub_self, pow_zero] at haInt_le haInt_lo haInt_hi
    have haInt_eq : aInt x = ((bsIntStep dec)^[B] (x, (0, 2 ^ B / 2))).2.1 := by
      simp only [aInt, huB_len, hM_eq]
    have haInt_lt : aInt x < 2 ^ B := by rw [haInt_eq]; omega
    have huFrac_len : (uFrac x).length = 3 * B + 1 := by
      simp only [uFrac, List.length_append, List.length_singleton, huB_len]; omega
    obtain ⟨_, _, _, hFrac_lo, hFrac_hi⟩ :=
      bsFracStep_spec dec x q B (aInt x) haInt_lt (by rw [haInt_eq]; exact haInt_lo)
        (by rw [haInt_eq]; exact haInt_hi) hor (3 * B + 1)
    have haFrac_eq : aFrac x = ((bsFracStep dec)^[3 * B + 1] (x, (aInt x, [false]))).2.1 := by
      simp only [aFrac, huFrac_len]
    rw [← haFrac_eq] at hFrac_lo hFrac_hi
    have huCF_len : (uCF x).length = 2 * B + 3 := by
      simp only [uCF, List.length_append, List.length_cons, List.length_nil, huB_len]; omega
    have hcf_eq : cfRes x = cfStep^[2 * B + 3] (cfInit (aFrac x) B) := by
      dsimp only [cfRes, cfInit, Dfn, Mfn]; rw [huCF_len, huB_len]
    rw [hcf_eq]
    exact cfStep_recovers (aFrac x) B q hq0 hqden hFrac_lo hFrac_hi
end

-- PinBits

end BidMarket
