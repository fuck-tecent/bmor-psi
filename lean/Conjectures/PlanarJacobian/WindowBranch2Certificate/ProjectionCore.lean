import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace W2Projection

abbrev ZP := List (Nat × Int)

def value {K : Type*} [CommRing K] (u : K) : ZP → K
  | [] => 0
  | (e,a)::xs => (a:K)*u^e + value u xs

def projection (tab : Nat → Nat → Int) (j : Nat) : ZP → Int
  | [] => 0
  | (e,a)::xs => a*tab e j + projection tab j xs

theorem projection_identity {K : Type*} [CommRing K] (u : K) (B : Int)
    (tab : Nat → Nat → Int) (d : Nat) (xs : ZP)
    (ok : ∀ t ∈ xs, (B:K)*u^t.1 =
      ∑ j ∈ Finset.range d, (tab t.1 j : K)*u^j) :
    (B:K)*value u xs =
      ∑ j ∈ Finset.range d, (projection tab j xs : K)*u^j := by
  induction xs with
  | nil => simp [value,projection]
  | cons t xs ih =>
    obtain ⟨e,a⟩ := t
    have he := ok (e,a) (List.mem_cons_self ..)
    have hs := ih (fun w hw => ok w (List.mem_cons_of_mem _ hw))
    simp only [projection,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,
      mul_assoc,← Finset.mul_sum]
    rw [value,mul_add,hs]
    rw [←he]
    ring

theorem projection_zero {K : Type*} [Field K] (u : K) (B : Int)
    (hb : (B:K) ≠ 0) (tab : Nat → Nat → Int) (d : Nat) (xs : ZP)
    (ok : ∀ t ∈ xs, (B:K)*u^t.1 =
      ∑ j ∈ Finset.range d, (tab t.1 j : K)*u^j)
    (hz : ∀ j < d, projection tab j xs = 0) : value u xs=0 := by
  have hr := projection_identity u B tab d xs ok
  have hs : (∑ j ∈ Finset.range d, (projection tab j xs : K)*u^j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz j (Finset.mem_range.mp hj),Int.cast_zero,zero_mul]
  exact (mul_eq_zero.mp (hr.trans hs)).resolve_left hb

def plusTerm (k : Int) : ZP → ZP
  | [] => []
  | (n,c)::tl => (n,k*c)::plusTerm k tl

def productTerm (n : Nat) (a : Int) : ZP → ZP
  | [] => []
  | (m,b)::tl => (n+m,a*b)::productTerm n a tl

def product : ZP → ZP → ZP
  | [],_ => []
  | (n,a)::tl,q => productTerm n a q ++ product tl q

theorem value_append {K : Type*} [CommRing K] (u : K) (a b : ZP) :
    value u (a++b)=value u a+value u b := by
  induction a with
  | nil => simp [value]
  | cons hd tl ih =>
    obtain ⟨e,c⟩ := hd
    simp only [List.cons_append,value,ih,add_assoc]

theorem value_plusTerm {K : Type*} [CommRing K] (u : K) (k : Int) (a : ZP) :
    value u (plusTerm k a)=(k:K)*value u a := by
  induction a with
  | nil => simp [plusTerm,value]
  | cons hd tl ih =>
    obtain ⟨e,c⟩ := hd
    simp only [plusTerm,value,ih,Int.cast_mul]
    ring

theorem value_productTerm {K : Type*} [CommRing K] (u : K) (n : Nat) (c : Int) (a : ZP) :
    value u (productTerm n c a)=(c:K)*u^n*value u a := by
  induction a with
  | nil => simp [productTerm,value]
  | cons hd tl ih =>
    obtain ⟨m,b⟩ := hd
    simp only [productTerm,value,ih,Int.cast_mul,pow_add]
    ring

theorem value_product {K : Type*} [CommRing K] (u : K) (a b : ZP) :
    value u (product a b)=value u a*value u b := by
  induction a with
  | nil => simp [product,value]
  | cons hd tl ih =>
    obtain ⟨m,c⟩ := hd
    rw [product,value_append,value_productTerm,ih,value,add_mul]

variable {M : Type*} [DecidableEq M]

abbrev Grouped (M : Type*) := List (M × ZP)

def bucket (m : M) : Grouped M → ZP
  | [] => []
  | (n,p)::xs => if n=m then p++bucket m xs else bucket m xs

def groupedValue {K : Type*} [CommRing K] (u : K) (v : M → K) : Grouped M → K
  | [] => 0
  | (m,p)::xs => value u p*v m + groupedValue u v xs

theorem bucket_identity {K : Type*} [CommRing K] (u : K) (v : M → K)
    (s : Finset M) (xs : Grouped M) (covers : ∀ a ∈ xs, a.1 ∈ s) :
    groupedValue u v xs = ∑ m ∈ s, value u (bucket m xs)*v m := by
  classical
  induction xs with
  | nil => simp [groupedValue,bucket,value]
  | cons hd tl ih =>
    obtain ⟨n,p⟩ := hd
    have hn := covers (n,p) (List.mem_cons_self ..)
    have ht := ih (fun a ha => covers a (List.mem_cons_of_mem _ ha))
    rw [groupedValue,ht]
    have h (m : M) : value u (bucket m ((n,p)::tl))*v m =
        (if n=m then value u p*v m else 0)+value u (bucket m tl)*v m := by
      by_cases e:n=m <;> simp [bucket,e,value_append,add_mul]
    simp only [h,Finset.sum_add_distrib]
    simp [hn]

theorem all_buckets_zero {K : Type*} [CommRing K] (u : K) (v : M → K)
    (s : Finset M) (xs : Grouped M) (covers : ∀ a ∈ xs, a.1 ∈ s)
    (hz : ∀ m ∈ s, value u (bucket m xs)=0) : groupedValue u v xs=0 := by
  rw [bucket_identity u v s xs covers]
  exact Finset.sum_eq_zero (fun m hm => by rw [hz m hm,zero_mul])

end W2Projection
