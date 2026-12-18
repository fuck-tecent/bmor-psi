import Conjectures.ArxivProblems.UniqueModulus.FormalReductionSmall
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionCertificates
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionBinaryLift

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Boundary
namespace Research.Modulus
open Finset

namespace Small

variable {N k a c m : ℕ}

theorem excludes (h : emptyRange k a c = true)
    (lo : a ≤ N) (hi : N < a+c) {xs : List ℕ}
    (mem : xs ∈ anchored N k) : False := by
  have within : N ∈ List.range' a c := by
    refine List.mem_range'.mpr ⟨N-a,by omega,?_⟩
    rw [one_mul]
    omega
  have empty := List.isEmpty_iff.mp (List.all_eq_true.mp h N within)
  rw [empty] at mem
  contradiction

theorem five_moduli {xs : List ℕ} (mem : xs ∈ anchored N 4)
    (lo : 16 ≤ N) (hi : N < 32) : N = 28 ∨ N = 30 ∨ N = 31 := by
  by_cases h : N < 22
  · exact (excludes five_labels_A lo h mem).elim
  by_cases h' : N < 25
  · exact (excludes five_labels_B (by omega) h' mem).elim
  by_cases h'' : N < 28
  · exact (excludes five_labels_C (by omega) h'' mem).elim
  by_cases e : N = 29
  · exact (excludes five_labels_29 (by omega) (by omega) mem).elim
  omega

theorem small_minimum (hN : 0 < N) {A : Finset (ZMod N)}
    (lo : 2 ≤ A.card) (hi : A.card ≤ 5) (lt : N < 2^A.card)
    (hv : Valid A) : threshold A.card ≤ N := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have lower := Witness.subset_sum_floor hv ha
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  obtain ⟨xs,mem,_⟩ := anchored_representation (aff.valid hv) zero
  rw [← aff.card_eq] at mem
  by_cases two : A.card = 2
  · rw [two] at lower ⊢
    exact (by decide : threshold 2 ≤ 2^(2-1)).trans lower
  by_cases three : A.card = 3
  · rw [three] at lower mem ⊢
    by_contra! h
    exact excludes three_labels lower (lt_of_lt_of_le h (by decide)) mem
  by_cases four : A.card = 4
  · rw [four] at lower mem ⊢
    by_contra! h
    exact excludes four_labels lower (lt_of_lt_of_le h (by decide)) mem
  rw [show A.card = 5 by omega] at lower mem lt ⊢
  rcases five_moduli mem lower lt with rfl | rfl | rfl <;> decide

theorem split_at_zero [NeZero m] {B : Finset (ZMod (2*m))}
    (zero : 0 ∈ B) (mate : (m : ZMod (2*m)) ∈ B)
    (card : B.card = 6) (short : m < 32) (hv : Valid B) (hn : ¬ DoubleInj B) :
    BinaryForm (B.image (foldMap m)) := by
  obtain ⟨vd,size⟩ := fold_preserves hv hn
  have size' : (B.image (foldMap m)).card = 5 := by omega
  have zero' : 0 ∈ B.image (foldMap m) := mem_image.mpr ⟨0,zero,map_zero _⟩
  obtain ⟨xs,mem,down,len,nd,bound⟩ := anchored_representation vd zero'
  have floor := Witness.subset_sum_floor vd zero'
  rw [size'] at floor mem len
  have opt := five_moduli mem floor short
  have ok : classified m = true := by
    rcases opt with rfl | rfl | rfl
    · exact fifth_28
    · exact fifth_30
    · exact fifth_31
  have lift := liftTest_complete hv zero down (by omega) nd bound mate
  have tested := List.all_eq_true.mp ok xs mem
  simp only [lift, Bool.not_true, Bool.or_false] at tested
  have binary := binaryTest_sound (by rw [down,size',len]) (by rw [len]; exact floor) tested
  rw [down,len] at binary
  unfold BinaryForm
  rw [size']
  rcases opt with rfl | rfl | rfl
  · exact ⟨2,by decide,by decide,by decide,binary⟩
  · exact ⟨1,by decide,by decide,by decide,binary⟩
  · exact ⟨0,by decide,by decide,by decide,binary⟩

theorem six_split {A : Finset (ZMod (2*m))} (hm : 0 < m)
    (short : m < 32) (card : A.card = 6) (hv : Valid A) (hn : ¬ DoubleInj A) :
    BinaryForm (A.image (foldMap m)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber hn
  let B := A.image (fun x => 1*x+(-a))
  have aff : AffineEquivalent A B := ⟨1,-a,isUnit_one,rfl⟩
  have zero : 0 ∈ B := mem_image.mpr ⟨a,ha,by simp⟩
  have mate : (m : ZMod (2*m)) ∈ B := mem_image.mpr ⟨a+m,hb,by simp⟩
  have basic := split_at_zero zero mate (aff.card_eq.symm.trans card)
    short (aff.valid hv) (fun d => hn (aff.symm.doubleInj d))
  have below : AffineEquivalent (A.image (foldMap m)) (B.image (foldMap m)) := by
    refine ⟨1,-foldMap m a,isUnit_one,?_⟩
    simp only [B,image_image,Function.comp_def,one_mul,map_add,map_neg]
  obtain ⟨j,hj,eq,bound,binary⟩ := basic
  unfold BinaryForm
  rw [below.card_eq]
  exact ⟨j,hj,eq,bound,below.trans binary⟩

end Small

theorem smallReduction_proved : SmallReduction :=
  ⟨fun _ _ hN lo hi lt hv => Small.small_minimum hN lo hi lt hv,
   fun _ _ hm short card hv hn => Small.six_split hm short card hv hn⟩

end Research.Modulus
end

section
-- FormalReduction.Carrying
namespace Research.Modulus
open Finset

variable {N n j : ℕ}

theorem valid_of_words {A : Finset (ZMod N)}
    (unique : ∀ w : Multiset (ZMod N), (∀ x ∈ w, x ∈ A) →
      w.card = A.card → w.sum = A.val.sum → w = A.val) : Valid A := by
  intro f len total x hx
  let w := A.val.bind (fun y => Multiset.replicate (f y) y)
  have inside : ∀ y ∈ w, y ∈ A := by
    intro y hy
    obtain ⟨z,hz,he⟩ := Multiset.mem_bind.mp hy
    exact (Multiset.eq_of_mem_replicate he).symm ▸ hz
  have length : w.card = A.card := by
    simp only [w,Multiset.card_bind,Function.comp_def,Multiset.card_replicate]
    exact len
  have sum : w.sum = A.val.sum := by
    have target : A.val.sum = ∑ y ∈ A, y := by
      change _ = (A.val.map id).sum
      rw [Multiset.map_id]
    rw [target]
    simp only [w,Multiset.sum_bind,Multiset.sum_replicate]
    exact total
  have eq := unique _ inside length sum
  have pos (y) (hy : y ∈ A) : 1 ≤ f y := by
    have yw : y ∈ w := eq.symm ▸ (show y ∈ A.val from hy)
    obtain ⟨z,_,he⟩ := Multiset.mem_bind.mp yw
    obtain ⟨nz,rfl⟩ := Multiset.mem_replicate.mp he
    omega
  have ones : (∑ _y ∈ A, (1:ℕ)) = ∑ y ∈ A, f y := by simpa using len.symm
  exact ((Finset.sum_eq_sum_iff_of_le pos).mp ones x hx).symm

theorem repeated_word {α : Type*} {w : Multiset α} (h : ¬ w.Nodup) :
    ∃ (x : α) (v : Multiset α), w = x ::ₘ x ::ₘ v := by
  classical
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < w.count x by omega))
  rw [Multiset.count_cons_self] at hx
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (show 0 < v.count x by omega))
  exact ⟨x,u,rfl⟩

def wordHeight {N : ℕ} (w : Multiset (ZMod N)) : ℕ := (w.map ZMod.val).sum

theorem wordHeight_cast [NeZero N] (w : Multiset (ZMod N)) :
    (wordHeight w : ZMod N) = w.sum := by
  rw [wordHeight, Nat.cast_multiset_sum, Multiset.map_map]
  have e : (fun k : ℕ => (k : ZMod N)) ∘ ZMod.val = id := by
    funext x
    exact ZMod.natCast_zmod_val x
  rw [e,Multiset.map_id]

theorem card_le_wordHeight {A : Finset (ZMod N)} (positive : ∀ x ∈ A, 0 < x.val)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A) : w.card ≤ wordHeight w := by
  induction w using Multiset.induction_on with
  | empty => simp [wordHeight]
  | @cons x w ih =>
    have pos := positive _ (support x (Multiset.mem_cons_self _ _))
    have less := ih (fun y hy => support y (Multiset.mem_cons_of_mem hy))
    simp only [wordHeight, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at less ⊢
    omega

theorem carry_unique [NeZero N] {A : Finset (ZMod N)} {b : ℕ}
    (positive : ∀ x ∈ A, 0 < x.val)
    (stable : ∀ x ∈ A, x+x ∈ A)
    (wrap : ∀ x ∈ A, (x+x).val = x.val+x.val ∨ b ≤ (x+x).val)
    (small : wordHeight A.val < N + b)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ A)
    (len : w.card ≤ A.card) (height : b ≤ wordHeight w)
    (sum : w.sum = A.val.sum) : w = A.val := by
  by_cases nd : w.Nodup
  · have sub : w ≤ A.val := (Multiset.le_iff_subset nd).mpr (fun {_} hx => support _ hx)
    let rest := A.val - w
    have e : w+rest = A.val := add_tsub_cancel_of_le sub
    have hs : rest.sum = 0 := by
      have hh := congrArg Multiset.sum e
      rw [Multiset.sum_add,sum] at hh
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have ht : wordHeight w + wordHeight rest = wordHeight A.val := by
      rw [← e]
      simp [wordHeight]
    have lt : wordHeight rest < N := by omega
    have dv : N ∣ wordHeight rest :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((wordHeight_cast rest).trans hs)
    have hz : wordHeight rest = 0 :=
      Nat.eq_zero_of_dvd_of_lt dv lt
    have cs := card_le_wordHeight positive (w := rest)
      (fun x hx => Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
    have zr : rest = 0 := Multiset.card_eq_zero.mp (by omega)
    rwa [zr,add_zero] at e
  · obtain ⟨x,v,rfl⟩ := repeated_word nd
    have hx : x ∈ A := support _ (Multiset.mem_cons_self _ _)
    let W := (x+x) ::ₘ v
    have within : ∀ y ∈ W, y ∈ A := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact stable _ hx
      · exact support _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
    have shorter : W.card < (x ::ₘ x ::ₘ v).card := by simp [W]
    have bound : b ≤ wordHeight W := by
      simp only [W, wordHeight, Multiset.map_cons, Multiset.sum_cons] at height ⊢
      rcases wrap x hx with e | e <;> omega
    have sums : W.sum = A.val.sum := by simpa [W,add_assoc] using sum
    have eq := carry_unique positive stable wrap small within (shorter.le.trans len) bound sums
    rw [eq] at shorter
    exact (not_lt_of_ge len shorter).elim
termination_by w.card

theorem power_label_val (large : 2^(n-1) < N) {i : ℕ} (hi : i < n) :
    ((2 : ZMod N)^i).val = 2^i := by
  have cmp : 2^i < N :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ n-1)) large
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.val_natCast_of_lt cmp

theorem binary_positive (large : 2^(n-1) < N) :
    ∀ x ∈ binaryCoins n N, 0 < x.val := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
  rw [power_label_val large hi]
  positivity

theorem binary_height (large : 2^(n-1) < N) :
    wordHeight (binaryCoins n N).val + 1 = 2^n := by
  have inj : Set.InjOn (fun i => (2 : ZMod N)^i) ↑(range n) :=
    card_image_iff.mp ((binaryCoins_card_of_large large.le).trans (card_range _).symm)
  change (∑ x ∈ binaryCoins n N, x.val) + 1 = 2^n
  rw [binaryCoins, sum_image inj, ← powers_sum_add_one ℕ n]
  exact congrArg (· + 1) (sum_congr rfl fun _ hi => power_label_val large (mem_range.mp hi))

theorem binary_word_unique (large : 2^(n-1) < N)
    (eq : N + 2^j = 2^n) (hj : j < n)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ binaryCoins n N)
    (len : w.card ≤ n) (coins : 2^j ≤ w.card)
    (sum : w.sum = (binaryCoins n N).val.sum) : w = (binaryCoins n N).val := by
  have : NeZero N := ⟨(Nat.zero_le _ |>.trans_lt large).ne'⟩
  have pos := binary_positive large
  apply carry_unique (b := 2^j) pos _ _ _ support _ (coins.trans (card_le_wordHeight pos support)) sum
  · intro x hx
    simpa using binary_closed eq hj x hx
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp hx
    rw [← two_mul, ← pow_succ']
    by_cases h : i+1 = n
    · exact Or.inr (by rw [h,binary_wrap eq,power_label_val large hj])
    · exact Or.inl (by rw [power_label_val large (by omega : i+1 < n),
        power_label_val large hi, pow_succ, mul_two])
  · have := binary_height large
    omega
  · rwa [binaryCoins_card_of_large large.le]

theorem two_pow_strict_above (hn : 3 ≤ n) : n < 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [Nat.succ_sub_one]
    rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    omega

theorem binary_strict_large (hn : 3 ≤ n) (eq : N + 2^j = 2^n) (small : 2^j ≤ n) :
    2^(n-1) < N := by
  have := two_pow_strict_above hn
  rw [show 2^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]] at eq
  omega

theorem valid_pair {x y : ZMod N} (h : x ≠ y) : Valid ({x,y} : Finset (ZMod N)) := by
  intro f len total z hz
  simp [h] at len total
  have fx : f x = 1 := by
    by_contra hn
    have d : (f x = 0 ∧ f y = 2) ∨ (f x = 2 ∧ f y = 0) := by omega
    rcases d with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [hx,hy] at total <;> grind
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> omega

theorem valid_binary_of_deficit (hn : 2 ≤ n) (eq : N + 2^j = 2^n)
    (small : 2^j ≤ n) : Valid (binaryCoins n N) := by
  have hj : j < n := by
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  by_cases two : n = 2
  · subst n
    have large := large_binary_modulus eq hj
    have two := binaryCoins_card_of_large large
    obtain ⟨x,y,hxy,e⟩ := Finset.card_eq_two.mp two
    rw [e]
    exact valid_pair hxy
  have large := binary_strict_large (by omega) eq small
  apply valid_of_words
  intro w support len sum
  rw [binaryCoins_card_of_large large.le] at len
  exact binary_word_unique large eq hj support len.le (by omega) sum

theorem threshold_attained (n : ℕ) (hn : 2 ≤ n) :
    0 < threshold n ∧ ∃ A : Finset (ZMod (threshold n)), A.card = n ∧ Valid A := by
  have small : 2^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have short : 2^(Nat.log 2 n) < 2^n := small.trans_lt Nat.lt_two_pow_self
  have eq : threshold n + 2^(Nat.log 2 n) = 2^n := Nat.sub_add_cancel short.le
  have hj : Nat.log 2 n < n := by
    have : Nat.log 2 n < 2^(Nat.log 2 n) := Nat.lt_two_pow_self
    omega
  exact ⟨by omega, binaryCoins n (threshold n),
    binaryCoins_card_of_large (large_binary_modulus eq hj), valid_binary_of_deficit hn eq small⟩
end Research.Modulus
end

section
-- FormalReduction.Exception
namespace Research.Modulus
open Finset

variable {N r h : ℕ}

theorem split_insert_word {A : Finset (ZMod N)} {t : ZMod N}
    (w : Multiset (ZMod N)) (support : ∀ x ∈ w, x ∈ insert t A) :
    ∃ (k : ℕ) (v : Multiset (ZMod N)), (∀ x ∈ v, x ∈ A) ∧
        w = Multiset.replicate k t + v := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @cons x w ih =>
    obtain ⟨k,v,inside,rfl⟩ := ih (fun y hy => support y (Multiset.mem_cons_of_mem hy))
    have hx := support x (Multiset.mem_cons_self _ _)
    rcases mem_insert.mp hx with e | e
    · subst x
      exact ⟨k+1,v,inside,by rw [Multiset.replicate_succ,Multiset.cons_add]⟩
    · refine ⟨k,x ::ₘ v,?_,by rw [Multiset.add_cons]⟩
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact e
      · exact inside y hy

theorem odd_smul_involution {t : ZMod N} (order : t+t = 0)
    {k : ℕ} (odd : Odd k) : k • t = t := by
  obtain ⟨i,rfl⟩ := odd
  rw [add_nsmul,one_nsmul,mul_nsmul,two_nsmul,order,smul_zero,zero_add]

theorem evenCycle_height (large : 2^r < N) :
    wordHeight (evenCycle r N).val + 2 = 2^(r+1) := by
  have large' : 2^((r+1)-1) < N := by simpa
  have e : evenCycle r N = (range r).image (fun i => (2 : ZMod N)^(i+1)) := by
    ext x
    simp [mem_evenCycle,mem_image]
  have inj : Set.InjOn (fun i => (2 : ZMod N)^(i+1)) ↑(range r) := by
    apply card_image_iff.mp
    rw [← e,evenCycle_card large.le,card_range]
  change (∑ x ∈ evenCycle r N, x.val) + 2 = 2^(r+1)
  rw [e, sum_image inj]
  have same : (∑ i ∈ range r, ((2 : ZMod N)^(i+1)).val) = (∑ i ∈ range r, 2^i) * 2 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [power_label_val large' (Nat.succ_lt_succ (mem_range.mp hi)),pow_succ]
  rw [same,pow_succ,← powers_sum_add_one ℕ r,add_mul,one_mul]

theorem stable_cycle_shortest [NeZero N] {C : Finset (ZMod N)}
    (positive : ∀ x ∈ C, 0 < x.val)
    (cycle : C.image (fun x => x+x) = C)
    (height : wordHeight C.val = N)
    {w : Multiset (ZMod N)} (support : ∀ x ∈ w, x ∈ C)
    (nonempty : 1 ≤ w.card) (short : w.card ≤ C.card)
    (sum : w.sum = 0) : w = C.val := by
  have closed (x) (hx : x ∈ C) : x+x ∈ C := cycle ▸ mem_image_of_mem (fun z => z+z) hx
  have zero : C.val.sum = 0 := by rw [← wordHeight_cast,height,ZMod.natCast_self]
  exact carry_unique positive closed (fun x hx => Or.inr (positive _ (closed x hx)))
    (by omega : wordHeight C.val < N+1) support short
    (nonempty.trans (card_le_wordHeight positive support)) (sum.trans zero.symm)

theorem valid_insert_involution_iff [NeZero N] {C : Finset (ZMod N)}
    (size : 1 ≤ C.card)
    (positive : ∀ x ∈ C, 0 < x.val)
    (cycle : C.image (fun x => x+x) = C)
    (height : wordHeight C.val = N)
    {t : ZMod N} (order : t+t = 0) (hn : t ≠ 0)
    (π : ZMod N →+ ZMod 2) (parity : π t = 1)
    (even : ∀ x ∈ C, π x = 0) :
    Valid (insert t C) ↔ Even (C.card+1) := by
  have out := involution_outside_stable cycle order hn
  have zero : C.val.sum = 0 := by rw [← wordHeight_cast,height,ZMod.natCast_self]
  have one : (insert t C).val.sum = t := by rw [Finset.insert_val_of_notMem out,Multiset.sum_cons,zero,add_zero]
  have size' : (insert t C).card = C.card+1 := card_insert_of_notMem out
  constructor
  · intro hv
    by_contra he
    have odd : Odd (C.card+1) := Nat.not_even_iff_odd.mp he
    let w := Multiset.replicate (C.card+1) t
    have support : ∀ x ∈ w, x ∈ insert t C := by
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact mem_insert_self _ _
    have same := word_eq_of_valid hv support (by simp [w,size']) (by
      rw [one,Multiset.sum_replicate,odd_smul_involution order odd])
    have nd : w.Nodup := same ▸ (insert t C).nodup
    have count := Multiset.nodup_iff_count_le_one.mp nd t
    have cardinal : C.card+1 ≤ 1 := by simpa [w] using count
    omega
  · intro he
    apply valid_of_words
    intro w support len sum
    obtain ⟨k,v,inside,rfl⟩ := split_insert_word w support
    rw [Multiset.card_add,Multiset.card_replicate,size'] at len
    rw [Multiset.sum_add,Multiset.sum_replicate,one] at sum
    have vz : π v.sum = 0 := by
      clear len sum support
      induction v using Multiset.induction_on with
      | empty => simp
      | @cons x v ih =>
        rw [Multiset.sum_cons,map_add,even _ (inside _ (Multiset.mem_cons_self _ _)),
          ih (fun _ hx => inside _ (Multiset.mem_cons_of_mem hx)),zero_add]
    have p := congrArg π sum
    rw [map_add,map_nsmul,vz,parity,add_zero,nsmul_eq_mul,mul_one] at p
    have odd : Odd k := ZMod.natCast_eq_one_iff_odd.mp p
    rw [odd_smul_involution order odd] at sum
    have nz : 1 ≤ v.card := by
      obtain ⟨i,hi⟩ := odd
      obtain ⟨j,hj⟩ := he
      omega
    have bound : v.card ≤ C.card := by
      obtain ⟨i,hi⟩ := odd
      omega
    have total : v.sum = 0 := add_left_cancel (sum.trans (add_zero _).symm)
    have eq := stable_cycle_shortest positive cycle height inside nz bound total
    have card : v.card = C.card := congrArg Multiset.card eq
    rw [show k = 1 by omega,eq,Finset.insert_val_of_notMem out]
    simp

theorem even_exception_valid_iff [NeZero h]
    (eq : h+1 = 2^r) (hr : 3 ≤ r) :
    Valid (insert (h : ZMod (2*h)) (evenCycle r (2*h))) ↔ Even (r+1) := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have large : 2^r < 2*h := by omega
  have mod : 2*h + 2 = 2^(r+1) := by rw [pow_succ]; omega
  have size := evenCycle_card large.le
  have pos : ∀ x ∈ evenCycle r (2*h), 0 < x.val := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_evenCycle.mp hx
    rw [power_label_val (by simpa : 2^((r+1)-1) < 2*h) (Nat.succ_lt_succ hi)]
    positivity
  have stable := evenCycle_stable mod (by omega)
  have height : wordHeight (evenCycle r (2*h)).val = 2*h := by
    have := evenCycle_height large
    omega
  let π := ZMod.castHom (dvd_mul_right 2 h) (ZMod 2)
  have parity : π (h : ZMod (2*h)) = 1 := by
    rw [map_natCast,ZMod.natCast_eq_one_iff_odd]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [pow_succ] at eq
    exact ⟨2^k-1,by omega⟩
  have even : ∀ x ∈ evenCycle r (2*h), π x = 0 := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    rw [map_mul,map_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul]
  have criterion := valid_insert_involution_iff (by omega : 1 ≤ (evenCycle r (2*h)).card)
    pos stable height (half_add_half h) half_ne_zero π.toAddMonoidHom parity even
  rwa [size] at criterion

theorem cycleWithInvolutionParity_proved : CycleWithInvolutionParity := by
  intro n hn
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ n-1 by omega)
  have : NeZero (2^(n-1)-1) := ⟨by omega⟩
  have eq := even_exception_valid_iff (h := 2^(n-1)-1) (r := n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at eq
  exact eq

end Research.Modulus
end

section
-- FormalReduction.Result
namespace Research.Modulus
open Finset

variable {N : ℕ} {A : Finset (ZMod N)}

theorem BinaryForm.valid (form : BinaryForm A) (hn : 2 ≤ A.card) : Valid A := by
  obtain ⟨j,_,eq,bound,aff⟩ := form
  exact aff.symm.valid (valid_binary_of_deficit hn eq bound)

theorem EvenException.valid (form : EvenException A) (hn : 4 ≤ A.card) : Valid A := by
  obtain ⟨even,h,rfl,eq,aff⟩ := form
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ A.card-1 by omega)
  have : NeZero h := ⟨by omega⟩
  apply aff.symm.valid
  apply (even_exception_valid_iff eq (by omega)).mpr
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ A.card)]

theorem classification_iff (base : InjectiveBaseTheorem)
    (hN : 0 < N) (hn : 6 ≤ A.card) (short : N < 2^A.card) :
    Valid A ↔ BinaryForm A ∨ EvenException A := by
  refine ⟨classification_of_injective_base base smallReduction_proved hN hn short, ?_⟩
  rintro (binary | exceptional)
  · exact binary.valid (by omega)
  · exact exceptional.valid (by omega)

theorem minimum_from_injective (base : InjectiveBaseTheorem) : MinimumConjecture :=
  minimum_of_injective_base base smallReduction_proved

theorem least_modulus_from_injective (base : InjectiveBaseTheorem)
    (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ B : Finset (ZMod M), B.card = n ∧ Valid B}
      (threshold n) := by
  refine ⟨threshold_attained n hn,?_⟩
  rintro M ⟨hm,B,size,hv⟩
  exact le_of_not_gt (fun lt => minimum_from_injective base n M hn hm lt B size hv)

theorem least_modulus_small (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 5) :
    IsLeast {M : ℕ | 0 < M ∧ ∃ B : Finset (ZMod M), B.card = n ∧ Valid B}
      (threshold n) := by
  refine ⟨threshold_attained n lo,?_⟩
  rintro M ⟨hm,B,size,hv⟩
  subst n
  by_cases lt : M < 2^B.card
  · exact Small.small_minimum hm lo hi lt hv
  · exact le_trans (Nat.sub_le _ _) (le_of_not_gt lt)

end Research.Modulus
end
