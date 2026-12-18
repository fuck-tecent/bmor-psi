import Conjectures.ArxivProblems.UniqueModulus.FormalReductionBinaryLift
import Conjectures.ArxivProblems.UniqueModulus.EndpointWitnesses

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Small
namespace Research.Modulus.Small
open Finset

def shiftMask (N mask a : ℕ) : ℕ :=
  (mask <<< a) ||| (mask >>> (N-a))

def shifts (N mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => shiftMask N mask a ||| shifts N mask xs

def layer (N : ℕ) (xs : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts N (layer N xs k) xs

def accepts (N : ℕ) (xs : List ℕ) : Bool :=
  xs.all (fun a => !(layer N (xs.erase a) xs.length).testBit (xs.sum % N))

def anchored (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[0]]
  | k+1 => (anchored N k).flatMap fun pre =>
      let lo := pre.getLast?.getD 0 + 1
      (List.range' lo (N-lo)).filterMap fun x =>
        let l := pre ++ [x]
        if accepts N l then some l else none

def binaryTest (N : ℕ) (xs : List ℕ) : Bool :=
  xs.any fun y => xs.any fun z =>
    let u := (z + N - y) % N
    Nat.gcd u N == 1 && (List.range xs.length).all (fun i => (u*(2^i-1)+y) % N ∈ xs)

def choices (m : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => (choices m xs).flatMap fun ys => [x::ys, (x+m)::ys]

def liftTest (m : ℕ) (xs : List ℕ) : Bool :=
  (choices m xs).any fun ys => accepts (2*m) (m::ys)

def classified (m : ℕ) : Bool :=
  (anchored m 4).all fun xs => binaryTest m xs || !liftTest m xs

def emptyRange (k a c : ℕ) : Bool :=
  (List.range' a c).all fun N => (anchored N k).isEmpty
end Research.Modulus.Small
end

section
-- FormalReduction.SmallProof
namespace Research.Modulus.Small
open Finset

variable {N : ℕ} {xs : List ℕ}

def board (N : ℕ) (xs : List ℕ) : Finset (ZMod N) :=
  (xs.map Nat.cast).toFinset

theorem mem_board {x : ZMod N} : x ∈ board N xs ↔ ∃ a ∈ xs, (a : ZMod N) = x := by
  simp [board]

theorem board_mono {ys : List ℕ} (h : xs ⊆ ys) : board N xs ⊆ board N ys := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_board.mp hx
  exact mem_board.mpr ⟨a,h ha,rfl⟩

theorem cast_inj (bound : ∀ a ∈ xs, a < N) {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : (a : ZMod N) = b) : a = b := by
  have e := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (bound a ha),ZMod.val_natCast_of_lt (bound b hb)] at e

theorem shifts_eq (bound : ∀ a ∈ xs, a < N) (mask : ℕ) :
    shifts N mask xs = Witness.shifts mask (xs.map (Nat.cast : ℕ → ZMod N)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [shifts,List.map_cons,Witness.shifts,shiftMask,
      ZMod.val_natCast_of_lt (bound a List.mem_cons_self),
      ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))]

theorem layer_eq (bound : ∀ a ∈ xs, a < N) (k : ℕ) :
    layer N xs k = Witness.layer (xs.map (Nat.cast : ℕ → ZMod N)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [layer,Witness.layer,ih,shifts_eq bound]

variable [NeZero N]

theorem accepts_of_valid (bound : ∀ a ∈ xs, a < N) (nd : xs.Nodup)
    (hv : Valid (board N xs)) : accepts N xs = true := by
  refine List.all_eq_true.mpr ?_
  intro a ha
  have eraseBound (b : ℕ) (hb : b ∈ xs.erase a) : b < N :=
    bound b (List.mem_of_mem_erase hb)
  rw [layer_eq eraseBound,Bool.not_eq_true']
  by_contra! h
  have hit := Bool.eq_true_of_not_eq_false h
  obtain ⟨w,length,allowed,total⟩ := Witness.layer_witness _ _ _ hit
  have mapnd : (xs.map (Nat.cast : ℕ → ZMod N)).Nodup :=
    nd.map_on fun _ hx _ hy => cast_inj bound hx hy
  have card : (board N xs).card = xs.length := by
    rw [board,List.toFinset_card_of_nodup mapnd,List.length_map]
  have sum : (board N xs).val.sum = (↑(xs.sum % N) : ZMod N) := by
    rw [board,List.toFinset_val,List.dedup_eq_self.mpr mapnd,Multiset.sum_coe,
      ZMod.natCast_mod,Nat.cast_list_sum]
  have within : ∀ x ∈ (↑w : Multiset (ZMod N)), x ∈ board N xs := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (allowed x (Multiset.mem_coe.mp hx))
    exact mem_board.mpr ⟨b,List.mem_of_mem_erase hb,rfl⟩
  have same := word_eq_of_valid hv within (by simpa [card])
    (by rw [Multiset.sum_coe,total,sum])
  have present : (a : ZMod N) ∈ w :=
    Multiset.mem_coe.mp (same.symm ▸ (mem_val.mpr (mem_board.mpr ⟨a,ha,rfl⟩)))
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (allowed _ present)
  have e : b = a := cast_inj bound (List.mem_of_mem_erase hb) ha eq
  exact nd.not_mem_erase (e ▸ hb)

theorem mem_anchored (bound : ∀ a ∈ xs, a < N) (pw : xs.Pairwise (· < ·))
    (zero : 0 ∈ xs) (hv : Valid (board N xs)) : xs ∈ anchored N (xs.length-1) := by
  induction xs using List.reverseRecOn with
  | nil => simp at zero
  | append_singleton pre x ih =>
    by_cases h : pre = []
    · subst pre
      simp at zero
      subst x
      simp [anchored]
    have xlt := bound x (by simp)
    have hlast := (List.pairwise_append.mp pw).2.2 _ (List.getLast_mem h) x (by simp)
    have zpre : 0 ∈ pre := by
      simp at zero
      rcases zero with hz | hz
      · exact hz
      · omega
    have sub : pre ⊆ pre ++ [x] := fun _ ha => List.mem_append_left _ ha
    have mem := ih (fun a ha => bound a (sub ha)) (List.pairwise_append.mp pw).1 zpre
      (valid_restrict hv (board_mono sub))
    have step : (pre ++ [x]).length-1 = pre.length-1+1 := by
      have pos := List.length_pos_iff.mpr h
      simp
      omega
    rw [step,anchored]
    refine List.mem_flatMap.mpr ⟨pre,mem,List.mem_filterMap.mpr ⟨x,?_,?_⟩⟩
    · rw [List.getLast?_eq_some_getLast h]
      simp only [Option.getD_some]
      refine List.mem_range'.mpr ⟨x-(pre.getLast h+1),by omega,?_⟩
      rw [one_mul]
      omega
    · simp [accepts_of_valid bound pw.nodup hv]

theorem anchored_representation {A : Finset (ZMod N)} (hv : Valid A) (zero : 0 ∈ A) :
    ∃ xs ∈ anchored N (A.card-1), board N xs = A ∧ xs.length = A.card ∧
      xs.Nodup ∧ ∀ x ∈ xs, x < N := by
  let S := A.image ZMod.val
  let xs := S.sort (· ≤ ·)
  have mem (x : ℕ) : x ∈ xs ↔ ∃ y ∈ A, y.val = x := by simp [xs,S]
  have eq : board N xs = A := by
    ext x
    rw [mem_board]
    constructor
    · rintro ⟨n,hn,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (mem n).mp hn
      simpa using hy
    · intro hx
      exact ⟨x.val,(mem _).mpr ⟨x,hx,rfl⟩,ZMod.natCast_zmod_val _⟩
  have length : xs.length = A.card := by
    rw [show xs = S.sort (· ≤ ·) from rfl,Finset.length_sort]
    exact card_image_of_injective _ (ZMod.val_injective N)
  have pw : xs.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have bound : ∀ x ∈ xs, x < N := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := (mem x).mp hx
    exact ZMod.val_lt _
  refine ⟨xs,?_,eq,length,pw.nodup,bound⟩
  rw [← length]
  exact mem_anchored bound pw ((mem _).mpr ⟨0,zero,ZMod.val_zero⟩) (eq.symm ▸ hv)

end Research.Modulus.Small
end

section
-- FormalReduction.LiftTest
namespace Research.Modulus.Small
open Finset

variable {N m : ℕ} {xs : List ℕ}

theorem binaryTest_sound (card : (board N xs).card = xs.length)
    (large : 2^(xs.length-1) ≤ N) (h : binaryTest N xs = true) :
    AffineEquivalent (board N xs) (binaryCoins xs.length N) := by
  obtain ⟨y,_,hz⟩ := List.any_eq_true.mp h
  obtain ⟨z,_,hc⟩ := List.any_eq_true.mp hz
  let u := (z+N-y) % N
  change (Nat.gcd u N == 1 && (List.range xs.length).all
    (fun i => (u*(2^i-1)+y) % N ∈ xs)) = true at hc
  rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
  have unit : IsUnit (u : ZMod N) :=
    (ZMod.isUnit_iff_coprime u N).mpr (Nat.coprime_iff_gcd_eq_one.mpr hc.1)
  apply AffineEquivalent.symm
  refine ⟨u,(y : ZMod N)-u,unit,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_binaryCoins.mp ht
    refine mem_board.mpr ⟨(u*(2^i-1)+y) % N,of_decide_eq_true (hc.2 i (List.mem_range.mpr hi)),?_⟩
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_pow i 2 (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [card_image_of_injective _ (affine_injective unit _),binaryCoins_card_of_large large,card]

theorem choices_complete {f : ℕ → ℕ} (choice : ∀ x, f x = x ∨ f x = x+m) :
    xs.map f ∈ choices m xs := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [choices,List.map_cons]
    refine List.mem_flatMap.mpr ⟨xs.map f,ih,?_⟩
    rcases choice x with h | h <;> simp [h]

variable [NeZero m] {A : Finset (ZMod (2*m))}

theorem representative_exists (zero : 0 ∈ A) {x : ℕ}
    (mem : (x : ZMod m) ∈ A.image (foldMap m)) :
    (x : ZMod (2*m)) ∈ A.erase ↑m ∨ ((x+m : ℕ) : ZMod (2*m)) ∈ A.erase ↑m := by
  obtain ⟨y,hy,he⟩ := mem_image.mp mem
  obtain ⟨w,hw,e⟩ : ∃ w ∈ A.erase (m : ZMod (2*m)), foldMap m w = (x : ZMod m) := by
    by_cases h : y = m
    · subst y
      rw [map_natCast,ZMod.natCast_self] at he
      exact ⟨0,mem_erase.mpr ⟨half_ne_zero.symm,zero⟩,(map_zero _).trans he⟩
    · exact ⟨y,mem_erase.mpr ⟨h,hy⟩,he⟩
  rcases foldMap_kernel (w-(x : ZMod (2*m))) (by rw [map_sub,map_natCast,e,sub_self]) with e | e
  · left
    rwa [← sub_eq_zero.mp e]
  · right
    rw [Nat.cast_add,add_comm,← sub_eq_iff_eq_add.mp e]
    exact hw

theorem liftTest_complete (hv : Valid A) (zero : 0 ∈ A)
    (down : board m xs = A.image (foldMap m)) (len : xs.length+1 = A.card)
    (nd : xs.Nodup) (bound : ∀ x ∈ xs, x < m) (mate : (m : ZMod (2*m)) ∈ A) :
    liftTest m xs = true := by
  let f (x : ℕ) := if (x : ZMod (2*m)) ∈ A.erase ↑m then x else x+m
  have options (x : ℕ) : f x = x ∨ f x = x+m := by unfold f; split <;> simp
  have reach (x : ℕ) (hx : x ∈ xs) : (f x : ZMod (2*m)) ∈ A.erase ↑m := by
    have mem : (x : ZMod m) ∈ A.image (foldMap m) := by
      rw [← down]
      exact mem_board.mpr ⟨x,hx,rfl⟩
    unfold f
    split
    · assumption
    · exact (representative_exists zero mem).resolve_left (by assumption)
  have project (x : ℕ) : (f x : ZMod m) = x := by
    rcases options x with h | h <;> simp [h]
  have mapped : (xs.map f).Nodup := by
    apply nd.map_on
    intro x hx y hy eq
    exact cast_inj bound hx hy (by rw [← project x,← project y,eq])
  have nd' : (m::xs.map f).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,mapped⟩
    intro mem
    obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
    exact (mem_erase.mp (reach x hx)).1 (congrArg Nat.cast e)
  have bound' (z : ℕ) (hz : z ∈ m::xs.map f) : z < 2*m := by
    rcases List.mem_cons.mp hz with h | hz
    · have := NeZero.pos m
      omega
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have := bound x hx
    rcases options x with h | h <;> omega
  have full : board (2*m) (m::xs.map f) = A := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_board.mp hz
      rcases List.mem_cons.mp ha with h | ha
      · rwa [h]
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        exact mem_of_mem_erase (reach x hx)
    · have nodup : ((m::xs.map f).map (Nat.cast : ℕ → ZMod (2*m))).Nodup :=
        nd'.map_on fun _ hx _ hy => cast_inj bound' hx hy
      rw [board,List.toFinset_card_of_nodup nodup,List.length_map,List.length_cons,
        List.length_map,len]
  exact List.any_eq_true.mpr ⟨xs.map f,choices_complete options,
    accepts_of_valid bound' nd' (full.symm ▸ hv)⟩

end Research.Modulus.Small
end
