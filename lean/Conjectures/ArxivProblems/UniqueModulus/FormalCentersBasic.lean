import Conjectures.ArxivProblems.UniqueModulus.FormalExchangeData
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionProjection

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalCenters.Basic
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def shift (A : Finset (ZMod M)) (c : ZMod M) := A.image fun x => x-c

lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩

lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩

@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm

@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩

@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp

lemma shift_step (b a c : ZMod M) : step (b-c) (a-c) = step b a - c := by
  unfold step; abel

lemma shift_domain (A : Finset (ZMod M)) (b c : ZMod M) :
    domain (shift A c) (b-c) = shift (domain A b) c := by
  ext x
  rw [mem_domain,mem_shift,mem_shift,mem_shift,mem_domain]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

lemma shift_domain_zero (A : Finset (ZMod M)) (c : ZMod M) :
    domain (shift A c) 0 = shift (domain A c) c := by simpa using shift_domain A c c

def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)

def starts (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c

def ends (A : Finset (ZMod M)) (c : ZMod M) :=
  (starts A c).image (step c)

def isolated (A : Finset (ZMod M)) (c : ZMod M) :=
  domain A c \ (starts A c ∪ ends A c)

lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter

lemma shift_starts (A : Finset (ZMod M)) (b c : ZMod M) :
    starts (shift A c) (b-c) = shift (starts A b) c := by
  ext x
  rw [mem_starts,shift_domain,mem_shift,mem_shift,mem_shift,mem_starts]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

lemma shift_starts_zero (A : Finset (ZMod M)) (c : ZMod M) :
    starts (shift A c) 0 = shift (starts A c) c := by simpa using shift_starts A c c

lemma shift_outputs (A : Finset (ZMod M)) (b c : ZMod M) :
    outputs (shift A c) (b-c) = shift (outputs A b) c := by
  rw [outputs,shift_domain,shift,outputs,shift,image_image,image_image]
  congr 1
  funext x
  exact shift_step b x c

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..

lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2

lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)

lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e

lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩

lemma occupancy (board : Board A) (c : ZMod M) :
    2*(domain A c).card ≤ A.card + (starts A c).card := by
  have sub := card_le_card (union_subset (domain_sub A c) (outputs_sub A c))
  have eq := card_union_add_card_inter (domain A c) (outputs A c)
  rw [← ends_eq,ends_card board,outputs_card board] at eq
  omega

def NoFour (A : Finset (ZMod M)) : Prop :=
  ∀ c b, b ∈ domain A c → step c b ∈ domain A c →
    step c (step c b) ∈ domain A c →
    ¬ [b,step c b,step c (step c b),step c (step c (step c b))].Nodup

def Short (A : Finset (ZMod M)) (c : ZMod M) : Prop :=
  ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c

lemma Short.disjoint (h : Short A c) : Disjoint (starts A c) (ends A c) := by
  refine disjoint_left.mpr ?_
  intro x hs he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hy,hx⟩ := mem_starts.mp hy
  exact h y hy hx (mem_starts.mp hs).2

lemma Short.isolated_count (board : Board A) (h : Short A c) :
    (isolated A c).card + 2*(starts A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  rw [isolated,two_mul]
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint h.disjoint,ends_card board c] at eq
  exact eq

lemma Short.translate (h : Short A c) : Short (shift A c) 0 := by
  rw [← show c-c = 0 by abel]
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, x = y-c := ⟨x+c,(add_sub_cancel_right ..).symm⟩
  simpa only [shift_domain,shift_step,sub_mem_shift] using h y

end
end FormalCenters
end

section
-- FormalCenters.Splits
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {w v : Multiset (ZMod M)} {r s : ℕ}

def Capacity (A : Finset (ZMod M)) (c : ZMod M) (w : Multiset (ZMod M)) (r : ℕ) : Prop :=
  ∀ j ≤ r, ∃ v, Supported A v ∧ v.card = w.card + j ∧ v.sum = w.sum + j • c ∧
    (0 < j → ¬ v.Nodup)

lemma cap_zero (hw : Supported A w) (c : ZMod M) : Capacity A c w 0 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨w,hw,by simp,by simp,by simp⟩

lemma cap_empty (A : Finset (ZMod M)) (c : ZMod M) : Capacity A c 0 0 :=
  cap_zero (by intro x hx; simp at hx) c

lemma Capacity.weaken (h : Capacity A c w r) (le : s ≤ r) : Capacity A c w s :=
  fun _ hj => h _ (hj.trans le)

lemma Capacity.add (h : Capacity A c w r) (g : Capacity A c v s) :
    Capacity A c (w+v) (r+s) := by
  intro j hj
  let i := min j r
  let k := j-i
  have ki : i + k = j := by dsimp [i,k]; omega
  obtain ⟨u,hu,cu,su,du⟩ := h i (min_le_right ..)
  obtain ⟨t,ht,ct,st,dt⟩ := g k (by dsimp [i,k]; omega)
  refine ⟨u+t,hu.add ht,?_,?_,?_⟩
  · rw [Multiset.card_add,cu,ct,Multiset.card_add]; omega
  · rw [Multiset.sum_add,su,st,Multiset.sum_add,← ki, add_smul]
    abel
  · intro jpos hn
    obtain ⟨nd,nd',_⟩ := Multiset.nodup_add.mp hn
    by_cases h : 0 < i
    · exact du h nd
    · exact dt (by omega) nd'

lemma Capacity.before (hx : x ∈ A) (hy : step c x ∈ A)
    (h : Capacity A c ({x} + {x}) r) : Capacity A c {step c x} (r+1) := by
  intro j hj
  cases j with
  | zero =>
    exact cap_zero (A:=A) (w:={step c x}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c 0 le_rfl
  | succ k =>
    obtain ⟨v,hv,len,sum,rep⟩ := h k (by omega)
    by_cases eq : k = 0
    · subst k
      refine ⟨x ::ₘ x ::ₘ 0,?_,by simp,?_,by simp⟩
      · exact fun a ha => (by simpa using ha : a = x) ▸ hx
      · simp [step]
    · refine ⟨v,hv,?_,?_,fun _ => rep (by omega)⟩
      · simp at len ⊢; omega
      · simp only [Multiset.sum_add, Multiset.sum_singleton] at sum ⊢
        rw [sum,step,succ_nsmul]; abel

lemma cap_single (hx : x ∈ A) (c : ZMod M) : Capacity A c {x} 0 :=
  cap_zero (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c

lemma cap_step (hx : x ∈ domain A c) : Capacity A c {step c x} 1 := by
  obtain ⟨xA,yA⟩ := mem_domain.mp hx
  exact ((cap_single xA c).add (cap_single xA c)).before xA yA

lemma cap_output (hx : x ∈ outputs A c) : Capacity A c {x} 1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact cap_step hy

lemma cap_start (hx : x ∈ starts A c) : Capacity A c {step c (step c x)} 3 := by
  obtain ⟨xD,yD⟩ := mem_starts.mp hx
  obtain ⟨yA,zA⟩ := mem_domain.mp yD
  exact ((cap_step xD).add (cap_step xD)).before yA zA

lemma cap_sum (S : Finset (ZMod M)) (f : ZMod M → ℕ)
    (h : ∀ x ∈ S, Capacity A c {x} (f x)) :
    Capacity A c S.val (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using cap_empty A c
  | @insert x S hx ih =>
    have g := h x (mem_insert_self ..)
    have k := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [sum_insert hx,insert_val_of_notMem hx]
    simpa using g.add k

lemma cap_outputs (sub : S ⊆ outputs A c) : Capacity A c S.val S.card := by
  simpa using cap_sum S (fun _ => 1) (fun _ hx => cap_output (sub hx))

lemma Capacity.more (h : Capacity A c v r) (hw : Supported A w) (cover : v ≤ w) :
    Capacity A c w r := by
  have g : Supported A (w-v) := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have f := (cap_zero g c).add h
  rwa [zero_add,tsub_add_cancel_of_le cover] at f

theorem split_outputs {F : Finset (ZMod M)} (hw : Supported A w)
    (sub : F ⊆ outputs A c) (cover : F.val ≤ w) :
    ∃ v, Supported A v ∧ v.card = w.card + F.card ∧ v.sum = w.sum + F.card • c ∧
      w - F.val ≤ v ∧ (F.Nonempty → ¬ v.Nodup) := by
  obtain ⟨u,hu,cu,su,du⟩ := cap_outputs sub F.card le_rfl
  let t := w-F.val
  have ht : Supported A t := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have hh : t + F.val = w := tsub_add_cancel_of_le cover
  refine ⟨t+u,ht.add hu,?_,?_,Multiset.le_add_right t u,?_⟩
  · rw [Multiset.card_add,cu,← add_assoc,← Multiset.card_add,hh]
  · rw [Multiset.sum_add,su,← add_assoc,← Multiset.sum_add,hh]
  · exact fun g h => du (card_pos.mpr g) (Multiset.nodup_add.mp h).2.1

end

end FormalCenters
end

section
-- FormalCenters.Cycles
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

lemma impossible_cap {w : Multiset (ZMod M)} {r j : ℕ} (hv : Valid A)
    (h : Capacity A c w r) (pos : 0 < j) (le : j ≤ r)
    (len : w.card + j = A.card) (sum : w.sum + j • c = A.val.sum) : False := by
  obtain ⟨v,hv',kv,sv,dv⟩ := h j le
  have eq := word_eq_of_valid hv hv' (kv.trans len) (sv.trans sum)
  exact dv pos (eq.symm ▸ A.nodup)

lemma impossible_deletion (hv : Valid A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c)
    (can : Capacity A c (A\S).val S.card) : False := by
  refine impossible_cap hv can (card_pos.mpr some) le_rfl (card_sdiff_add_card_eq_card sub) ?_
  rw [← sum]
  exact congrArg Prod.fst (val_complement sub)

lemma zero_sum_bound (board : Board A) (sub : S ⊆ A) (some : S.Nonempty)
    (sum : S.val.sum = S.card • c) : (domain A c).card < 2*S.card := by
  by_contra! h
  have k := card_le_card (show outputs A c ∩ S ⊆ S from inter_subset_right)
  have f := card_sdiff_add_card_inter (outputs A c) S
  rw [outputs_card board] at f
  have hc := cap_outputs (show outputs A c \ S ⊆ outputs A c from sdiff_subset)
  have sub' : outputs A c \ S ⊆ A \ S := fun _ hx =>
    mem_sdiff.mpr ⟨outputs_sub A c (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  exact impossible_deletion board.valid sub some sum
    ((hc.weaken (s:=S.card) (by omega)).more
      (Supported.of_sub (show A\S ⊆ A from sdiff_subset)) (val_le_iff.mpr sub'))

lemma step_ne (out : c ∉ A) (h : b ∈ A) : step c b ≠ b := by
  intro e
  have f : b = c := by unfold step at e; linear_combination e
  exact out (f ▸ h)

lemma is_two_cycle (c b : ZMod M) : step c (step c b) = b ↔ step c b + b = 2*c := by
  unfold step
  constructor <;> intro e <;> linear_combination e

lemma three_sum (e : step c (step c (step c b)) = b) :
    b + (step c b + step c (step c b)) = 3*c := by
  unfold step at *
  linear_combination e

lemma no_two (board : Board A) (size : 4 ≤ (domain A c).card) (hb : b ∈ domain A c) :
    step c (step c b) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  obtain ⟨hb,ha⟩ := mem_domain.mp hb
  have ne := step_ne out hb
  let S := ({step c b,b} : Finset _)
  have sub : S ⊆ A := insert_subset ha (singleton_subset_iff.mpr hb)
  have k : S.card = 2 := by simp [S,ne]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,sum_pair ne,nsmul_eq_mul]
    simpa using (is_two_cycle c b).mp e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega

lemma no_three (board : Board A) (size : 6 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c) :
    step c (step c (step c b)) ≠ b := by
  intro e
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have bA := (mem_domain.mp hb).1
  obtain ⟨aA,dA⟩ := mem_domain.mp ha
  have ba := Ne.symm (step_ne out bA)
  have bd := Ne.symm (no_two board (by omega) hb)
  have ad := Ne.symm (step_ne out aA)
  let S := ({b,step c b,step c (step c b)} : Finset _)
  have sub : S ⊆ A := insert_subset bA (insert_subset aA (singleton_subset_iff.mpr dA))
  have k : S.card = 3 := by simp [S,ba,bd,ad]
  have sum : S.val.sum = S.card • c := by
    rw [k,val_sum_id,nsmul_eq_mul]
    simpa [S,ba,bd,ad] using three_sum e
  have g := zero_sum_bound board sub (card_pos.mp (by omega)) sum
  omega

lemma NoFour.return_third (h : NoFour A) (board : Board A)
    (size : 4 ≤ (domain A c).card)
    (hb : b ∈ domain A c) (ha : step c b ∈ domain A c)
    (hd : step c (step c b) ∈ domain A c) :
    step c (step c (step c b)) = b := by
  by_contra ne
  have out := center_outside board (show 2 ≤ (domain A c).card by omega)
  have f := step_ne out (mem_domain.mp hb).1
  have g := step_ne out (mem_domain.mp ha).1
  have k := step_ne out (mem_domain.mp hd).1
  exact h c b hb ha hd (by simp [Ne.symm f,Ne.symm g,Ne.symm k,
    Ne.symm (no_two board size hb),Ne.symm (no_two board size ha),Ne.symm ne])

theorem short_at_six (board : Board A) (h : NoFour A) (size : 6 ≤ (domain A c).card) :
    Short A c := by
  intro b hb ha hd
  exact no_three board size hb ha (h.return_third board (by omega) hb ha hd)

end

end FormalCenters
end
