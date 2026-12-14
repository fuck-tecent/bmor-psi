import Mathlib
import Conjectures.Erdos.P52.Part015
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part026
import Conjectures.Erdos.P52.Part029

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

def arc (n start len j : ℕ) := decide ((j+start) % n < len)

set_option maxHeartbeats 4000000 in
lemma antipodes (h : 0 < n) (z : ℕ) :
    let r := z % n
    (z % (2*n) = r ∧ (z+n) % (2*n) = r+n) ∨ (z % (2*n) = r+n ∧ (z+n) % (2*n) = r) := by
  have d : n ∣ 2*n := dvd_mul_left .. 
  have e := Nat.mod_mod_of_dvd z d
  have g : (z % (2*n)+n) % (2*n) = (z+n) % (2*n) := Nat.mod_add_mod ..
  dsimp
  rw [← e,← g]
  set x := z % (2*n)
  have u : x < 2*n := Nat.mod_lt _ (by omega)
  by_cases k : x < n
  · exact .inl (by rw [Nat.mod_eq_of_lt k,Nat.mod_eq_of_lt (show x+n < 2*n by omega)]; exact ⟨rfl,rfl⟩)
  · have s : x % n = x-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have t : (x+n) % (2*n) = x-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    exact .inr (by omega)

set_option maxHeartbeats 4000000 in
lemma split_arc (h : 0 < n) (s k i : ℕ) :
    (min (arc (2*n) s k i) (arc (2*n) s k (i+n)) = arc n s (k-n) i) ∧
    (max (arc (2*n) s k i) (arc (2*n) s k (i+n)) = arc n s (min k n) i) := by
  have a (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
  have b (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl
  simp only [a,b,arc,← Bool.decide_and,← Bool.decide_or,decide_eq_decide]
  rw [show i+n+s = i+s+n by omega]
  have r := Nat.mod_lt (i+s) h
  rcases antipodes h (i+s) with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> omega

set_option maxHeartbeats 4000000 in
lemma joined_arc {a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2*n) :
    arc (2*n) (n+a) (a+b) i =
      if i < n then decide (n-a ≤ i) else decide (i-n < b) := by
  unfold arc
  by_cases h : i < n-a
  · rw [ite_eq_left (by omega),Nat.mod_eq_of_lt (by omega),decide_eq_decide]
    omega
  have u : (i+(n+a)) % (2*n) = i+a-n := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [u]
  split <;> rw [decide_eq_decide] <;> omega

end SumProductProof.Bitonic

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

def circle (b s k : ℕ) : Block b Bool := fun i => arc (2^b) s k i.val
def run (b : ℕ) (u : Bool) (k : ℕ) : Block b Bool := fun i =>
  if u then decide (2^b-k ≤ i.val) else decide (i.val < k)

set_option maxHeartbeats 4000000 in
lemma divide (b s k : ℕ) (u : Bool) :
    pair u (circle (b+1) s k) =
      circle b s (if u then k-2^b else min k (2^b)) := by
  funext i
  have split := split_arc (by positivity : 0 < (2:ℕ)^b) s k i.val
  simp only [pair,choose,circle,left,right,twice]
  cases u
  · exact split.2
  · exact split.1

set_option maxHeartbeats 4000000 in
lemma merge_circle (b s k : ℕ) (u : Bool) (e : k ≤ 2^b) :
    merge b u (circle b s k) = run b u k := by
  induction b generalizing k with
  | zero =>
    funext i
    have r : i.val = 0 := by have := i.isLt; simp at this; omega
    cases u <;> simp [merge,circle,arc,run] <;> omega
  | succ b ih =>
    have := twice b
    have g (v : Bool) : (if v then k-2^b else min k (2^b)) ≤ 2^b := by split <;> omega
    rw [merge,divide,divide,ih _ (g u),ih _ (g (!u))]
    apply halves <;> simp only [join_first,join_second] <;> funext i
    all_goals
      have := i.isLt
      cases u <;> simp only [Function.comp_apply,run,left,right,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true] <;> apply decide_eq_decide.mpr <;> omega

set_option maxHeartbeats 4000000 in
lemma join_runs (k l : ℕ) (a : k ≤ 2^b) (d : l ≤ 2^b) :
    join (run b true k) (run b false l) = circle (b+1) (2^b+k) (k+l) := by
  funext i
  have r := joined_arc a d (i:=i.val) (i.isLt.trans_eq (twice b))
  change _ = arc (2^(b+1)) _ _ _
  simp only [twice,r]
  unfold join
  split <;> rfl

set_option maxHeartbeats 4000000 in
lemma sorted_binary (u : Bool) (x : Block b Bool) : ∃ k ≤ 2^b, sort b u x = run b u k := by
  induction b generalizing u with
  | zero =>
    refine ⟨(x 0).toNat,by cases x 0 <;> decide,?_⟩
    funext i
    have g : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
    rw [g]
    cases e : x 0 <;> cases u <;> simp [sort,run,e]
  | succ b ih =>
    obtain ⟨k,a,h⟩ := ih true (x ∘ left)
    obtain ⟨l,d,g⟩ := ih false (x ∘ right)
    have p : k+l ≤ 2^(b+1) := by rw [twice]; omega
    exact ⟨k+l,p,by rw [sort,h,g,join_runs k l a d,merge_circle _ _ _ _ p]⟩

set_option maxHeartbeats 4000000 in
lemma monotone [LinearOrder α] (x : Block b α) : Monotone (sort b true x) := by
  intro i j h
  let f (a : α) := decide (sort b true x i ≤ a)
  have m : Monotone f := by
    intro a b g
    exact Bool.le_iff_imp.mpr (by simp only [f,decide_eq_true_eq]; exact fun e => e.trans g)
  obtain ⟨k,_,e⟩ := sorted_binary true (f ∘ x)
  have v := (observe_sort m true x).trans e
  have at_pos (r) : sort b true x i ≤ sort b true x r ↔ 2^b-k ≤ r.val :=
    decide_eq_decide.mp (congrFun v r)
  exact (at_pos j).mpr (((at_pos i).mp le_rfl).trans h)

set_option maxHeartbeats 4000000 in
lemma fixed [LinearOrder α] (x : Block b α) : sort b true x = x ↔ Monotone x := by
  constructor
  · intro h
    exact h ▸ monotone x
  intro h
  have e (f : α → ℤ) := sort_value f true x
  exact funext fun i => le_antisymm (Slots.at_cut h (monotone x) (fun f => (e f).symm) i)
    (Slots.at_cut (monotone x) h e i)

end SumProductProof.Bitonic

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

variable [LinearOrder α]

def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  axis t := ((layers b).get t).axis
  upd t i := Bitonic.choose (smaller ((layers b).get t) i)
  run x t := ((layers b).take t.val).foldl advance x
  start _ := rfl
  step x t i := by
    simp only [Fin.val_succ,Fin.val_castSucc,List.take_succ_eq_append_getElem t.isLt,
      List.foldl_append]
    rfl

set_option maxHeartbeats 4000000 in
lemma sorter_output (x : Block b α) : (sorter b α).output x = Bitonic.sort b true x := by
  change ((layers b).take (layers b).length).foldl advance x = _
  rw [List.take_length,layers_sort]

set_option maxHeartbeats 4000000 in
lemma sorter_depth (b : ℕ) (α : Type) [LinearOrder α] : (sorter b α).depth ≤ b^2 :=
  length_layers

set_option maxHeartbeats 4000000 in
lemma sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact Bitonic.monotone x

set_option maxHeartbeats 4000000 in
lemma sorter_sum {M : Type} [AddCommMonoid M] (x : Block b α) (f : α → M) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  exact sort_value f true x

def CheckSorted (p : s.pid) (x : Block h α) (z : Dir s → (sorter (s.L+h) α).Trace) :=
  (sorter (s.L+h) α).Check p x z ∧ ∀ j, (sorter (s.L+h) α).last (z none) j = x j

set_option maxHeartbeats 4000000 in
lemma sorted_iff (x : s.pid → Block h α) (z : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star z p)) ↔
      z = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and,Net.check_iff]
  apply and_congr_right
  rintro rfl
  rw [← Bitonic.fixed]
  simp only [star,Function.comp_apply,look_none,Net.last_trace,sorter_output]
  constructor
  · intro e
    funext j
    obtain ⟨⟨p,k⟩,rfl⟩ := (slot s h).surjective j
    rw [e,flatten_slot]
  · intro e p i
    rw [e,flatten_slot]

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

variable {p : σ → s.pid}

set_option maxHeartbeats 4000000 in
lemma smaller_bit (a : s.pidCodec.Easy w D k p) (i : Pos h) (x : Layer (s.L+h)) :
    Bit w D (k+1+k+1) (fun t => smaller x (slot s h (p t,i))) := by
  have b : Bit w D (k+1) (fun t => rising x.mode (slot s h (p t,i))) := by
    rcases x with ⟨j,d|d⟩
    · exact .const d
    · exact (bit_slot a i d.val).not
  exact b.map₂ (bit_slot a i x.axis.val) (· ^^ ·)

variable [LinearOrder α] {c : Codec α}

set_option maxHeartbeats 4000000 in
lemma sorter_quick (a : s.pidCodec.Easy w D k p)
    (le : ∀ x y, c.Easy w D k x → c.Easy w D k y → Test w D l (fun t => x t ≤ y t)) :
    (sorter (s.L+h) α).Quick c w D p k (4*k+l+4) := by
  intro m i x y f g
  let r := (layers (s.L+h)).get m
  have pick := (smaller_bit a i r).test.iff (le x y f g)
  refine ((Easy.ite pick f g).mono (by omega)).congr ?_
  intro t
  change _ = Bitonic.choose (smaller r (slot s h (p t,i))) (x t) (y t)
  cases _e : smaller r (slot s h (p t,i)) <;> by_cases u : x t ≤ y t
  · simp [Bitonic.choose,u]
  · simp [Bitonic.choose,u,max_eq_left (not_le.mp u).le]
  · simp [Bitonic.choose,u]
  · simp [Bitonic.choose,u,min_eq_right (not_le.mp u).le]

set_option maxHeartbeats 4000000 in
lemma test_sorted {x : σ → Block h α} {z : σ → Dir s → (sorter (s.L+h) α).Trace}
    (upd : (sorter (s.L+h) α).Quick c w D p k l)
    (a : (blockCodec h c).Easy w D k x)
    (y : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w D k (fun t => z t d)) :
    Test w D ((sorter (s.L+h) α).cost c k l + 2^h*(c.len*(k+k+2)+1)+1)
      (fun t => CheckSorted (p t) (x t) (z t)) :=
  (Net.test _ upd a y).and (test_all_fin fun i =>
    (((y none).apply (Fin.last _)).apply i).eq (a.apply i))

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

namespace Ripple
def swap (j : Fin b) (i : Pos b) : Pos b :=
  if carry i.val j.val then flip j i else i

set_option maxHeartbeats 4000000 in
lemma carry_flip (j : Fin b) (i : Pos b) : carry (flip j i).val j.val ↔ carry i.val j.val := by
  unfold carry
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [flip_bit,ha.ne']

set_option maxHeartbeats 4000000 in
lemma swap_twice (j : Fin b) (i : Pos b) : swap j (swap j i) = i := by
  by_cases e : carry i.val j.val
  · simp [swap,carry_flip,e]
  · simp [swap,e]

set_option maxHeartbeats 4000000 in
lemma send_carry (t : Fin b) (i : Pos b) : carry (send t.val i).val t.rev.val ↔
    carry i.val t.rev.val := by
  unfold carry
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [send_bit _ _ (ha.trans t.rev.isLt),show ¬b ≤ t.val+a by rw [Fin.val_rev] at ha; omega]

set_option maxHeartbeats 4000000 in
lemma send_step (t : Fin b) (i : Pos b) :
    send (t.val+1) i = swap t.rev (send t.val i) := by
  have r := Fin.val_rev t
  unfold swap
  rw [send_carry]
  apply pos_ext
  intro j e
  by_cases z : j = t.rev.val
  · subst j
    by_cases h : carry i.val t.rev.val <;>
      simp [-Fin.val_rev,h,flip_bit,send_bit _ _ t.rev.isLt,show b ≤ t.val + 1 + t.rev.val by omega,
        show ¬ b ≤ t.val + t.rev.val by omega]
  have q : (b ≤ t.val+1+j) ↔ (b ≤ t.val+j) := by omega
  split <;> simp [-Fin.val_rev,flip_bit,send_bit _ _ e,Ne.symm z,q]

def history (x : Block b α) : Fin (b+1) → Block b α :=
  Fin.induction x (fun t y i => y (swap t.rev i))

set_option maxHeartbeats 4000000 in
lemma history_step (x : Block b α) (t : Fin b) (i : Pos b) :
    history x t.succ i = history x t.castSucc (swap t.rev i) := by
  simp [history]

set_option maxHeartbeats 4000000 in
lemma follow (x : Block b α) (t : Fin (b+1)) (i : Pos b) :
    history x t (send t.val i) = x i := by
  induction t using Fin.induction with
  | zero => simp [send_zero,history]
  | succ t ih =>
    rw [history_step,Fin.val_succ,send_step,swap_twice]
    exact ih
end Ripple

open Ripple

def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  axis := Fin.rev
  upd t i x y := if carry i.val t.rev.val then y else x
  run := history
  start x := by simp [history]
  step x t i := by
    rw [history_step,swap]
    split <;> rfl

set_option maxHeartbeats 4000000 in
lemma shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := rfl
set_option maxHeartbeats 4000000 in
lemma shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) := by
  have e := follow x (Fin.last b) (prev i)
  rw [Fin.val_last,send_last] at e
  exact e

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

variable {p : σ → s.pid}
set_option maxHeartbeats 4000000 in
lemma test_carry (a : s.pidCodec.Easy w D k p) (i : Pos h) (j : ℕ) :
    Test w D (j*(k+1)) (fun t => Ripple.carry (slot s h (p t,i)).val j) := by
  refine (test_all_fin (fun r : Fin j => (bit_slot a i r.val).test)).congr fun _ => ?_
  exact ⟨fun g u v => g ⟨u,v⟩,fun g r => g r.val r.isLt⟩

set_option maxHeartbeats 4000000 in
lemma shift_quick (a : s.pidCodec.Easy w D k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w D p k ((s.L+h)*(k+1)+k+k+1) := by
  intro j i x y f g
  change Fin (s.L+h) at j
  exact Easy.ite ((test_carry a i j.rev.val).mono (Nat.mul_le_mul_right _ j.rev.isLt.le)) g f

set_option maxHeartbeats 4000000 in
lemma test_slot_zero (a : s.pidCodec.Easy w D k p) (i : Pos h) :
    Test w D ((s.L+h)*(k+2)) (fun t => (slot s h (p t,i)).val = 0) := by
  refine (test_all_fin (fun j : Fin (s.L+h) =>
    (bit_slot a i j.val).eq (Bit.const (k:=0) false))).congr fun t => ?_
  constructor
  · intro r
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases v : j < s.L + h
    · exact r ⟨j,v⟩
    exact high_bit _ (not_lt.mp v)
  intro e j
  rw [e,Nat.zero_testBit]

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

abbrev sortNet (s : Scale) := sorter (width s) (Letter s)
abbrev shiftNet (s : Scale) := shift (width s) (Bundle s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)
abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace
abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod
    ((blockCodec (ch s) (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s)))

def bundle (t : (sortNet s).Trace) (u : AccBlock s) : Block (ch s) (Bundle s) :=
  fun j => ((sortNet s).last t j,u j)

def Check (p : s.pid) (x : Mail s) (z : Dir s → Cert s) :=
  let y := bundle (z none).1 (z none).2.1
  (sortNet s).Check p x (fun d => (z d).1) ∧
    (shiftNet s).Check p y (fun d => (z d).2.2) ∧
    ∀ j, Step (slot s _ (p,j)) (y j) ((shiftNet s).last (z none).2.2 j)

variable (x : s.pid → Mail s)
def sorted := (sortNet s).output (flatten s (ch s) x)
def totals := (flatten s (ch s)).symm (running (sorted x))
def message (u : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (u p)
def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p,(shiftNet s).trace (message x (totals x)) p)

set_option maxHeartbeats 4000000 in
lemma fits_sorted : (∀ d, ∑ j, charge (sorted x j) d ≤ limit d) ↔ Fits x := by
  have e (d) : ∑ j, charge (sorted x j) d = ∑ p, ∑ j, charge (x p j) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e,Fits]

set_option maxHeartbeats 4000000 in
lemma flatten_message (u : s.pid → AccBlock s) (i) :
    flatten s _ (message x u) i = (sorted x i,flatten s _ u i) := by
  obtain ⟨⟨p,j⟩,rfl⟩ := (slot s (ch s)).surjective i
  rw [flatten_slot,flatten_slot]
  rfl

set_option maxHeartbeats 4000000 in
lemma pass_iff (u : s.pid → AccBlock s) :
    (∀ p j, Step (slot s (ch s) (p,j)) (message x u p j)
      ((shiftNet s).last ((shiftNet s).trace (message x u) p) j)) ↔ u = totals x ∧ Fits x := by
  rw [totals,← (flatten s (ch s)).injective.eq_iff,Equiv.apply_symm_apply,← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right,Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace,shiftNet,shift_output,flatten_message,flatten_slot]
  rfl

set_option maxHeartbeats 4000000 in
lemma check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have e := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let u p := (v p).2.1
    have r (p) : bundle (star v p none).1 (star v p none).2.1 = message x u p :=
      congrArg (fun z => bundle z (u p)) (congrFun e p)
    have d := ((shiftNet s).check_iff (message x u) (fun p => (v p).2.2)).mp
      (fun p => r p ▸ (h p).2.1)
    obtain ⟨g,fit⟩ := (pass_iff x u).mp (fun p j => by rw [← d,← r]; exact (h p).2.2 j)
    rw [g] at d
    exact ⟨funext fun p => Prod.ext (congrFun e p)
      (Prod.ext (congrFun g p) (congrFun d p)),fit⟩
  · rintro ⟨rfl,h⟩ p
    exact ⟨(sortNet s).trace_check x p,(shiftNet s).trace_check _ p,
      (pass_iff x (totals x)).mpr ⟨rfl,h⟩ p⟩

end SumProductProof.Host.Cargo

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale}

namespace Packet

def rank (p : Packet s) := toLex (p.body.empty,
  toLex ((labelCodec s).encNat p.body.label,(packetCodec s).encNat p))

instance : LinearOrder (Packet s) := LinearOrder.lift' rank fun _ _ h =>
  (packetCodec s).encNat.injective
    (Prod.mk.inj (toLex.injective (Prod.mk.inj (toLex.injective h)).2)).2

set_option maxHeartbeats 4000000 in
lemma empty_last {a b : Packet s} (x : a.body.empty = true) (y : b.body.empty = false) :
    ¬a ≤ b := by
  intro h
  have k : a.body.empty ≤ b.body.empty := Prod.Lex.monotone_fst a.rank b.rank h
  rw [x,y] at k
  exact (by decide : ¬true ≤ false) k

set_option maxHeartbeats 4000000 in
lemma le_iff (a b : Packet s) : a ≤ b ↔
    a.body.empty < b.body.empty ∨ a.body.empty = b.body.empty ∧
      ((labelCodec s).order.lt a.body.label b.body.label ∨
       a.body.label = b.body.label ∧ (packetCodec s).order.le a b) := by
  change a.rank ≤ b.rank ↔ _
  simp only [rank,Prod.Lex.le_iff,ofLex_toLex,EmbeddingLike.apply_eq_iff_eq]
  rfl
end Packet

set_option maxHeartbeats 4000000 in
lemma test_packet_le [s.Ample] {σ : Type} {D : Signals σ} {w : ℕ} {f g : σ → Packet s}
    (a : (packetCodec s).Easy w D 1 f) (b : (packetCodec s).Easy w D 1 g) :
    Test w D (s.B 12000000) (fun t => f t ≤ g t) := by
  obtain ⟨i,j,_⟩ := easy_payload_iff.mp (easy_packet_iff.mp a).1
  obtain ⟨i',j',_⟩ := easy_payload_iff.mp (easy_packet_iff.mp b).1
  have head : Test w D 3 (fun t => (f t).body.empty < (g t).body.empty) :=
    (i.map₂ i' (fun u v => decide (u < v))).test.congr (by simp)
  have tail := (j.order_lt j').or ((j.eq j').and (a.order_le b))
  have x := (fast_packet s w).len_le
  have y := (fast_label s w).len_le
  exact ((head.or ((i.eq i').and tail)).congr fun t => (Packet.le_iff (f t) (g t)).symm).mono
    (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec

structure Sim {s : Scale} (A : Soup s) where
  data : A.BoundedData
  small : A.SmallB

variable {s : Scale}
def notesAmt (a : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (a j).1 (a j).2.val b

namespace Sim
variable {A : Soup s} (S : Sim A)

def box (c : A.Coord) : Box s :=
  (A.threshold c,S.data.coord.patch (S.data.coord.intoFin S.data.coord_len) c)

set_option maxHeartbeats 4000000 in
lemma box_injective : Function.Injective S.box :=
  fun _ _ e => patch_injective _ (congrArg Prod.snd e)

variable {σ : Type} {u : σ → A.Coord → ℤ}

def notes (a : A.Postings u) (t : σ) : Notes s :=
  fun j => (S.box (a.dst j t),⟨a.amount j t,a.small j t⟩)
set_option maxHeartbeats 4000000 in
lemma notes_box (a : A.Postings u) (t : σ) (c : A.Coord) :
    notesAmt (S.notes a t) (S.box c) = u t c := by
  rw [a.spec t,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [notes,postAt,S.box_injective.eq_iff]
set_option maxHeartbeats 4000000 in
lemma notes_outside (a : A.Postings u) (t : σ) {b : Box s} (h : b ∉ Set.range S.box) :
    notesAmt (S.notes a t) b = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  exact ite_eq_right fun e => h ⟨a.dst j t,e.symm⟩

set_option maxHeartbeats 4000000 in
lemma easy_notes {w : ℕ} {T : Signals σ} (a : A.Postings u)
    (h : a.outputs S.data.coord ⊆ T) :
    (notesCodec s).Easy w T 0 (S.notes a) := by
  apply easy_pi_iff.mpr
  intro j
  have c : S.data.coord.Easy w T 0 (a.dst j) :=
    fun i => .input (h (Set.mem_iUnion.mpr ⟨j,.inl (.inl ⟨i,rfl⟩)⟩))
  have b : Bit w T 0 (fun t => A.threshold (a.dst j t)) :=
    .input (h (Set.mem_iUnion.mpr ⟨j,.inl (.inr rfl)⟩))
  refine easy_prod_iff.mpr ⟨(easy_bool_iff.mpr b).prod (c.patch _),?_⟩
  intro i
  exact .input (h (Set.mem_iUnion.mpr ⟨j,.inr ⟨i,rfl⟩⟩))

end Sim

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable (s : Scale)

abbrev Plan := Seat s → Packet s
abbrev Plans := s.pid → Plan s
abbrev planCodec : Codec (Plan s) := pi fun _ => packetCodec s

set_option maxHeartbeats 4000000 in
lemma fast_plan [s.Ample] (w : ℕ) :
    (planCodec s).Fast w (s.B (slotExp + 11200000)) := by
  refine (Fast.pi (fun _ => fast_packet s w)).mono ?_
  have e := seat_bound s
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

variable {s}

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header := (p,x p,i)
def tag (h : s.Header) : Seat s → Option s.Header := fun a => a.elim (some h) (fun _ => none)
def ordinary (u : Plan s) : Block (qh s) (Packet s) := fun i => u (some i)
def queue (v : Plans s) := flatten s (qh s) (ordinary ∘ v)

def weight (u : Plan s) : ℤ := ∏ a, (u a).body.wt.val
def weights (v : Plans s) : ℤ := ∏ p, weight (v p)

set_option maxHeartbeats 4000000 in
lemma weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t e ih =>
    rw [Finset.prod_insert e,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih

variable [s.Ample]

def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)

structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0

def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Sim

open Codec
variable {s : Scale} {A : Soup s} (S : Sim A)

def unit : Weight := ⟨1,by decide⟩
def zeroAmt : Amt s := ⟨0,by simp⟩
def oneAmt : Amt s := ⟨1,Nat.pow_pos (by decide : 0 < (2:ℕ))⟩
def opposite (a : Amt s) : Amt s := ⟨-a.val,by rw [Int.natAbs_neg]; exact a.property⟩

def blank (s : Scale) : Payload s :=
  ⟨true,fun _ => false,unit, fun _ => zeroAmt,fun _ => ((false,fun _ => false),zeroAmt)⟩
@[simp] lemma blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt,blank,zeroAmt]

def three (q a : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then q else if j = 1 then a else opposite a

def exponent (r : A.Row) : Amt s := ⟨A.exp r,S.data.exp_small r⟩

def row (r : A.Row) : Payload s where
  empty := false
  label := S.data.row.patch (S.data.row.intoFin S.data.row_len) r
  wt := ⟨A.weight r,by
    have b := A.weight_bound r
    rw [abs_le] at b
    omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.data.ordinary r

def padded (a : Option A.Row) : Payload s := a.elim (blank s) S.row

set_option maxHeartbeats 4000000 in
lemma padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|t) e
  · rfl
  · cases congrArg Payload.empty e
  · cases congrArg Payload.empty e
  exact congrArg some (patch_injective _ (congrArg Payload.label e))

def base (s : Scale) : s.pid := fun _ => false
variable [s.Ample]

def cap : Amt s := ⟨-(A.cap : ℤ),by
  rw [Int.natAbs_neg,Int.natAbs_natCast]
  exact (show A.cap ≤ s.N * s.B slotExp from S.small).trans (input_bounds s).1⟩

def pin (i : s.Pin) : Amt s := ⟨i.val,by
  rw [Int.natAbs_natCast]
  exact (Nat.le_of_lt_succ i.isLt).trans (input_bounds s).2⟩

def exterior (h : s.Header) : Payload s where
  empty := false
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.data.outside (h.1,h.2.1)

def Legal : Data s → Prop
  | (none,a) => a ∈ Set.range S.padded
  | (some h,a) => S.exterior h = a

end SumProductProof.Host.Sim

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg,Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) := Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

def post (h : Option s.Header) (v : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (v.body.notes j).1,(v.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j),v.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request h v j)), Sim.oneAmt⟩

def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1),if h.2.1 then credit else Sim.zeroAmt⟩

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a,j) => post (tag h a) (u a) j

set_option maxHeartbeats 4000000 in
lemma allPosts_bound : Fintype.card (AllPosts s) ≤ Fintype.card (Pos (ch s)) := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum]
  simp only [Fintype.card_fin]
  rw [show arity s + (3 + requests s) = requests s + (arity s + 3) by omega]
  simpa only [Nat.card_eq_fintype_card] using requests_bound s

def allot (s : Scale) [s.Ample] : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le allPosts_bound)

def letters (h : s.Header) (u : Plan s) : Mail s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), Sim.zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) :=
  ∑ p, ∑ j, charge (cargo x i v p j) d

set_option maxHeartbeats 4000000 in
lemma sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ j, charge (letters h u j) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro j off
      rw [letters,Function.extend_apply' _ _ j off]
      exact congrFun (postAt_zero _) d
    intro j
    rw [letters,(allot s).injective.extend_apply]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rfl

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable {σ : Type} {D : Signals σ} {w : ℕ}
    {h : σ → s.Header} {u : σ → Plan s}

set_option maxHeartbeats 4000000 in
lemma easy_post {z : σ → Option s.Header} {p : σ → Packet s}
    (hz : s.headerCodec.option.Easy w D 0 z) (a : (packetCodec s).Easy w D 0 p) (j : Posts s) :
    (letterCodec s).Easy w D (s.B 12000000) (fun t => post (z t) (p t) j) := by
  have e := (easy_payload_iff.mp (easy_packet_iff.mp a).1).2.2.2
  apply easy_letter_iff.mpr
  rcases j with j|j|j
  · have b := e.2.apply j
    exact ⟨b.fst.inl.mono (Nat.zero_le _),b.snd.mono (Nat.zero_le _)⟩
  · exact ⟨.const _,(e.1 j).mono (Nat.zero_le _)⟩
  · exact ⟨(easy_request w hz a j).inr.inr,.const _⟩

set_option maxHeartbeats 4000000 in
lemma easy_raw (a : s.headerCodec.Easy w D 0 h) (b : (planCodec s).Easy w D 0 u) (j : AllPosts s) :
    (letterCodec s).Easy w D (s.B 12000000) (fun t => raw (h t) (u t) j) := by
  rcases j with _|⟨j,t⟩
  · refine easy_letter_iff.mpr ⟨a.fst.inr.inr.mono (Nat.zero_le _),?_⟩
    exact (Easy.ite (easy_bool_iff.mp a.snd.fst).test
      (Easy.const (c:=amtCodec s) (k:=0) credit) (.const (k:=0) Sim.zeroAmt)).mono (s.B_pos _)
  · apply easy_post _ (b.apply j)
    cases j
    · exact a.some
    · exact .const none

set_option maxHeartbeats 4000000 in
lemma easy_letters (a : s.headerCodec.Easy w D 0 h) (b : (planCodec s).Easy w D 0 u) :
    (blockCodec (ch s) (letterCodec s)).Easy w D (s.B 12000000)
      (fun t => letters (h t) (u t)) := by
  apply easy_pi_iff.mpr
  intro j
  by_cases e : j ∈ Set.range (allot s)
  · obtain ⟨i,rfl⟩ := e
    exact (easy_raw a b i).congr (fun t => ((allot s).injective.extend_apply ..).symm)
  · exact (Easy.const ⟨.inr (.inl 0),Sim.zeroAmt⟩).congr
      (fun t => by rw [letters,Function.extend_apply' _ _ j e])

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma easy_ordinary (b : (planCodec s).Easy w D 0 u) :
    (blockCodec (qh s) (packetCodec s)).Easy w D 0 (fun t => ordinary (u t)) :=
  easy_pi_iff.mpr fun j => b.apply (some j)

set_option maxHeartbeats 4000000 in
lemma digits_weight (b : (planCodec s).Easy w D 0 u) :
    Digits w D (s.B peak) (fun t => weight (u t)) := by
  have z (i : Seat s) :=
    (easy_payload_iff.mp (easy_packet_iff.mp (b.apply i)).1).2.2.1.signed_val
  refine (Digits.prod_sign Finset.univ (fun i _ => z i) (fun i _ t => (u t i).body.wt.property)).mono ?_
  rw [Finset.card_univ,← Nat.card_eq_fintype_card]
  have y := seat_bound s
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable (x : s.Input) (i : s.Pin) (v : Plans s)

set_option maxHeartbeats 4000000 in
lemma balance_box (b : Box s) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance,cargo,sum_letters,Fintype.sum_sum_type]
  simp [give,post,charge,postAt,notesAmt,-Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
lemma balance_special (j : Fin 3) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance,cargo,sum_letters,Fintype.sum_sum_type]
  simp [give,post,charge,postAt]

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
def hits (q : s.pid) := Finset.univ.filter (fun r => q = req x i v r)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma credit_sum (q : s.pid) :
    ∑ p, charge (give (header x i p)) (.inr (.inr q)) =
      if x q then -((2^span s : ℕ) : ℤ) else 0 := by
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · simp [give,header,charge,postAt]
    split_ifs with e <;> simp [e,credit,Sim.zeroAmt]
  intro p _ e
  simp [give,header,charge,postAt,Ne.symm e]

set_option maxHeartbeats 4000000 in
lemma balance_pid (q : s.pid) : balance x i v (.inr (.inr q)) =
    (if x q then -((2^span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance,cargo,sum_letters]
  rw [Finset.sum_add_distrib,credit_sum]
  congr 1
  rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp,
    hits,Finset.sum_filter]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,post,charge,postAt,Sim.oneAmt,req,
    reduceCtorEq,ite_false,Sum.inr.injEq,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact if_congr Iff.rfl rfl rfl

set_option maxHeartbeats 4000000 in
lemma hits_bound (q : s.pid) : (hits x i v q).card ≤ 2^span s := by
  refine (hits x i v q).card_le_univ.trans ?_
  rw [Fintype.card_prod,Fintype.card_prod,s.pid_card,Fintype.card_fin]
  simpa only [Nat.card_eq_fintype_card] using reads_bound s

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable (x : s.Input) (i : s.Pin) (v : Plans s)

set_option maxHeartbeats 4000000 in
lemma permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    by_cases e : x q = true
    · rw [ite_eq_left e]
      have := hits_bound x i v q
      omega
    rw [ite_eq_right e]
    have z : hits x i v q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨p,a,j⟩ g
      apply e
      rw [(Finset.mem_filter.mp g).2]
      exact h p a j
    rw [z]
    simp
  · intro h p a j
    let r : Reqs s := (p,a,j)
    let q := req x i v r
    change x q = true
    by_contra e
    have one := Finset.card_pos.mpr
      (show (hits x i v q).Nonempty from ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
    have b := h q
    rw [balance_pid,ite_eq_right e] at b
    omega

set_option maxHeartbeats 4000000 in
lemma admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro a
    refine ⟨a.sorted,?_⟩
    rintro (b|j|p)
    · rw [balance_box]
      exact a.box b
    · rw [balance_special]
      exact a.special j
    · exact (permitted_iff x i v).mp a.permitted p
  · rintro ⟨u,g⟩
    refine ⟨(permitted_iff x i v).mpr (fun p => g (.inr (.inr p))),u,fun b => ?_,fun j => ?_⟩
    · rw [← balance_box]
      exact g (.inl b)
    · rw [← balance_special]
      exact g (.inr (.inl j))

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale}

abbrev queueNet (s : Scale) := sorter (s.L+qh s) (Packet s)
abbrev State (s : Scale) := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec (s : Scale) : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))
abbrev Star (s : Scale) := Dir s → State s
abbrev Site (s : Scale) := s.Header × Star s
abbrev siteCodec (s : Scale) : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)
abbrev States (s : Scale) := s.pid → State s

instance stateFinite : Finite (State s) := (stateCodec s).finite_dom

variable [s.Ample]

def Check (h : s.Header) (z : Star s) :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

def sign (a : Site s) : ℤ := if Check a.1 a.2 then weight (a.2 none).1 else 0
set_option maxHeartbeats 4000000 in
lemma sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  decide

variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) := ∏ p, sign (header x i p,star z p)
def Passed (z : States s) := ∀ p, Check (header x i p) (star z p)
def certify (v : Plans s) : States s :=
  fun p => (v p,(queueNet s).trace (ordinary ∘ v) p,Cargo.cert (cargo x i v) p)

set_option maxHeartbeats 4000000 in
lemma passed_iff (z : States s) : Passed x i z ↔
    Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff,Passed]
  simp only [Check,forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun t => (z t).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun t => (z t).2.2) p)) ↔ _
  rw [sorted_iff,Cargo.check_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨b,d⟩,funext fun p => Prod.ext rfl (Prod.ext (congrFun a p) (congrFun c p))⟩
  · rintro ⟨⟨b,d⟩,e⟩
    exact ⟨⟨congrArg (fun z p => (z p).2.1) e,b⟩,congrArg (fun z p => (z p).2.2) e,d⟩

set_option maxHeartbeats 4000000 in
lemma state_count : ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine sum_on_support (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v u e
    exact Subtype.ext (congrArg (fun y => Prod.fst ∘ y) e)
  · intro v
    have good := (passed_iff x i (certify x i v.val)).mpr ⟨v.property,rfl⟩
    exact Finset.prod_congr rfl fun p _ => ite_eq_left (good p)
  · intro z hz
    have ok : Passed x i z := by
      intro p
      by_contra h
      exact hz (Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right h))
    obtain ⟨a,e⟩ := (passed_iff x i z).mp ok
    exact ⟨⟨_,a⟩,e.symm⟩

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

variable {σ : Type} {D : Signals σ} {w k : ℕ}

set_option maxHeartbeats 4000000 in
lemma threshold_bit {x : σ → Addr s} (a : (addrCodec s).Easy w D k x) :
    Bit w D k (fun t => threshold (x t)) := by
  refine (a.getLeft? (.inr (.inl ()))).congr fun t => ?_
  dsimp only
  cases x t <;> rfl

set_option maxHeartbeats 4000000 in
lemma digits_limit {x : σ → Addr s} (a : (addrCodec s).Easy w D k x) :
    Digits w D (k+1) (fun t => limit (x t)) :=
  fun j => (threshold_bit a).map (fun v => (v.toNat : ℤ).testBit j)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma bits_bound (s : Scale) [s.Ample] : bits s ≤ s.B 1000100 := by
  have a := ch_bound s
  unfold bits width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma test_step {p : σ → s.pid} {x y : σ → Bundle s} (a : s.pidCodec.Easy w D 1 p)
    (f : (bundleCodec s).Easy w D 1 x) (g : (bundleCodec s).Easy w D 1 y) (i : Pos (ch s)) :
    Test w D (s.B 10000000) (fun t => Step (slot s _ (p t,i)) (x t) (y t)) := by
  obtain ⟨u,v⟩ := easy_letter_iff.mp f.fst
  obtain ⟨r,_⟩ := easy_letter_iff.mp g.fst
  let C t := Cut (slot s _ (p t,i)) (x t).1 (y t).1
  have cs : Test w D (s.B 1100000) C := by
    have b := ch_bound s
    have z := (fast_addr s w).len_le
    exact ((test_slot_zero a i).or (u.eq r).not).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  let y0 t := if C t then (0:ℤ) else (y t).2.val
  have ym := Digits.ite cs (.const (k:=0) 0) g.snd.signed_val
  have ym0 (t) : (y0 t).natAbs ≤ 2^bits s := by
    unfold y0
    split
    · simp
    · exact (y t).2.property
  have plus (t) : ((x t).1.amt.val + y0 t).natAbs ≤ 2^(bits s+1) := by
    rw [pow_succ,mul_two]
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ (ym0 t))
    exact (x t).1.amt.property.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have n := bits_bound s
  have cmp := f.snd.signed_val.eq (v.signed_val.add ym (bits s+1) plus) (bits s+1)
    (fun t => (x t).2.property.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) plus
  have last := g.snd.signed_val.le (digits_limit r) (bits s)
    (fun t => (y t).2.property) (fun _ => (limit_small _).trans (Nat.pow_pos (by decide)))
  exact (cmp.and (cs.imp last)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

end SumProductProof.Host.Cargo

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

variable (s) [s.Ample] (w : ℕ)
set_option maxHeartbeats 4000000 in
lemma fast_acc : (accCodec s).Fast w (s.B 1000200) := by
  have a := bits_bound s
  exact (fast_signed _).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
set_option maxHeartbeats 4000000 in
lemma fast_bundle : (bundleCodec s).Fast w (s.B 1000300) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
set_option maxHeartbeats 4000000 in
lemma sort_depth : (sortNet s).depth ≤ s.B 20100 := by
  have h := ch_bound s
  refine (sorter_depth ..).trans ?_
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
set_option maxHeartbeats 4000000 in
lemma shift_len : (shiftNet s).depth ≤ s.B 10100 := by
  have h := ch_bound s
  rw [shiftNet,shift_depth,width]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma fast_cert : (certCodec s).Fast w (s.B (cargoExp + 1500000)) := by
  have a := sort_depth s
  have b := shift_len s
  have u := (sortNet s).fast_trace (fast_letter s w)
  have v := (shiftNet s).fast_trace (fast_bundle s w)
  have t := fast_pi_fin (n:=2^ch s) (fun _ => fast_acc s w)
  refine (u.prod (t.prod v)).mono ?_
  rw [pow_ch]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

variable {s w} {σ : Type} {D : Signals σ} {p : σ → s.pid}

set_option maxHeartbeats 4000000 in
lemma test {x : σ → Mail s} {z : σ → Dir s → Cert s} (a : s.pidCodec.Easy w D 1 p)
    (y : (blockCodec _ (letterCodec s)).Easy w D 1 x)
    (u : ∀ d, (certCodec s).Easy w D 1 (fun t => z t d)) :
    Test w D (s.B (2*peak)) (fun t => Check (p t) (x t) (z t)) := by
  have e : (blockCodec _ (bundleCodec s)).Easy w D 1 (fun t =>
      bundle (z t none).1 (z t none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((u none).fst.apply (Fin.last _)).apply i).prod ((u none).snd.fst.apply i)
  have f (j) := test_step a (e.apply j) (((u none).snd.snd.apply (Fin.last _)).apply j) j
  have g := (sortNet s).test (z:=fun t d => (z t d).1)
    (sorter_quick a (fun _ _ => test_letter_le)) y (fun d => (u d).fst)
  have h := (shiftNet s).test (z:=fun t d => (z t d).2.2)
    (shift_quick a (bundleCodec s)) e (fun d => (u d).snd.snd)
  have c := ch_bound s
  have t := sort_depth s
  have d := shift_len s
  have i := (fast_letter s w).len_le
  have j := (fast_bundle s w).len_le
  refine (g.and (h.and (test_all_fin f))).mono ?_
  unfold Net.cost
  rw [pow_ch]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Host.Cargo

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable (s) (w : ℕ)

set_option maxHeartbeats 4000000 in
lemma queue_depth : (queueNet s).depth ≤ s.B 20100 := by
  have h := qh_bound s
  refine (sorter_depth ..).trans ?_
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma fast_state : (stateCodec s).Fast w (s.B (slotExp+15000000)) := by
  have t := queue_depth s
  refine ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono ?_
  rw [pow_qh]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma fast_site : (siteCodec s).Fast w (s.B (slotExp+16000000)) := by
  refine (s.fast_headerCodec.prod (Fast.pi (fun _ => fast_state s w))).mono ?_
  rw [show Nat.card (Dir s) = s.L+1 by simp [Dir]]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma length_ok : 2 * (stateCodec s).len < s.n := by
  have h := (fast_state s 0).len_le
  refine lt_of_le_of_lt ?_ (s.B_strictMono (show slotExp+16000000 < peak by decide))
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma test_mail :
    Test w (siteCodec s).src (s.B (4*peak)) (fun t =>
      Cargo.Check t.1.1 (letters t.1 (t.2 none).1) (fun d => (t.2 d).2.2)) := by
  let f (t : Site s) := letters t.1 (t.2 none).1
  let c := blockCodec (ch s) (letterCodec s)
  let T := (siteCodec s).src ∪ c.ofFn f
  have in0 := Easy.id (siteCodec s) (w:=w) (k:=0)
  have a := easy_letters in0.fst (in0.snd.apply none).fst
  have in1 := (Easy.id (siteCodec s) (w:=w) (k:=1)).more
    (show (siteCodec s).src ⊆ T from Set.subset_union_left)
  have y : c.Easy w T 1 f := (Easy.from_input c f).more Set.subset_union_right
  have test := Cargo.test (z:=fun (t : Site s) d => (t.2 d).2.2) in1.fst.fst y
    (fun d => (in1.snd.apply d).snd.snd)
  have l : (blockCodec (ch s) (letterCodec s)).len ≤ s.B peak := by
    refine (fast_pi_fin (fun _ => fast_letter s w)).len_le.trans ?_
    rw [pow_ch]
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  exact (test.after a.make.keep).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma test_pass :
    Test w (siteCodec s).src (s.B (5*peak)) (fun t => Check t.1 t.2) := by
  have h := Easy.id (siteCodec s) (w:=w) (k:=0)
  have eq := test_sorted (c:=packetCodec s) (z:=fun (t : Site s) d => (t.2 d).2.1)
    (sorter_quick (h.fst.fst.mono (show 0 ≤ 1 by decide)) (fun _ _ => test_packet_le))
    ((easy_ordinary (h.snd.apply none).fst).mono (Nat.zero_le _))
    (fun d => (h.snd.apply d).snd.fst.mono (Nat.zero_le _))
  refine (eq.and (test_mail s w)).mono ?_
  unfold Net.cost
  rw [pow_qh]
  have e := queue_depth s
  have a := (fast_packet s w).len_le
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma digits_sign : Digits w (siteCodec s).src (s.B (6*peak)) sign :=
  (Digits.ite (test_pass s w) (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k:=0) 0)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {c : Codec α} {d : Codec β} {f : α → β}

set_option maxHeartbeats 4000000 in
lemma Fast.image_checked (a : c.Fast w k)
    (out : Makes w c.src l (d.ofFn f)) (read : c.Easy w (d.ofFn f) 0 id) :
    Test w d.src (l+(k+d.len*2+1)) (fun b => b ∈ Set.range f) := by
  obtain ⟨u,hu,undo⟩ := read.decoder
  obtain ⟨A,gen,contains⟩ := out.extend (coords_pull_val c).symm.subset
  choose v hv ev using fun i => contains (show (fun t => d.val (f t) i) ∈ d.ofFn f from ⟨i,rfl⟩)
  have mk : Makes w d.src l (A.pull u) := by
    have g := gen.pull u
    rw [show (coords c.idx).pull u = (word _).ofFn u from Signals.pull_range ..] at g
    simpa only [Nat.mul_zero,zero_add] using hu.make.trans g
  let T := d.src ∪ A.pull u
  have chk : Test w T k (fun b => u b ∈ Set.range c.val) :=
    (a.check_input u hu).more Set.subset_union_left
  have eq : Test w T (d.len*2) (fun b => ∀ i, v i (u b) = d.val b i) := by
    apply Test.all (k:=1)
    intro i
    have lhs : Bit w T 0 (fun b => v i (u b)) := .input (.inr ⟨_,hv i,rfl⟩)
    exact lhs.eq ((Bit.src (k:=0) d i).more Set.subset_union_left)
  refine ((chk.and eq).after mk.keep).congr fun b => ?_
  constructor
  · rintro ⟨⟨x,hx⟩,e⟩
    refine ⟨x,d.inj (funext fun i => ?_)⟩
    exact (congrFun (ev i) x).symm.trans (by change v i (c.val x) = _; rw [hx,e])
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,(undo x).symm⟩,fun i => by rw [undo]; exact congrFun (ev i) x⟩

set_option maxHeartbeats 4000000 in
lemma Fast.test_image (a : c.Fast w k)
    (out : d.Easy w c.src l f) (read : c.Easy w (d.ofFn f) 0 id) :
    Test w d.src (d.len*l+(k+d.len*2+1)) (fun b => b ∈ Set.range f) :=
  a.image_checked out.make read

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {c : Codec α} {d : Codec β} {f : α → β}

set_option maxHeartbeats 4000000 in
lemma Easy.injective (h : c.Easy w (d.ofFn f) k (fun x => x)) : Function.Injective f := by
  obtain ⟨u,_,eq⟩ := h.decoder
  exact fun a b e => c.inj (by rw [← eq,← eq,e])

set_option maxHeartbeats 4000000 in
lemma Fast.extend_digits (a : c.Fast w k) (z : d.Easy w c.src l f)
    (read : c.Easy w (d.ofFn f) 0 id) {g : α → ℤ} (h : Digits w c.src m g) :
    Digits w d.src ((d.len*l+(k+d.len*2+1))+m+0+1)
      (Function.extend f g (fun _ => 0)) := by
  have range := a.test_image z read
  obtain ⟨u,hu,e⟩ := read.decoder
  intro i
  obtain ⟨b,hb,t⟩ := (h i).extend_src
  have b' : Bit w d.src m (fun s => b (u s)) := by
    simpa only [Nat.mul_zero,zero_add] using hb.comp (c:=word _) hu
  refine (Bit.ite range b' (.const (k:=0) (Int.testBit 0 i))).congr fun s => ?_
  by_cases r : s ∈ Set.range f
  · obtain ⟨x,rfl⟩ := r
    simp only [Set.mem_range_self,ite_true,e,t,read.injective.extend_apply]
  rw [ite_eq_right r,Function.extend_apply' _ _ _ r]

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def middle (s : Scale) [s.Ample] : Fin s.n :=
  ⟨(stateCodec s).len,by have := length_ok s; omega⟩

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if h : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_,h⟩)
  else if g : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_,g⟩)
  else decide (j = middle s ∨ j.rev = middle s)

set_option maxHeartbeats 4000000 in
lemma pair_rev (a b : State s) (j : Fin s.n) :
    pair a b j = pair b a j.rev := by
  simp only [pair,Fin.rev_rev]
  split_ifs
  · have := length_ok s
    have h := Fin.val_rev j
    omega
  · rfl
  · rfl
  · exact decide_eq_decide.mpr or_comm

def index (s : Scale) [s.Ample] (i : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos i).val,by
    have h : ((stateCodec s).pos i).val < (stateCodec s).len := Fin.isLt _
    have := length_ok s
    omega⟩

set_option maxHeartbeats 4000000 in
lemma pair_index (a b : State s) (i) :
    pair a b (index s i) = (stateCodec s).val a i := by
  have h : ((stateCodec s).pos i).val < (stateCodec s).len := Fin.isLt _
  simp only [pair,index,dite_eq_left h,Fin.eta,Equiv.symm_apply_apply]

set_option maxHeartbeats 4000000 in
lemma pair_other (a b : State s) (i) :
    pair a b (index s i).rev = (stateCodec s).val b i := by
  rw [← pair_rev,pair_index]

set_option maxHeartbeats 4000000 in
lemma pair_mark (a b : State s) : pair a b (middle s) = true := by
  have g : ¬ (middle s).rev.val < (stateCodec s).len := by
    have := length_ok s
    change ¬ s.n - ((stateCodec s).len+1) < _
    omega
  have e : ¬(middle s).val < (stateCodec s).len := lt_irrefl _
  rw [pair,dite_eq_right e,dite_eq_right g]
  simp

def pack (v : Star s) : s.Cables := fun d => pair (v none) (v (some d))
def encode (a : Site s) : s.Invoc := (a.1,pack a.2)
def quiet (s : Scale) : s.Cables := fun _ _ => false

set_option maxHeartbeats 4000000 in
lemma pack_ne (v : Star s) : pack v ≠ quiet s := by
  intro h
  have e := congrFun (congrFun h ⟨0,s.L_pos⟩) (middle s)
  rw [pack,pair_mark] at e
  exact Bool.false_ne_true e.symm

set_option maxHeartbeats 4000000 in
lemma easy_encode (s : Scale) [s.Ample] (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have a := Easy.id (siteCodec s) (w:=w) (k:=0)
  refine easy_prod_iff.mpr ⟨a.fst,easy_pi_iff.mpr (fun d j => ?_)⟩
  change Fin s.n at j
  change Bit _ _ _ (fun x : Site s => pair (x.2 none) (x.2 (some d)) j)
  unfold pair
  split_ifs
  · exact a.snd.apply none _
  · exact a.snd.apply (some d) _
  · exact Bit.const _

set_option maxHeartbeats 4000000 in
lemma easy_decode (s : Scale) [s.Ample] (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have a := Easy.from_input s.invocCodec encode (w:=w) (k:=0)
  refine easy_prod_iff.mpr ⟨a.fst,easy_pi_iff.mpr ?_⟩
  rintro (_|d) j
  · exact (a.snd.apply ⟨0,s.L_pos⟩ (index s j)).congr (fun _ => pair_index ..)
  · exact (a.snd.apply d (index s j).rev).congr (fun _ => pair_other ..)

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def table (x : s.Invoc) : ℤ :=
  if x.2 = quiet s then (if x.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) x

def verifier (s : Scale) [s.Ample] : Host s := fun p b i c => table ((p,b,i),c)

set_option maxHeartbeats 4000000 in
lemma table_quiet (h : s.Header) : table (h,quiet s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl
set_option maxHeartbeats 4000000 in
lemma table_pack (h : s.Header) (z : Star s) : table (h,pack z) = sign (h,z) := by
  rw [table,ite_eq_right (pack_ne z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h,z)

set_option maxHeartbeats 4000000 in
lemma support (h : s.Header) (c : s.Cables) (e : table (h,c) ≠ 0) :
    c = quiet s ∨ ∃ z, pack z = c := by
  by_cases p : c = quiet s
  · exact .inl p
  right
  by_contra r
  apply e
  rw [table,ite_eq_right p,Function.extend_apply']
  rintro ⟨a,ha⟩
  exact r ⟨a.2,congrArg Prod.snd ha⟩

set_option maxHeartbeats 4000000 in
lemma table_bound (h : s.Header) (c : s.Cables) : |table (h,c)| ≤ 1 := by
  by_cases e : table (h,c) = 0
  · simp [e]
  rcases support h c e with rfl|⟨z,rfl⟩
  · rw [table_quiet]
    split <;> decide
  rw [table_pack]
  exact sign_abs _

set_option maxHeartbeats 4000000 in
lemma verifier_fast (s : Scale) [s.Ample] : (verifier s).Fast := by
  refine ⟨fun _ _ _ _ => table_bound _ _,?_⟩
  have h := Easy.id s.invocCodec (w:=0) (k:=0)
  have pin0 := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have n := (fast_site s 0).extend_digits (easy_encode s 0) (easy_decode s 0) (digits_sign s 0)
  refine (Digits.ite (h.snd.eq_const (quiet s))
    (Digits.ite pin0 (.const (k:=0) 1) (.const (k:=0) 0)) n).mono ?_
  rw [Nat.mul_zero,Scale.cables_len]
  have a := (s.fast_pinCodec (w:=0)).len_le
  have d := (s.fast_invocCodec (w:=0)).len_le
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Host

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def quietWire (s : Scale) : s.Wiring := ⟨fun _ => quiet s,fun _ _ _ => rfl⟩

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p),by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor,pair_rev]⟩

set_option maxHeartbeats 4000000 in
lemma wire_ne (z : States s) : wire z ≠ quietWire s :=
  fun e => pack_ne _ (congrFun (congrArg Subtype.val e) (fun _ => false))
set_option maxHeartbeats 4000000 in
lemma wire_injective : Function.Injective (wire (s:=s)) := by
  intro x y e
  funext p
  refine (stateCodec s).inj (funext fun k => ?_)
  have r := congrFun (congrFun (congrFun (congrArg Subtype.val e) p) ⟨0,s.L_pos⟩) (index s k)
  simp only [wire,pack,pair_index] at r
  exact r

set_option maxHeartbeats 4000000 in
lemma quiet_agreement (c : s.Wiring)
    (h : ∀ p, c.val p = quiet s ∨ ∃ z, pack z = c.val p)
    (p : s.pid) (e : c.val p = quiet s) : c = quietWire s := by
  refine Subtype.ext (funext (s.neighbor_induct (P:=fun q => c.val q = quiet s) p e ?_))
  intro q d ok
  refine (h _).resolve_right ?_
  rintro ⟨z,hz⟩
  have r := c.property q d (middle s).rev
  rw [ok,← hz,Fin.rev_rev,pack,pair_mark] at r
  exact Bool.false_ne_true r

set_option maxHeartbeats 4000000 in
lemma wire_cases (c : s.Wiring)
    (h : ∀ p, c.val p = quiet s ∨ ∃ z, pack z = c.val p) :
    c = quietWire s ∨ ∃ z, wire z = c := by
  by_cases empty : ∃ p, c.val p = quiet s
  · obtain ⟨p,e⟩ := empty
    exact Or.inl (quiet_agreement c h p e)
  choose r er using fun p => (h p).resolve_left (not_exists.mp empty p)
  let z : States s := fun p => r p none
  refine Or.inr ⟨z,Subtype.ext (funext fun p => ?_)⟩
  change pack (star z p) = _
  rw [← er]
  apply congrArg pack
  funext a
  cases a with
  | none => rfl
  | some d =>
    apply (stateCodec s).inj
    funext j
    have e := c.property p d (index s j).rev
    rw [Fin.rev_rev,← er,← er,pack,pack,pair_other,pair_index] at e
    exact e.symm

def wiringCases : Option (States s) → s.Wiring
  | none => quietWire s
  | some z => wire z

set_option maxHeartbeats 4000000 in
lemma wiringCases_injective : Function.Injective (wiringCases (s:=s)) := by
  rintro (_|u) (_|v) e
  · rfl
  · exact False.elim (wire_ne _ e.symm)
  · exact False.elim (wire_ne _ e)
  · exact congrArg some (wire_injective e)

end SumProductProof.Host

end
end
