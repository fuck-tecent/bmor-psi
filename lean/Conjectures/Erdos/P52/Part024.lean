import Mathlib
import Conjectures.Erdos.P52.Part015
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part019
import Conjectures.Erdos.P52.Part020
import Conjectures.Erdos.P52.Part023

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
open LabelData
variable (h : Narrow B)

set_option maxHeartbeats 4000000 in
lemma unit_abs (b : Bool) : (unitSign b).natAbs = 1 := by cases b <;> rfl
variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma how_small (i : Entries B) (r : (B.tag h).Row) :
    ((B.tag h).howMuch r i).natAbs ≤ 2^(Soup.shortWidth s) := by
  have p : 1 ≤ 2^(Soup.shortWidth s) := Nat.one_le_pow _ _ (by decide)
  rcases i with b | (d | ⟨j,b⟩)
  · simp only [howMuch,Sum.elim_inl]
    split
    · exact (unit_abs b).le.trans p
    · exact Nat.zero_le _
  · exact (B.delta_abs h ((B.tag h).plain r) d).trans
      (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  · exact (unit_abs b).le.trans p

set_option maxHeartbeats 4000000 in
lemma how_bits (i : Entries B) :
    Digits (ar s) (B.rowCode h).src (Soup.bitBudget s) (fun r => (B.tag h).howMuch r i) := by
  have v := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val.self.fst
  rcases i with b | (d | ⟨j,b⟩)
  · have a := B.table h (r:=(B.tag h).plain) v.snd B.first
    exact (Digits.ite a (.const (k:=0) (unitSign b)) (.const (k:=0) 0)).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  · exact B.delta_bits h v d
  · exact Digits.const (unitSign b)

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
open LabelData
variable (h : Narrow B)

open Soup
variable [s.Ample]

def list_in : (B.tag h).soup.Listing B.addrCode (inputCodec s).src
    (fun a => (B.tag h).outside a.1 a.2) where
  I := Bool
  count := by rw [show Nat.card Bool = 2 by simp]; (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  dst b a := (B.tag h).outerPart a b
  amt b _ := -unitSign b
  small b _ := by
    rw [Int.natAbs_neg,unit_abs]
    exact Nat.one_le_pow _ _ (by decide)
  spec := (B.tag h).outside_list
  slot b := (B.emit_outerPart h b).mono (Nat.zero_le _)
  bits _ := .const _

def list_out : (B.tag h).soup.Listing B.addrCode (B.rowCode h).src (B.tag h).charge := by
  letI := Fintype.ofFinite B.D
  exact {
    I := Entries B
    count := B.entries_size h
    dst := fun i r => (B.tag h).whereTo r i
    amt := fun i r => (B.tag h).howMuch r i
    small := B.how_small h
    spec := (B.tag h).inside_list
    slot := fun i => (B.emit_dst h i).mono (Nat.zero_le _)
    bits := B.how_bits h }

def brief : (B.tag h).soup.Brief where
  row := B.rowCode h
  coord := B.addrCode
  label := fin (names s)
  row_len := (B.row_len h).trans (s.B_mono (by decide))
  coord_len := B.addr_len h
  key_len := (fits s (by omega)).trans (s.B_mono (by decide))
  row_fast := B.row_fast h
  key_bits := (B.key_read h).mono (Nat.zero_le _)
  zero _ := rfl
  exp_small r := (B.power_abs h ((B.tag h).plain r)).trans
    (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  exp_bits := (B.power_bits h (r:=(B.tag h).plain)
    (Easy.id _).val.self.fst).mono (s.B_mono (by decide))
  wt_bits := (B.digit_record h (r:=(B.tag h).plain)
    (Easy.id _).val.self.fst B.L.wt).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  entries := B.list_out h
  inputs := B.list_in h

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {A I : Type} [Finite A]

set_option maxHeartbeats 4000000 in
lemma supportSize_add (u v : A → ℤ) :
    supportSize (u+v) ≤ supportSize u + supportSize v := by
  let := Fintype.ofFinite A
  rw [supportSize_eq,supportSize_eq,supportSize_eq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply]
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma supportSize_sum (s : Finset I) (u : I → A → ℤ) :
    supportSize (∑ i ∈ s, u i) ≤ ∑ i ∈ s, supportSize (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (supportSize_add _ _).trans (Nat.add_le_add_left ih _)

set_option maxHeartbeats 4000000 in
lemma supportSize_unit (a : A) (z : ℤ) : supportSize (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite A
  rw [supportSize_eq,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  intro b _ h
  simp [postAt,h]

set_option maxHeartbeats 4000000 in
lemma supportSize_pair (a b : A) : supportSize (First.pairCharge a b) ≤ 2 :=
  (supportSize_add _ _).trans (Nat.add_le_add (supportSize_unit a 1) (supportSize_unit b (-1)))

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {X A K V : Type} [Finite A] [Fintype K]
set_option maxHeartbeats 4000000 in
lemma split_support (m : Multiset X) (key : X → K) (u : X → A → ℤ) :
    (∑ k, supportSize (((m.filter (fun r => key r = k)).map u).sum)) ≤
      (m.map (fun r => supportSize (u r))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    apply le_trans _ (Nat.add_le_add_left ih (supportSize (u r)))
    have mark : supportSize (u r) = ∑ k, if key r = k then supportSize (u r) else 0 := by simp
    conv_rhs => lhs; rw [mark]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : key r = k
    · simpa [h] using supportSize_add (u r) (((m.filter (fun r => key r = k)).map u).sum)
    simp [h]

omit [Finite A] in
set_option maxHeartbeats 4000000 in
lemma sum_selected [Fintype V] (f : V → X) (p : X → Prop) [DecidablePred p] (u : X → A → ℤ) :
    (((Multiset.tab f).filter p).map u).sum = ∑ v, if p (f v) then u (f v) else 0 := by
  rw [← First.Library.sum_pick,Multiset.map_tab,Multiset.sum_tab]

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

def rootLoad (m : Multiset P.Row) :=
  supportSize ((m.map (B.markCharge ∘ P.plain)).sum)

set_option maxHeartbeats 4000000 in
lemma root_size (m : Multiset B.Row) :
    (m.map (fun r => supportSize (B.markCharge r))).sum ≤ (B.marked m).card * 2 := by
  induction m using Multiset.induction_on with
  | empty => simp [Library.marked,Library.roots]
  | cons v m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    unfold Library.marked Library.roots at ih ⊢
    by_cases h : B.first v.2
    · simp [Library.markCharge,h,add_mul,add_comm] at ih ⊢
      have a : supportSize (ticket (B.identity v)) ≤ 2 := supportSize_pair _ _
      omega
    simpa [Library.markCharge,h] using ih

set_option maxHeartbeats 4000000 in
lemma root_budget (m : Multiset P.Row) (h : P.Sound x m) :
    (∑ k : Fin M, P.rootLoad (P.soup.group m k)) ≤ s.N * 2 := by
  have e := root_size (P.erase m)
  rw [h.2.marks,Library.markAll,Multiset.card_tab,Nat.card_eq_fintype_card,s.pid_card,erase,
    Multiset.map_map] at e
  exact (split_support m P.key (B.markCharge ∘ P.plain)).trans e

def outgoing (m : Multiset P.Row) :=
  supportSize ((m.map (portCharge P.wire)).sum)

set_option maxHeartbeats 4000000 in
lemma row_support (m : Multiset P.Row) : supportSize (P.soup.charges m) ≤
    P.rootLoad m + (Nat.card B.D + P.outgoing m) := by
  rw [supportSize_case,supportSize_case]
  simp_rw [P.sum_input,P.sum_delta,P.sum_port,← B.sum_marks,erase,Multiset.map_map]
  exact Nat.add_le_add le_rfl (Nat.add_le_add (supportSize_le _) le_rfl)

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open First
variable {V A K : Type} [Fintype V] {G : Map V} {u : Dart V → Socket A}

def dartCharge (u : Dart V → Socket A) (d : Dart V) := pairCharge (u d) (u d).swap

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma reverse_charge (h : G.Match u) (d : Dart V) : dartCharge u (G.flip d) = -dartCharge u d := by
  rw [dartCharge,h d,Prod.swap_swap]
  funext a
  simp only [dartCharge,pairCharge,postAt,Pi.add_apply,Pi.neg_apply]
  split_ifs <;> decide

set_option maxHeartbeats 4000000 in
lemma inner_zero (h : G.Match u) (k : V → K) (i : K) :
    (∑ d : Dart V, if k d.1 = i ∧ k (G.flip d).1 = i then dartCharge u d else 0) = 0 := by
  let f (d : Dart V) := if k d.1 = i ∧ k (G.flip d).1 = i then dartCharge u d else 0
  have s (d) : f (G.flip d) = -f d := by
    simp only [f,Map.flip_flip,reverse_charge h]
    by_cases a : k d.1 = i <;> by_cases b : k (G.flip d).1 = i <;> simp [a,b]
  have z : ∑ d, -f d = ∑ d, f d := Fintype.sum_equiv G.involutive.toPerm _ _ fun d => (s d).symm
  funext a
  rw [Finset.sum_neg_distrib] at z
  exact neg_eq_self.mp (congrFun z a)

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open First
variable {V A K X : Type} [Fintype V] {G : Map V} {u : Dart V → Socket A}

set_option maxHeartbeats 4000000 in
lemma outward (h : G.Match u) (k : V → K) (i : K) :
    (∑ d : Dart V, if k d.1 = i then dartCharge u d else 0) =
     ∑ d : Dart V, if k d.1 = i ∧ k d.1 ≠ k (G.flip d).1 then dartCharge u d else 0 := by
  conv_rhs => rw [← zero_add (∑ d : Dart V, if k d.1 = i ∧ k d.1 ≠ k (G.flip d).1 then dartCharge u d else 0)]
  conv_rhs => lhs; rw [← inner_zero h k i]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases e : k d.1 = i
  · by_cases r : k (G.flip d).1 = i
    · simp [e,r]
    simp [e,r,Ne.symm r]
  simp [e]

set_option maxHeartbeats 4000000 in
lemma group_ports (F : X → Port → Socket A) (k : X → K) (f : V → X)
    (m : G.Match (onPorts F f)) (i : K) :
    (((Multiset.tab f).filter (fun x => k x = i)).map (portCharge F)).sum =
      ∑ d : Dart V, if k (f d.1) = i ∧ k (f d.1) ≠ k (f (G.flip d).1) then
        dartCharge (onPorts F f) d else 0 := by
  rw [sum_selected]
  refine Eq.trans ?_ (outward m (k ∘ f) i)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : k (f v) = i
  · simp only [e,Function.comp_apply,↓reduceIte]
    rfl
  simp [e]

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open First
variable {V A K X : Type} [Finite V] [Fintype K] [Finite A]

set_option maxHeartbeats 4000000 in
lemma total_ports (G : Map V) (F : X → Port → Socket A) (k : X → K) (f : V → X)
    (m : G.Match (onPorts F f)) :
    (∑ i, supportSize (((Multiset.tab f).filter (fun x => k x = i)).map (portCharge F)).sum) ≤
      G.cross (k ∘ f) * 2 := by
  let := Fintype.ofFinite V
  let q := k ∘ f
  let edge (d : Dart V) := q d.1 ≠ q (G.flip d).1
  let C := dartCharge (onPorts F f)
  have cost (i) : supportSize
      (((Multiset.tab f).filter (fun x => k x = i)).map (portCharge F)).sum ≤
      ∑ d : Dart V, (if q d.1 = i ∧ edge d then 2 else 0) := by
    rw [group_ports F k f m]
    refine (supportSize_sum _ _).trans ?_
    apply Finset.sum_le_sum
    intro d _
    change supportSize (if q d.1 = i ∧ edge d then C d else 0) ≤ _
    split
    · exact supportSize_pair _ _
    simp
  refine (Finset.sum_le_sum fun i _ => cost i).trans ?_
  rw [Finset.sum_comm]
  have one (d : Dart V) :
      (∑ i, if q d.1 = i ∧ edge d then (2:ℕ) else 0) = if edge d then 2 else 0 := by
    by_cases e : edge d <;> simp [e]
  simp_rw [one]
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Map.cross,Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

def presence (S : Soup s) (g : Multiset S.Row) := if g = 0 then 0 else 1

set_option maxHeartbeats 4000000 in
lemma membership (S : Soup s) (k) (m : Multiset S.Row) (r) (h : r ∈ S.group m k) :
    r ∈ m ∧ S.key r = k := Multiset.mem_filter.mp h

variable {V : Type} [Finite V] (f : V → P.Row)

def active (k : Fin M) := if k ∈ Set.range (P.key ∘ f) then 1 + Nat.card B.D else 0

set_option maxHeartbeats 4000000 in
lemma key_cost (i : Fin M) :
    let g := P.soup.group (Multiset.tab f) i
    (presence P.soup g + supportSize (P.soup.charges g)) ≤
      P.active f i + (P.rootLoad g + P.outgoing g) := by
  intro g
  by_cases z : g = 0
  · simp [z,Soup.charges,presence]
  have e : i ∈ Set.range (P.key ∘ f) := by
    obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero z
    obtain ⟨a,b⟩ := membership P.soup i _ r hr
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp a
    exact ⟨v,b⟩
  rw [active,ite_eq_left e,presence,ite_eq_right z]
  exact (Nat.add_le_add_left (P.row_support g) 1).trans_eq (by ac_rfl)

set_option maxHeartbeats 4000000 in
lemma nactive (G : Map V) (h : G.Preconn) :
    ∑ i, P.active f i ≤ (G.cross (P.key ∘ f)+1) * (1 + Nat.card B.D) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one h (P.key ∘ f)))
  unfold active
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.card_eq_fintype_card
    (α:=Set.range (P.key ∘ f)),Fintype.card_subtype]

set_option maxHeartbeats 4000000 in
lemma sparse_count (G : Map V) (h : G.Preconn) (ok : G.Match (onPorts P.wire f))
    (h' : P.Sound x (Multiset.tab f)) :
    P.soup.sparsity (Multiset.tab f) ≤
      (G.cross (P.key ∘ f)+1) * (1 + Nat.card B.D) + (s.N*2 + G.cross (P.key ∘ f)*2) := by
  rw [Soup.sparsity,finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => P.key_cost f i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact Nat.add_le_add (P.nactive f G h)
    (Nat.add_le_add (P.root_budget _ h') (total_ports G P.wire P.key f ok))

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

abbrev leftOver := peak - gap - 60000

variable (s : Scale) [s.Ample] {X d : ℕ}

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma crossing_count (le : s.B shrinkBy * X ≤ capacity s + s.B maxPart*(s.N*s.L)) :
    X ≤ s.N * s.B leftOver := by
  apply (Nat.mul_le_mul_left_iff (s.B_pos shrinkBy)).mp
  refine le.trans ?_
  rw [capacity,mul_left_comm (s.B maxPart) s.N,← mul_add,mul_left_comm (s.B shrinkBy) s.N]
  refine Nat.mul_le_mul_left _ ?_
  rw [← s.B_add shrinkBy leftOver]
  exact (Scale.Bsum (s:=s) (i:=peak+30000) le_rfl (Scale.Bprod (s:=s) (i:=maxPart) (j:=10000) le_rfl le_rfl)).trans
    (s.B_mono (by decide : max (peak+30000) (maxPart+10000)+1 ≤ shrinkBy+leftOver))

set_option maxHeartbeats 4000000 in
lemma leftovers (cx : X ≤ s.N*s.B leftOver) (hd : d ≤ s.B 1) :
    (X+1)*(1+d) + (s.N*2+X*2) ≤ s.N*s.B (peak-gap) := by
  have u : X+1 ≤ s.N*(s.B leftOver+1) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add cx s.N_pos
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ u)
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right 2 cx))).trans ?_
  rw [mul_assoc,mul_assoc,← mul_add,← mul_add]
  apply Nat.mul_le_mul_left
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} [s.Ample] {B : Library s} {M : ℕ}
    (P : LabelData B M (s.B shrinkBy) (s.B maxPart))

set_option maxHeartbeats 4000000 in
lemma small_rows (dim : Nat.card B.D ≤ s.B 1) : P.soup.SmallA := by
  have bound (x : s.Input) (m : Multiset P.Row) (valid : P.soup.Valid x m) :
      P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
      ∀ k, (P.soup.group m k).card ≤ s.B maxPart := by
    have good := (P.correct x m).mp valid
    obtain ⟨t,Q,_,rfl⟩ := P.covered _ good
    have size : Nat.card (Sigma Q.V) ≤ capacity s :=
      (Multiset.card_tab (P.fill Q)).symm.le.trans valid.size
    have cut := P.cut Q
    have edges := crossing_count s ((cut.bound _ Q.sparse).trans
      (Nat.add_le_add size le_rfl))
    refine ⟨(P.sparse_count _ _ Q.connected (P.filled Q) good).trans (leftovers s edges dim),?_⟩
    intro k
    rw [Soup.group,LabelData.bag,Multiset.filter_tab,Multiset.card_tab]
    exact cut.small k
  exact ⟨le_rfl,fun x m h => (bound x m h).1,fun x m h => (bound x m h).2⟩

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
def Above (k : ℤ) (x : ℝ) := ∃ u : ℤ, x = (2:ℝ)^k * u

variable {k l : ℤ} {x y : ℝ} {n : ℕ} {I : Type} [Fintype I] {f : I → ℝ}

namespace Below

set_option maxHeartbeats 4000000 in
lemma mono (a : Below k x) (h : k ≤ l) : Below l x :=
  le_trans a (zpow_le_zpow_right₀ (by norm_num) h)

set_option maxHeartbeats 4000000 in
lemma zero (k) : Below k 0 := by unfold Below;rw [abs_zero];positivity
set_option maxHeartbeats 4000000 in
lemma pow (k) : Below k ((2:ℝ)^k) := (abs_of_pos (by positivity : (0:ℝ)<2^k)).le
set_option maxHeartbeats 4000000 in
lemma int {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below,zpow_natCast];exact_mod_cast h

set_option maxHeartbeats 4000000 in
lemma add (a : Below k x) (b : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add a b)

set_option maxHeartbeats 4000000 in
lemma sub (a : Below k x) (b : Below k y) : Below (k+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add (by rwa [Below,abs_neg])

set_option maxHeartbeats 4000000 in
lemma mul (a : Below k x) (b : Below l y) : Below (k+l) (x*y) := by
  rw [Below,abs_mul,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  exact mul_le_mul a b (abs_nonneg _) (by positivity)

set_option maxHeartbeats 4000000 in
lemma sum (a : ∀ i, Below k (f i)) (b : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_natCast]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_card_nsmul _ _ ((2:ℝ)^k) (fun i _ => a i)).trans
  rw [Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)

end Below

namespace Above

set_option maxHeartbeats 4000000 in
lemma mono (a : Above k x) (h : l ≤ k) : Above l x := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨n,rfl⟩ := Int.le.dest h
  refine ⟨2^n*u,?_⟩
  simp [zpow_add₀ (by norm_num : (2:ℝ)≠0),mul_assoc]

set_option maxHeartbeats 4000000 in
lemma zero (k) : Above k 0 := ⟨0,by simp⟩
set_option maxHeartbeats 4000000 in
lemma pow (k) : Above k ((2:ℝ)^k) := ⟨1,by simp⟩
set_option maxHeartbeats 4000000 in
lemma int (x : ℤ) : Above 0 x := ⟨x,by simp⟩

set_option maxHeartbeats 4000000 in
lemma add (h : Above k x) (a : Above k y) : Above k (x+y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := a
  exact ⟨r+s,by simp [mul_add]⟩

set_option maxHeartbeats 4000000 in
lemma sub (h : Above k x) (a : Above k y) : Above k (x-y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := a
  exact ⟨r-s,by simp [mul_sub]⟩

set_option maxHeartbeats 4000000 in
lemma mul (h : Above k x) (a : Above l y) : Above (k+l) (x*y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := a
  refine ⟨r*s,?_⟩
  rw [Int.cast_mul,zpow_add₀ (by norm_num : (2:ℝ)≠0),mul_mul_mul_comm]

set_option maxHeartbeats 4000000 in
lemma sum (h : ∀ i, Above k (f i)) : Above k (∑ i, f i) := by
  choose u e using h
  exact ⟨∑ i, u i,by simp [e,Finset.mul_sum]⟩

set_option maxHeartbeats 4000000 in
lemma strip (h : Above k x) (b : Below (k+n) x) : ∃ z : ℤ, |z| ≤ 2^n ∧ x = (2:ℝ)^k * z := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have p : (0:ℝ)<2^k := by positivity
  rw [Below,abs_mul,abs_of_pos p,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_natCast] at b
  exact_mod_cast (mul_le_mul_iff_right₀ p).mp b

end Above

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Filter

set_option maxHeartbeats 4000000 in
lemma tendsto_div_const (D : ℕ) (hD : 0 < D) :
    Tendsto (fun w : ℕ => w/D) atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n*D)).mono fun _ hw =>
    (Nat.le_div_iff_mul_le hD).mpr hw

set_option maxHeartbeats 4000000 in
lemma div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) : w ≤ (2*D)*(w/D) := by
  have g := Nat.mul_le_mul_left D (Nat.div_pos hw hD)
  have f := Nat.mod_lt w hD
  have t := Nat.mod_add_div w D
  rw [mul_assoc]
  omega

set_option maxHeartbeats 4000000 in
lemma square_exp {n : ℕ} (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ,Nat.succ_mul,Nat.mul_succ]
    have a := Nat.mul_le_mul_right n hn
    omega

set_option maxHeartbeats 4000000 in
lemma eventually_exp (a b D : ℕ) (hD : 0 < D) :
    ∀ᶠ w : ℕ in atTop, a*w+b ≤ 2^(w/D) := by
  filter_upwards [(tendsto_div_const D hD).eventually
    (eventually_ge_atTop (a*(2*D)+b+4)),eventually_ge_atTop D] with w bound hw
  have g : a*(2*D)+b+4 ≤ w/D := bound
  apply le_trans _ (square_exp (by omega))
  calc
    _ ≤ a*(2*D*(w/D))+b*(w/D) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (div_lower w D hD hw))
        (Nat.le_mul_of_pos_right _ (by omega))
    _ = (a*(2*D)+b)*(w/D) := by rw [add_mul,mul_assoc a]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule

namespace Network
variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state
abbrev msg (A : Network V) := LocalRule.messages A.rule
def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

structure Legal (A : Network V) (l : List (Dart V)) (s : A.States) (x : List Signal) : Prop where
  flip : ∀ d, d ∉ l → A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

def eval (A : Network V) (l : List (Dart V)) (x : List Signal) :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub : ∀ d ∈ l, A.graph.flip d = d
  disk : A.graph.Disk l
  tree : A.graph.Tree l
  preconn : A.graph.Preconn

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr

set_option maxHeartbeats 4000000 in
lemma left_inj : Function.Injective (left (V:=V) (W:=W)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩; simp [left,onDart]

set_option maxHeartbeats 4000000 in
lemma right_inj : Function.Injective (right (V:=V) (W:=W)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩; simp [right,onDart]

structure Joint (A : Network V) (B : Network W) (l : List (Dart V)) (p : Dart V)
    (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  a : A.Good (l++p::r)
  b : B.Good (q::t)

namespace Joint
variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t) := l.map (@left V W) ++ t.map right ++ r.map left

def switch (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl x,i) => if (x,i) = p then right q else left (A.graph.flip (x,i))
  | (.inr x,i) => if (x,i) = q then left p else right (B.graph.flip (x,i))

set_option maxHeartbeats 4000000 in
lemma cases_dart {P : Dart (V ⊕ W) → Prop}
    (ha : ∀ d, P (left d)) (hb : ∀ d, P (right d)) : ∀ d, P d
  | (.inl x,i) => ha (x,i)
  | (.inr x,i) => hb (x,i)

set_option maxHeartbeats 4000000 in
lemma switch_left (d : Dart V) :
    j.switch (left d) = if d = p then right q else left (A.graph.flip d) := rfl
set_option maxHeartbeats 4000000 in
lemma switch_right (d : Dart W) :
    j.switch (right d) = if d = q then left p else right (B.graph.flip d) := rfl

set_option maxHeartbeats 4000000 in
lemma invol : Function.Involutive j.switch := by
  have e : ∀ d, A.graph.flip d = p ↔ d = p := by
    intro d
    exact ⟨fun h => A.graph.involutive.injective (h.trans (j.a.stub p (by simp)).symm),
      fun h => h.symm ▸ j.a.stub p (by simp)⟩
  have f : ∀ d, B.graph.flip d = q ↔ d = q := by
    intro d
    exact ⟨fun h => B.graph.involutive.injective (h.trans (j.b.stub q (by simp)).symm),
      fun h => h.symm ▸ j.b.stub q (by simp)⟩
  apply cases_dart
  · intro d
    by_cases hd : d = p <;> simp [switch_left,switch_right,hd,e]
  intro d
  by_cases hd : d = q <;> simp [switch_left,switch_right,hd,f]

def graft : Network (V ⊕ W) := ⟨⟨j.switch,j.invol⟩,Sum.elim A.rule B.rule⟩

set_option maxHeartbeats 4000000 in
lemma flip_left (d : Dart V) :
    j.graft.graph.flip (left d) = if d = p then right q else left (A.graph.flip d) := rfl
set_option maxHeartbeats 4000000 in
lemma flip_right (d : Dart W) :
    j.graft.graph.flip (right d) = if d = q then left p else right (B.graph.flip d) := rfl

set_option maxHeartbeats 4000000 in
lemma tree : j.graft.graph.Tree j.legs :=
  .insert j.a.tree j.b.tree (j.a.stub _ (by simp)) (j.b.stub _ (by simp)) j.flip_left j.flip_right

set_option maxHeartbeats 4000000 in
lemma small {k : ℕ} (ha : ∀ x, (A.rule x).Small k) (hb : ∀ x, (B.rule x).Small k) :
    ∀ x, (j.graft.rule x).Small k
  | .inl x => ha x
  | .inr x => hb x

end Joint
end Network

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Network.Joint

variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

set_option maxHeartbeats 4000000 in
lemma left_mem (d : Dart V) :
    left d ∈ j.legs ↔ d ∈ l++p::r ∧ d ≠ p := by
  obtain ⟨_,v,f⟩ := List.nodup_append.mp j.a.nodup
  have ha : p ∉ l := fun g => f p g p List.mem_cons_self rfl
  have hb := (List.nodup_cons.mp v).1
  have h (q : Dart W) : right q ≠ left d := by simp [right,left,onDart]
  by_cases e : d = p
  · subst d
    simp [legs,h,left_inj.eq_iff,ha,hb]
  simp [legs,h,left_inj.eq_iff,e]

set_option maxHeartbeats 4000000 in
lemma right_mem (d : Dart W) :
    right d ∈ j.legs ↔ d ∈ q::t ∧ d ≠ q := by
  have h (p : Dart V) : left p ≠ right d := by simp [right,left,onDart]
  by_cases e : d = q
  · subst d
    simp [legs,h,right_inj.eq_iff,(List.nodup_cons.mp j.b.nodup).1]
  simp [legs,h,right_inj.eq_iff,e]

set_option maxHeartbeats 4000000 in
lemma nodup : j.legs.Nodup := by
  obtain ⟨hl,hr,h⟩ := List.nodup_append.mp j.a.nodup
  have a : (l.map (@left V W)).Nodup := hl.map left_inj
  have b : (t.map (@right V W)).Nodup := (List.nodup_cons.mp j.b.nodup).2.map right_inj
  have c : (r.map (@left V W)).Nodup := (List.nodup_cons.mp hr).2.map left_inj
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨a,b,?_⟩,c,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    simp [left,right,onDart]
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  rcases List.mem_append.mp hx with h₁|h₂
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h₁
    exact fun e => h k hk i (List.mem_cons_of_mem _ hi) (left_inj e)
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h₂
  simp [left,right,onDart]

set_option maxHeartbeats 4000000 in
lemma stub : ∀ d ∈ j.legs, j.graft.graph.flip d = d := by
  apply cases_dart
  · intro d hd
    obtain ⟨a,b⟩ := (j.left_mem d).mp hd
    rw [j.flip_left,ite_eq_right b,j.a.stub d a]
  intro d hd
  obtain ⟨a,b⟩ := (j.right_mem d).mp hd
  rw [j.flip_right,ite_eq_right b,j.b.stub d a]

set_option maxHeartbeats 4000000 in
lemma compatible {α : Type} {op : α → α} (m : Dart (V ⊕ W) → α)
    (hop : Function.Involutive op) :
    (∀ d, d ∉ j.legs → m (j.graft.graph.flip d) = op (m d)) ↔
    (∀ d, d ∉ l++p::r → m (left (A.graph.flip d)) = op (m (left d))) ∧
    (∀ d, d ∉ q::t → m (right (B.graph.flip d)) = op (m (right d))) ∧
    m (left p) = op (m (right q)) := by
  constructor
  · intro a
    refine ⟨fun d hd => ?_,fun d hd => ?_,?_⟩
    · have ne : d ≠ p := by rintro rfl; simp at hd
      have b := a (left d) (mt (fun z => ((j.left_mem _).mp z).1) hd)
      rwa [j.flip_left,ite_eq_right ne] at b
    · have ne : d ≠ q := by rintro rfl; simp at hd
      have b := a (right d) (mt (fun z => ((j.right_mem _).mp z).1) hd)
      rwa [j.flip_right,ite_eq_right ne] at b
    simpa [j.flip_right] using a (right q) (by simp [j.right_mem])
  rintro ⟨a,b,c⟩
  apply cases_dart
  · intro d hd
    rw [j.flip_left]
    by_cases h : d = p
    · rw [ite_eq_left h,h,c,hop]
    rw [ite_eq_right h]
    exact a _ (fun g => hd ((j.left_mem d).mpr ⟨g,h⟩))
  intro d hd
  rw [j.flip_right]
  by_cases h : d = q
  · rw [ite_eq_left h,h,c]
  rw [ite_eq_right h]
  exact b _ (fun g => hd ((j.right_mem d).mpr ⟨g,h⟩))

end SumProductProof.Patch.Network.Joint

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Network.Joint

variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

set_option maxHeartbeats 4000000 in
lemma reachL (x y : V) : j.graft.graph.Reach (Sum.inl x) (Sum.inl y) := by
  apply (j.a.preconn x y).map
  intro d
  by_cases h : d = p
  · rw [h,j.a.stub _ (by simp)]; exact Relation.ReflTransGen.refl
  have t := j.graft.graph.reach_flip (left d)
  rw [j.flip_left,ite_eq_right h] at t
  exact t

set_option maxHeartbeats 4000000 in
lemma reachR (x y : W) : j.graft.graph.Reach (Sum.inr x) (Sum.inr y) := by
  apply (j.b.preconn x y).map
  intro d
  by_cases h : d = q
  · rw [h,j.b.stub _ (by simp)]; exact Relation.ReflTransGen.refl
  have t := j.graft.graph.reach_flip (right d)
  rw [j.flip_right,ite_eq_right h] at t
  exact t

set_option maxHeartbeats 4000000 in
lemma preconn : j.graft.graph.Preconn := by
  have k := j.graft.graph.reach_flip (left p)
  rw [j.flip_left,ite_eq_left rfl] at k
  have h : ∀ x, j.graft.graph.Reach (Sum.inl p.1) x := by
    rintro (v|v)
    · exact j.reachL _ v
    exact k.trans (j.reachR _ v)
  exact fun a b => (h a).symm.trans (h b)

set_option maxHeartbeats 4000000 in
lemma disk [Finite V] [Finite W] : j.graft.graph.Disk j.legs := by
  intro u h
  obtain ⟨ha,hb,e⟩ := (j.compatible u neg_neg).mp h.neg
  have a : A.graph.Flow (l++p::r) (u ∘ left) := ⟨fun v => h.sum (.inl v),ha⟩
  have b : B.graph.Flow (q::t) (u ∘ right) := ⟨fun v => h.sum (.inr v),hb⟩
  have s := b.boundary_sum j.b.nodup j.b.stub
  have m : Map.totalArea u = Map.totalArea (u ∘ left) + Map.totalArea (u ∘ right) := by
    let _ := Fintype.ofFinite V
    let _ := Fintype.ofFinite W
    simp only [Map.totalArea_eq,Fintype.sum_sum_type]
    rfl
  rw [m,j.a.disk _ a,j.b.disk _ b]
  simp only [List.map_cons,List.map_map,List.map_append,legs]
  exact Map.area_insert _ _ _ e s

set_option maxHeartbeats 4000000 in
lemma good [Finite V] [Finite W] : j.graft.Good j.legs :=
  ⟨j.nodup,j.stub,j.disk,j.tree,j.preconn⟩

end SumProductProof.Patch.Network.Joint

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Network.Joint

variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

def split : j.graft.States ≃ A.States × B.States := Equiv.sumPiEquivProdPi _

set_option maxHeartbeats 4000000 in
lemma msg_left (s) : j.graft.msg s ∘ left = A.msg (j.split s).1 := rfl
set_option maxHeartbeats 4000000 in
lemma msg_right (s) : j.graft.msg s ∘ right = B.msg (j.split s).2 := rfl

set_option maxHeartbeats 4000000 in
lemma weight_eq [Finite V] [Finite W] (s) :
    j.graft.weight s = A.weight (j.split s).1 * B.weight (j.split s).2 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  simp only [weight,finprod_eq_prod_of_fintype,Fintype.prod_sum_type]
  rfl

set_option maxHeartbeats 4000000 in
lemma legal (s) {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length)
    (z : List Signal) :
    j.graft.Legal j.legs s (x++y++z) ↔
      A.Legal (l++p::r) (j.split s).1 (x++(B.msg (j.split s).2 q).swap::z) ∧
      B.Legal (q::t) (j.split s).2 (B.msg (j.split s).2 q :: y) := by
  let a := A.msg (j.split s).1
  let b := B.msg (j.split s).2
  have m := j.compatible (j.graft.msg s) Prod.swap_swap
  have c : j.legs.map (j.graft.msg s) = x++y++z ↔
      l.map a = x ∧ t.map b = y ∧ r.map a = z := by
    simp only [legs,List.map_append,List.map_map,j.msg_left,j.msg_right]
    constructor
    · intro e
      obtain ⟨e₁,e₂⟩ := List.append_inj e (by simp [hx,hy])
      exact ⟨(List.append_inj e₁ (by simp [hx])).1,(List.append_inj e₁ (by simp [hx])).2,e₂⟩
    rintro ⟨rfl,rfl,rfl⟩;rfl
  constructor
  · intro h
    obtain ⟨ha,hb,e⟩ := m.mp h.flip
    obtain ⟨rfl,rfl,rfl⟩ := c.mp h.boundary
    refine ⟨⟨ha,?_⟩,⟨hb,rfl⟩⟩
    change (l++p::r).map a = l.map a ++ (b q).swap::r.map a
    rw [List.map_append,List.map_cons,show a p = (b q).swap from e]
  rintro ⟨⟨ha,ea⟩,⟨hb,eb⟩⟩
  rw [List.map_append,List.map_cons] at ea
  obtain ⟨s₁,s₂⟩ := List.append_inj ea (by simp [hx])
  obtain ⟨e,s₃⟩ := List.cons.inj s₂
  exact ⟨m.mpr ⟨ha,hb,e⟩,c.mpr ⟨s₁,(List.cons.inj eb).2,s₃⟩⟩

set_option maxHeartbeats 4000000 in
lemma eval_graft [Finite V] [Finite W] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label)
    (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length)
    (z : List Signal) :
    j.graft.eval j.legs (x++y++z) =
      ∑ i, A.eval (l++p::r) (x++(label i).swap::z) * B.eval (q::t) (label i::y) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A.States
  let _ := Fintype.ofFinite B.States
  let _ := Fintype.ofFinite j.graft.States
  simp only [eval,finsum_eq_sum_of_fintype,Finset.sum_mul_sum,← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Fintype.sum_equiv j.split
  intro s
  obtain ⟨i,hi⟩ := hb (j.split s).2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [hi,j.legal s hx hy z,j.weight_eq]
    simp only [ite_mul,mul_ite,mul_zero,zero_mul,← ite_and,and_comm]
  intro k _ hk
  have e : ¬ B.Legal (q::t) (j.split s).2 (label k::y) :=
    fun g => hk (inj ((List.cons.inj g.boundary).1.symm.trans hi.symm))
  rw [ite_eq_right e,mul_zero]

end SumProductProof.Patch.Network.Joint

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Network

variable {V W : Type} (A : Network V)

def rename (e : V ≃ W) : Network W := ⟨A.graph.rename e,A.rule ∘ e.symm⟩

set_option maxHeartbeats 4000000 in
lemma good_rename [Finite V] [Finite W] (e : V ≃ W) {l} (h : A.Good l) :
    (A.rename e).Good (l.map (onDart e)) := by
  refine ⟨h.nodup.map (e.prodCongr (Equiv.refl _)).injective,?_,h.disk.rename e,
    h.tree.rename e,h.preconn.rename e⟩
  intro d hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
  exact (A.graph.rename_flip_apply e a).trans (congrArg (onDart e) (h.stub a ha))

def stateEquiv (e : V ≃ W) : A.States ≃ (A.rename e).States :=
  Equiv.piCongrLeft' _ e

set_option maxHeartbeats 4000000 in
lemma legal_rename (e : V ≃ W) (l x s) :
    (A.rename e).Legal (l.map (onDart e)) (A.stateEquiv e s) x ↔ A.Legal l s x := by
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl _)
  let m := (A.rename e).msg (A.stateEquiv e s)
  have g (d) : m (f d) = A.msg s d := by
    change A.msg s (f.symm (f d)) = _
    rw [f.symm_apply_apply]
  have h (d) : (A.rename e).graph.flip (f d) = f (A.graph.flip d) := A.graph.rename_flip_apply e d
  have k : (l.map f).map m = l.map (A.msg s) := by rw [List.map_map,show m ∘ f = _ from funext g]
  constructor
  · intro u
    refine ⟨fun d hd => ?_,k.symm.trans u.boundary⟩
    rw [← g,← g d,← h]
    exact u.flip _ (show f d ∉ l.map f by simpa using hd)
  intro u
  refine ⟨fun d hd => ?_,k.trans u.boundary⟩
  obtain ⟨a,rfl⟩ := f.surjective d
  change m ((A.rename e).graph.flip (f a)) = (m (f a)).swap
  rw [h,g,g]
  exact u.flip _ (fun a => hd (List.mem_map_of_mem a))

set_option maxHeartbeats 4000000 in
lemma eval_rename [Finite V] [Finite W] (e : V ≃ W) (l x) :
    (A.rename e).eval (l.map (onDart e)) x = A.eval l x := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A.States
  let _ := Fintype.ofFinite (A.rename e).States
  simp only [eval,finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_equiv (A.stateEquiv e)
  intro s
  apply if_congr (A.legal_rename e l x s).symm _ rfl
  rw [weight,weight,finprod_eq_prod_of_fintype,finprod_eq_prod_of_fintype]
  exact (e.symm.prod_comp (fun v => (A.rule v).wt (s v))).symm

set_option maxHeartbeats 4000000 in
lemma numbered {s : ℕ} (f : Fin s → Dart V) (x) :
    A.eval (List.ofFn f) (List.ofFn x) = A.graph.partition A.rule f x := by
  apply finsum_congr
  intro u
  apply if_congr _ rfl rfl
  have b : (List.ofFn f).map (A.msg u) = List.ofFn x ↔ ∀ i, A.msg u (f i) = x i := by
    rw [List.map_ofFn,List.ofFn_inj,funext_iff]
    rfl
  constructor
  · intro h
    exact ⟨fun d k => h.flip d (by simpa using k),b.mp h.boundary⟩
  intro h
  exact ⟨fun d k => h.flip d (by simpa using k),b.mpr h.leg⟩

set_option maxHeartbeats 4000000 in
lemma to_piece [Finite V] {s w : ℕ} {l} (a : A.Good l) (h : l.length = s)
    (hw : ∀ v, (A.rule v).Small w) (hn : Nat.card V ≤ 3*s) (e : ℤ) :
    ∃ t : Piece s, t.e = e ∧ (∀ v, (t.rule v).Small w) ∧
      ∀ x, t.eval x = A.eval l (List.ofFn x) := by
  let g := Finite.equivFin V
  have k := A.good_rename g a
  let r := l.map (onDart g)
  have d : r.length = s := (List.length_map ..).trans h
  cases d
  change (A.rename g).Good r at k
  rw [← List.ofFn_get r] at k
  refine ⟨⟨_,hn,_,(A.rename g).rule,_,List.nodup_ofFn.mp k.nodup,
    fun i => k.stub _ (List.mem_ofFn.mpr ⟨i,rfl⟩),k.preconn,k.disk,k.tree,e⟩,rfl,
    fun v => hw _,fun x => ?_⟩
  exact ((A.rename g).numbered _ _).symm.trans (by rw [List.ofFn_get];exact A.eval_rename _ _ _)

end SumProductProof.Patch.Network

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
abbrev Msg (w : ℕ) := Label w × Label w
abbrev Bdy (w s : ℕ) := Fin s → Msg w
variable {w s : ℕ}

def send (m : Msg w) : Signal := (m.1.val,m.2.val)
def diag (i : Label w) : Signal := (i.val,i.val)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x

set_option maxHeartbeats 4000000 in
lemma send_inj : Function.Injective (@send w) := by
  intro i j e
  exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
set_option maxHeartbeats 4000000 in
lemma diag_inj : Function.Injective (@diag w) :=
  fun _ _ h => Fin.ext (congrArg Prod.fst h)
@[simp] lemma diag_swap (i : Label w) : (diag i).swap = diag i := rfl

def Fits (w : ℕ) (m : Signal) := m.1 < 2^w ∧ m.2 < 2^w

set_option maxHeartbeats 4000000 in
lemma Fits.mono {v : ℕ} {m : Signal} (h : Fits v m) (k : v ≤ w) : Fits w m := by
  have z := Nat.pow_le_pow_right (show 0 < 2 by decide) k
  exact ⟨h.1.trans_le z,h.2.trans_le z⟩

set_option maxHeartbeats 4000000 in
lemma fits_send (x : Msg w) : Fits w (send x) := ⟨x.1.isLt,x.2.isLt⟩
set_option maxHeartbeats 4000000 in
lemma fits_diag (x : Label w) : Fits w (diag x) := ⟨x.isLt,x.isLt⟩

namespace Node

def port (i : Port) := ((),i)
def legs (k : ℕ) := (List.ofFn port).take k

@[simp] lemma mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · intro h
    obtain ⟨i,hi,s⟩ := List.getElem_of_mem h
    have e : i = p.val := by
      simp only [legs,List.getElem_take,List.getElem_ofFn] at s
      exact congrArg Fin.val (congrArg Prod.snd s)
    rw [← e]
    have a : i < min k 4 := by simpa [legs] using hi
    exact (lt_min_iff.mp a).1
  intro h
  have k' : p.val < (legs k).length := by simp [legs,h,p.isLt]
  exact List.mem_iff_getElem.mpr ⟨_,k',by simp only [legs,List.getElem_take,List.getElem_ofFn,Fin.eta]⟩

variable {I : Type} [Finite I] (f : I → List Signal) (g : I → ℤ)

def box : Network Unit :=
  ⟨⟨id,fun _ => rfl⟩,fun _ => ⟨I,fun i p => (f i)[p.val]?.getD (0,0),g⟩⟩

set_option maxHeartbeats 4000000 in
lemma small {d : ℕ} (hc : Nat.card I ≤ 2^d) (hf : ∀ i, ∀ x ∈ f i, Fits d x)
    (hg : ∀ i, |g i| ≤ 1) : ∀ v, ((box f g).rule v).Small d := by
  have h (i : I) (p : Port) : Fits d ((f i)[p.val]?.getD (0,0)) := by
    by_cases k : p.val < (f i).length
    · rw [List.getElem?_eq_getElem k]
      exact hf _ _ (List.getElem_mem k)
    rw [List.getElem?_eq_none (not_lt.mp k)]
    exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  exact fun _ => ⟨hc,fun i p => (h i p).1,fun i p => (h i p).2,hg⟩

end Node

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

abbrev Slice := ℕ → Bool

structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix : ∀ s a b, mix s (mix s a b) (mix s b a) = a

instance instP52Spacefinite : (fun {α : Sort _} (_ : α) => α) (@Space.finite) := @Space.finite

def Space.prod (X Y : Space) : Space :=
  ⟨X.el × Y.el,fun s x y => (X.mix s x.1 y.1,Y.mix s x.2 y.2),
    fun s x y => Prod.ext (X.mix_mix s x.1 y.1) (Y.mix_mix s x.2 y.2)⟩

def Space.atom (I : Type) [Fintype I] (k : ℕ) : Space :=
  ⟨I,fun s x y => if s k then x else y,fun s x y => by by_cases h : s k <;> simp [h]⟩

def Space.family {V : Type} (p : V → ℕ) (T : V → Type) [Fintype (∀ v, T v)] : Space :=
  ⟨∀ v, T v,fun s x y v => if s (p v) then x v else y v,
    fun s x y => by funext v; by_cases h : s (p v) <;> simp [h]⟩

def terminal (w s : ℕ) := Space.family (@Fin.val s) (fun _ => Msg w)
abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

variable {X Y : Space} {I J : Type} {v : ℕ} {S : Slice}

def Preserves (u : X.el → Y.el) := ∀ s x y, u (X.mix s x y) = Y.mix s (u x) (u y)
def Local (v : ℕ) (u : X.el → I) := ∀ s x y, u (X.mix s x y) = if s v then u x else u y
def SeparableAt (s : Slice) (f : X.el → ℤ) :=
  ∀ x y, f (X.mix s x y) * f (X.mix s y x) = f x * f y
def Separable (f : X.el → ℤ) := ∀ s, SeparableAt s f

set_option maxHeartbeats 4000000 in
lemma Local.post {u : X.el → I} (h : Local v u) (g : I → J) :
    Local v (fun x => g (u x)) := by
  intro s x y
  beta_reduce
  rw [h,apply_ite g]

set_option maxHeartbeats 4000000 in
lemma Local.pull {u : Y.el → I} (h : Local v u) {f : X.el → Y.el} (a : Preserves f) :
    Local v (fun x => u (f x)) := by
  intro s x y
  beta_reduce
  rw [a,h]

set_option maxHeartbeats 4000000 in
lemma Local.pair {f : X.el → I} {g : X.el → J} (h : Local v f) (e : Local v g) :
    Local v (fun x => (f x,g x)) := by
  intro s x y
  beta_reduce
  rw [h,e]
  split <;> rfl

set_option maxHeartbeats 4000000 in
lemma Local.separable {f : X.el → ℤ} (h : Local v f) : Separable f := by
  intro s x y
  rw [h,h]
  split <;> first | rfl | exact mul_comm _ _

set_option maxHeartbeats 4000000 in
lemma Separable.mul {f g : X.el → ℤ} (h : Separable f) (e : Separable g) :
    Separable (fun x => f x * g x) := by
  intro s x y
  rw [mul_mul_mul_comm,h s,e s,mul_mul_mul_comm]

set_option maxHeartbeats 4000000 in
lemma Separable.pull {f : Y.el → ℤ} (h : Separable f) {u : X.el → Y.el} (e : Preserves u) :
    Separable (fun x => f (u x)) := by
  intro s x y
  beta_reduce
  rw [e,e,h s]

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {X Y : Space} {I J : Type} {v : ℕ} {S : Slice}

set_option maxHeartbeats 4000000 in
lemma SeparableAt.mask {f : X.el → ℤ} (h : SeparableAt S f)
    (P : X.el → Prop) [DecidablePred P] (a : ∀ {x y}, P x → P y → P (X.mix S x y)) :
    SeparableAt S (fun x => if P x then f x else 0) := by
  intro x y
  have e : (P (X.mix S x y) ∧ P (X.mix S y x)) ↔ P x ∧ P y := by
    constructor
    · rintro ⟨u,v⟩
      exact ⟨X.mix_mix S x y ▸ a u v,X.mix_mix S y x ▸ a v u⟩
    exact fun ⟨u,v⟩ => ⟨a u v,a v u⟩
  beta_reduce
  simp only [ite_mul,zero_mul]
  simp only [mul_ite,mul_zero,← ite_and,e,h x y]

set_option maxHeartbeats 4000000 in
lemma SeparableAt.trace {g : (X.prod Y).el → ℤ} (h : SeparableAt S g) :
    SeparableAt S (fun x : X.el => ∑ y : Y.el, g (x,y)) := by
  intro x y
  let r (a : Y.el × Y.el) := (Y.mix S a.1 a.2,Y.mix S a.2 a.1)
  have e : Function.Involutive r := by
    intro a
    exact Prod.ext (Y.mix_mix S a.1 a.2) (Y.mix_mix S a.2 a.1)
  beta_reduce
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (e.toPerm r) _ _ (fun a => (h (x,a.1) (y,a.2)).symm)

def Stable (P : X.el → Prop) := ∀ s, ∀ {x y}, P x → P y → P (X.mix s x y)

set_option maxHeartbeats 4000000 in
lemma Stable.and {P Q : X.el → Prop} (h : Stable P) (k : Stable Q) :
    Stable (fun x => P x ∧ Q x) :=
  fun s _ _ x y => ⟨h s x.1 y.1,k s x.2 y.2⟩

set_option maxHeartbeats 4000000 in
lemma Local.test {f : X.el → I} (h : Local v f) (P : I → Prop) :
    Stable (fun x => P (f x)) := by
  intro s x y a b
  rw [h]
  split <;> assumption

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing

structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N

set_option maxHeartbeats 4000000 in
lemma Edge.ext {N : ℕ} {a b : Edge N} (h0 : a.src = b.src) (h1 : a.tgt = b.tgt) : a = b := by
  cases a; cases b; simp_all

variable {X Y : Space} {N w s : ℕ} {e : Edge N}

def Edge.code (e : Edge N) : Fin N × Fin N :=
  (⟨e.src,e.le.trans_lt e.lt⟩,⟨e.tgt,e.lt⟩)

set_option maxHeartbeats 4000000 in
lemma Edge.inj : Function.Injective (@Edge.code N) := by
  intro a b h
  exact Edge.ext (congrArg Fin.val (congrArg Prod.fst h))
    (congrArg Fin.val (congrArg Prod.snd h))

instance : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj
set_option maxHeartbeats 4000000 in
lemma card_edge : Fintype.card (Edge N) ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ (@Edge.inj N)

def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

def Strand.Ok (f : Strand X e) (x : X.el) := f.a x = f.b x

def pack (k l : ℕ) : Label k × Label l ≃ Label (k+l) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

def Strand.merge (f g : Strand X e) : Strand X e :=
  ⟨f.d+g.d,_,_,(f.la.pair g.la).post (pack ..),(f.lb.pair g.lb).post (pack ..)⟩

set_option maxHeartbeats 4000000 in
lemma Strand.merge_ok (f g : Strand X e) (x) : (f.merge g).Ok x ↔ f.Ok x ∧ g.Ok x :=
  by simp [merge,Ok]

set_option maxHeartbeats 4000000 in
lemma Strand.peel (f : Strand X e) {k : ℕ} (h : k ≤ f.d) :
    ∃ (a b : X.el → Label k) (r : Strand X e),
      Local e.src a ∧ Local e.tgt b ∧ f.d = r.d+k ∧ ∀ x, f.Ok x ↔ r.Ok x ∧ a x = b x := by
  let code : Label f.d ≃ Label (f.d-k) × Label k :=
    Fintype.equivOfCardEq (by simp [Label,← pow_add,h])
  let r : Strand X e := ⟨_,_,_,f.la.post (Prod.fst ∘ code),f.lb.post (Prod.fst ∘ code)⟩
  exact ⟨_,_,r,f.la.post (Prod.snd ∘ code),f.lb.post (Prod.snd ∘ code),
    (Nat.sub_add_cancel h).symm,fun x => code.injective.eq_iff.symm.trans Prod.ext_iff⟩

structure Web (N : ℕ) (X : Space) where
  strand : ∀ e : Edge N, Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d
def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x
def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e
def Fat (k a b : ℕ) : Prop := ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

def pull {g : Y.el → X.el} (h : Preserves g) : Web N Y :=
  ⟨fun e => ⟨_,_,_,(W.strand e).la.pull h,(W.strand e).lb.pull h⟩⟩

set_option maxHeartbeats 4000000 in
lemma ok_pull {g : Y.el → X.el} (h : Preserves g) (y) : (W.pull h).Ok y ↔ W.Ok (g y) :=
  Iff.rfl
set_option maxHeartbeats 4000000 in
lemma cost_pull {g : Y.el → X.el} (h : Preserves g) (f) : (W.pull h).cost f = W.cost f := rfl

def blank (N : ℕ) (X : Space) : Web N X :=
  ⟨fun _ => ⟨0,fun _ => 0,fun _ => 0,fun _ _ _ => by simp,fun _ _ _ => by simp⟩⟩

set_option maxHeartbeats 4000000 in
lemma blank_ok (x : X.el) : (blank N X).Ok x := fun _ => rfl
set_option maxHeartbeats 4000000 in
lemma blank_cost (f) : (blank N X).cost f = 0 := by simp [cost,d,blank]

end Web

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Node

variable {I : Type} [Finite I] (f : I → List Signal) (g : I → ℤ) {k : ℕ}

set_option maxHeartbeats 4000000 in
lemma unused {u : Dart Unit → Map.Plane}
    (h : (box f g).graph.Flow (legs k) u) {p : Port} (hp : k ≤ p.val) : u (port p) = 0 := by
  have a : u (port p) = -u (port p) := h.neg (port p) (by simpa using hp)
  have b := add_eq_zero_iff_eq_neg.mpr a
  exact Prod.ext (add_self_eq_zero.mp (congrArg Prod.fst b)) (add_self_eq_zero.mp (congrArg Prod.snd b))

set_option maxHeartbeats 4000000 in
lemma good (hk : k ≤ 4) : (box f g).Good (legs k) := by
  have inj : Function.Injective port := fun _ _ h => congrArg Prod.snd h
  refine ⟨(List.nodup_ofFn.mpr inj).sublist (List.take_sublist ..),fun _ _ => rfl,?_,
    .node k,fun x y => by rw [Subsingleton.elim x y]; exact Relation.ReflTransGen.refl⟩
  intro u h
  rw [Map.totalArea,finsum_unique]
  suffices a : ∀ n : ℕ, k ≤ n → n ≤ 4 → Map.area ((legs n).map u) = Map.area ((legs k).map u)
      from a _ hk le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n hn ih =>
    intro b
    let p : Port := ⟨n,b⟩
    have e : legs (n+1) = legs n ++ [port p] := by
      unfold legs
      rw [List.take_add_one,List.getElem?_eq_getElem (by simpa using b),List.getElem_ofFn]
      rfl
    rw [e,List.map_append,List.map_singleton,unused f g h (p:=p) hn,Map.area_append,
      ih (by omega)]
    simp [Map.area,Map.wedge]

set_option maxHeartbeats 4000000 in
lemma eval (hk : k ≤ 4) (hl : ∀ i, (f i).length = k) (hf : Function.Injective f) (i : I) :
    (box f g).eval (legs k) (f i) = g i := by
  let A := box f g
  have view (s : A.States) : (legs k).map (A.msg s) = f (s ()) := by
    apply List.ext_getElem
    · rw [List.length_map,hl (s ()),legs,List.length_take,List.length_ofFn,min_eq_left hk]
    intro n hn h
    simp only [List.getElem_map,legs,List.getElem_take,List.getElem_ofFn]
    change (f (s ()))[n]?.getD _ = _
    rw [List.getElem?_eq_getElem h]
    rfl
  let s : A.States := fun _ => i
  have ok : A.Legal (legs k) s (f i) := by
    refine ⟨?_,view s⟩
    rintro ⟨⟨⟩,p⟩ hp
    have a : (f i).length ≤ p.val := (hl i).trans_le (le_of_not_gt (fun e => hp ((mem_legs p).mpr e)))
    change (f i)[p.val]?.getD (0,0) = ((f i)[p.val]?.getD (0,0)).swap
    rw [List.getElem?_eq_none a]
    rfl
  change A.eval (legs k) (f i) = _
  have unique (t : A.States) (ht : A.Legal (legs k) t (f i)) : t = s := by
    funext v
    cases v
    exact hf ((view t).symm.trans ht.boundary)
  rw [Network.eval,finsum_eq_single _ s]
  · rw [ite_eq_left ok,Network.weight,finprod_unique]
    rfl
  intro t ht
  exact ite_eq_right (fun v => ht (unique t v))

end SumProductProof.Patch.Node

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}

def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧ (∀ v, (A.rule v).Small (3*d+2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧ Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i::l.map (encode x)) = M x i

namespace Decoder
open Node

set_option maxHeartbeats 4000000 in
lemma leaf (k : Fin s) (g : Msg w → Label d → ℤ) (h : ∀ x i, |g x i| ≤ 1) :
    Decoder [k] (fun x i => g (x k) i) := by
  let f : Msg w × Label d → List Signal := fun a => [diag a.2,send a.1]
  have emb : Function.Injective f := by
    intro a b e
    have p := List.cons.inj e
    exact Prod.ext (send_inj (List.cons.inj p.2).1) (diag_inj p.1)
  have c : Nat.card (Msg w × Label d) ≤ 2^(3*d+2*w) := by
    simp only [Msg,Label,Nat.card_prod,Nat.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ok (a : Msg w × Label d) : ∀ i ∈ f a, Fits (3*d+2*w) i := by
    simp only [f,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact (fits_diag _).mono (by omega)
    exact (fits_send _).mono (by omega)
  let u := Function.uncurry g
  refine ⟨Unit,inferInstance,box f u,port 0,[port 1],good f u (k:=2) (by decide),
    small f u c ok (fun a => h _ _),fun a => ⟨(a ()).2,rfl⟩,rfl,by simp,?_⟩
  exact fun x i => eval f u (k:=2) (by decide) (fun _ => rfl) emb (x k,i)

abbrev Triple (d : ℕ) := Label d × Label d × Label d
def outputs (a : Triple d) := [diag a.1,diag a.2.1,diag a.2.2]

set_option maxHeartbeats 4000000 in
lemma output_inj : Function.Injective (@outputs d) := by
  intro a b h
  simp only [outputs,List.cons.injEq,diag_inj.eq_iff,and_true] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

set_option maxHeartbeats 4000000 in
lemma join_width (g : Label d → Label d → Label d → ℤ) (h : ∀ i j k, |g i j k| ≤ 1)
    (w : ℕ) : ∀ v, ((box outputs (fun a : Triple d => g a.2.1 a.2.2 a.1)).rule v).Small
      (3*d+2*w) := by
  refine small _ _ ?_ ?_ (fun a => h _ _ _)
  · simp only [Triple,Label,Nat.card_prod,Nat.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro a i hi
  simp only [outputs,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> exact (fits_diag _).mono (by omega)

end Decoder

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}
variable {l r : List (Fin s)} {τ : Bdy w s → ℤ}

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

@[simp] lemma splice_self (l : List (Fin s)) (x : Bdy w s) : splice l x x = x := by
  ext i <;> simp [splice]

set_option maxHeartbeats 4000000 in
lemma splice_append (l r : List (Fin s)) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice (l++r) (splice l x y) z := by
  funext i
  simp only [splice,List.mem_append]
  split_ifs <;> tauto

set_option maxHeartbeats 4000000 in
lemma splice_comm (e : l.Disjoint r) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice r y (splice l x z) := by
  funext i
  by_cases a : i ∈ l
  · simp [splice,a,show i ∉ r from e a]
  simp [splice,a]

def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ a : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ, (∀ i, |c i| ≤ 1) ∧
    ∀ y, τ (splice l x y) = ∑ i, τ (splice l (a i) y) * c i

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (a : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ), Decoder l M ∧
    ∀ x y, τ (splice l x y) = ∑ i, τ (splice l (a i) y) * M x i

set_option maxHeartbeats 4000000 in
lemma Thin.leaf (i : Fin s) (h : Spanned τ d [i]) : Thin τ d [i] := by
  obtain ⟨a,u⟩ := h
  choose g hg eg using fun z => u (fun _ => z)
  refine ⟨a,_,Decoder.leaf i g hg,fun x y => ?_⟩
  have k : splice [i] (fun _ => x i) y = splice [i] x y := by
    funext j;by_cases b : j = i <;> simp [splice,b]
  rw [← k]
  exact eg _ _

set_option maxHeartbeats 4000000 in
lemma Spanned.pad {I : Type} [Fintype I] (a : I → Bdy w s) (b : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
      ∀ y, τ (splice l x y) = ∑ i, τ (splice l (a i) y) * c i) : Spanned τ d l := by
  obtain ⟨e⟩ : Nonempty (I ↪ Label d) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using b)
  refine ⟨Function.extend e a (fun _ => default),fun x => ?_⟩
  obtain ⟨c,hc,k⟩ := h x
  refine ⟨Function.extend e c 0,?_,?_⟩
  · intro j
    by_cases v : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := v
      rw [e.injective.extend_apply]
      exact hc i
    rw [Function.extend_apply' c _ _ v]
    simp
  intro y
  rw [k]
  exact Fintype.sum_of_injective e e.injective _ _
    (fun i hi => by rw [Function.extend_apply' c _ _ hi];simp)
    (fun i => by rw [e.injective.extend_apply,e.injective.extend_apply])

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Decoder

open Crossing
variable {w s d : ℕ}
open Node Network
variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}

set_option maxHeartbeats 4000000 in
lemma fork (a : Decoder l L) (b : Decoder r R)
    (g : Label d → Label d → Label d → ℤ) (h : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l++r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  obtain ⟨V,_,A,p,t,ad,aw,ap,at',av,ae⟩ := a
  obtain ⟨W,_,B,q,u,bd,bw,bp,bt,bv,be⟩ := b
  let val (a : Triple d) := g a.2.1 a.2.2 a.1
  let C := box outputs val
  let j : Network.Joint C B [port 0,port 1] (port 2) [] q u := ⟨good _ _ (k:=3) (by decide),bd⟩
  let z := u.map (@right Unit W) ++ []
  let y : Network.Joint j.graft A [left (port 0)] (left (port 1)) z p t := ⟨j.good,ad⟩
  have legs : y.legs = left (left (port 0)) :: (t.map right ++ z.map left) := by simp [Network.Joint.legs]
  have wC := join_width g h w
  refine ⟨_,inferInstance,y.graft,left (left (port 0)),t.map right ++ z.map left,legs ▸ y.good,
      y.small (j.small wC bw) aw,fun a => ⟨(a (Sum.inl (Sum.inl ()))).1,rfl⟩,
      by simp [z,at',bt],?_,?_⟩
  · simp only [Nat.card_sum,Nat.card_eq_fintype_card (α:=Unit),Fintype.card_unit,List.length_append]
    omega
  intro x k
  have read (i : Label d) : j.graft.eval j.legs ([diag k,diag i] ++ r.map (encode x)) =
      ∑ a, g i a k * R x a := by
    rw [← List.append_nil ([_,_] ++ _),j.eval_graft diag diag_inj bp rfl (by simp [bt])]
    apply Finset.sum_congr rfl
    intro m _
    rw [be,diag_swap]
    exact congrArg (· * R x m) (Node.eval outputs val (k:=3) (by decide)
      (fun _ => rfl) output_inj (k,i,m))
  rw [← legs,List.map_append]
  change y.graft.eval y.legs ([diag k] ++ l.map (encode x) ++ r.map (encode x)) = _
  rw [y.eval_graft diag diag_inj ap rfl (by simp [at'])]
  apply Finset.sum_congr rfl
  intro i _
  rw [ae,diag_swap]
  exact congrArg (· * L x i) (read i)

end SumProductProof.Patch.Decoder

end
end
