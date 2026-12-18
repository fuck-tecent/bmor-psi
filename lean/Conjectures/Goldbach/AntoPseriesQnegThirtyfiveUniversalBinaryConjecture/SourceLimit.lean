import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceLimit
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.TupleTransfer

/-! From all ordered prime-ideal tuples to the continuous source model.
First sum over the two class labels in every bin. Grouping equal bins
produces the binomial weights in the packed label vectors. Integrating
out the unmarked labels leaves the conditional class averages. -/
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc35
open Grid Disc35.Tuple
namespace ClassSum
open Label

def Symmetric (f : List ℕ → ℝ) := ∀ ⦃a b⦄, List.Perm a b → f a = f b

def assign (p : List ℕ) (f : List ℕ → ℝ) := ∑ a ∈ labels p, f a

@[simp] theorem assign_nil (f : List ℕ → ℝ) : assign [] f = f [] := by
  simp [assign,labels,rows]

theorem assign_cons (i : ℕ) (p : List ℕ) (f : List ℕ → ℝ) :
    assign (i::p) f = assign p (fun a => f (digit i false::a)) +
      assign p (fun a => f (digit i true::a)) := by
  have hd : digit i false ≠ digit i true := by simp [digit]
  rw [assign,labels,sum_rows_cons,options,sum_insert (by simpa using hd),sum_singleton]
  rfl

theorem assign_congr {p : List ℕ} {f g : List ℕ → ℝ} (he : ∀ a ∈ labels p, f a = g a) :
    assign p f = assign p g := sum_congr rfl he

theorem assign_append (p q : List ℕ) (f : List ℕ → ℝ) :
    assign (p++q) f = assign p (fun a => assign q (fun b => f (a++b))) := by
  induction p generalizing f with
  | nil => simp
  | cons i p ih =>
    rw [List.cons_append,assign_cons,assign_cons,ih,ih]
    rfl

theorem assign_perm {p q : List ℕ} (hp : p.Perm q) {f : List ℕ → ℝ} (hf : Symmetric f) :
    assign p f = assign q f := by
  induction hp generalizing f with
  | nil => rfl
  | cons i _ ih =>
    rw [assign_cons,assign_cons,ih (fun _ _ h => hf (h.cons _)),ih (fun _ _ h => hf (h.cons _))]
  | swap i j p =>
    simp only [assign_cons]
    have he (a b : ℕ) : assign p (fun l => f (a::b::l)) = assign p (fun l => f (b::a::l)) :=
      assign_congr fun _ _ => hf (.swap ..)
    rw [he (digit j false) (digit i false),he (digit j true) (digit i false),
      he (digit j false) (digit i true),he (digit j true) (digit i true)]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

def block (i r k : ℕ) :=
  List.replicate (r-k) (digit i false) ++ List.replicate k (digit i true)

theorem block_mem (i : ℕ) {r k : ℕ} (h : k ≤ r) : block i r k ∈ labels (List.replicate r i) := by
  rw [mem_labels]
  constructor
  · intro j hj
    simp only [block,List.mem_append,List.mem_replicate] at hj
    rcases hj with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact Nat.succ_pos _
  simp only [block,List.map_append,List.map_replicate,forget_digit,← List.replicate_add,
    Nat.sub_add_cancel h]

theorem pascal (r : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (r+1+1), ((r+1).choose k:ℝ) * f k =
      (∑ k ∈ range (r+1), (r.choose k:ℝ) * f k) +
      ∑ k ∈ range (r+1), (r.choose k:ℝ) * f (k+1) := by
  rw [sum_range_succ',sum_range_succ' (fun k => (r.choose k:ℝ) * f k)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right]
  rw [sum_range_succ (fun k => (r.choose (k+1):ℝ) * f (k+1)),Nat.choose_succ_self,Nat.cast_zero,
    zero_mul,add_zero]
  ring

theorem assign_replicate (i r : ℕ) {f : List ℕ → ℝ} (hf : Symmetric f) :
    assign (List.replicate r i) f =
      ∑ k ∈ range (r+1), (r.choose k:ℝ) * f (block i r k) := by
  induction r generalizing f with
  | zero => simp [block]
  | succ r ih =>
    rw [List.replicate_succ,assign_cons,pascal r (fun k => f (block i (r+1) k)),
      ih (fun _ _ h => hf (h.cons _)),ih (fun _ _ h => hf (h.cons _))]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun k hk => ?_
      have : r+1-k = r-k+1 := by have := mem_range.mp hk; omega
      simp only [block,this,List.replicate_succ,List.cons_append]
    refine sum_congr rfl fun k _ => congrArg ((r.choose k:ℝ) * ·) (hf ?_)
    simp only [block,Nat.add_sub_add_right,List.replicate_succ]
    exact List.perm_middle.symm

theorem mem_append {p q a b : List ℕ} (ha : a ∈ labels p) (hb : b ∈ labels q) :
    a++b ∈ labels (p++q) := by
  rw [mem_labels] at *
  rw [List.forall_mem_append,List.map_append,ha.2,hb.2]
  exact ⟨⟨ha.1,hb.1⟩,rfl⟩

def unpack (g : Power) := g.flatMap fun u => List.replicate u.2 u.1

theorem unpack_groups (p : List ℕ) : unpack (groups p) = p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change unpack (match groups p with
      | [] => [(i,1)]
      | (j,k)::q => bif Nat.beq i j then (i,k+1)::q else (i,1)::(j,k)::q) = _
    cases he : groups p with
    | nil =>
      rw [he] at ih
      rw [← ih]; rfl
    | cons u q =>
      obtain ⟨j,k⟩ := u
      rw [he] at ih
      cases hb : Nat.beq i j
      · rw [← ih]; simp [hb,unpack]
      rw [Nat.beq_eq] at hb
      subst j
      rw [← ih]
      simp [unpack,List.replicate_succ]

theorem odd_append (a b : List ℕ) : numOdd (a++b) = numOdd a + numOdd b := by
  simp [numOdd]

def bitsOf (a : List ℕ) := (a.map fun j => 32^(j-1)).sum
def costOf (a : List ℕ) := (a.map Weights.cost).sum

/-- A mark represents the counts, class parity and auxiliary cost of a
label word. Its multiplicity is handled by the outer sum. -/
structure Represents (m : Mark) (a : List ℕ) : Prop where
  bits : m.bits = bitsOf a
  odd : m.odd = numOdd a
  cost : m.cost = costOf a

theorem Represents.put_block {m : Mark} {a : List ℕ} (hm : Represents m a)
    (i r k : ℕ) : Represents (put i r k m) (block i r k ++ a) := by
  constructor
  · change m.bits + ((r-k+k*32) <<< (10*i)) = _
    rw [Nat.shiftLeft_eq,hm.bits]
    simp only [bitsOf,block,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
      smul_eq_mul,digit,Bool.toNat_false,Bool.toNat_true,add_zero,Nat.add_sub_cancel,pow_succ]
    rw [show 2^(10*i) = (32:ℕ)^(2*i) by
      rw [show 10*i = 5*(2*i) by omega,pow_mul];rfl]
    ring
  · change k + m.odd = _
    rw [hm.odd,odd_append]
    simp [block,numOdd]
  change m.cost + ((r-k)*Weights.cost (2*i+1) + k*Weights.cost (2*i+2)) = _
  rw [hm.cost]
  simp only [costOf,block,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    smul_eq_mul,digit,Bool.toNat_false,Bool.toNat_true,add_zero,add_assoc]
  rw [show (1:ℕ)+1=2 from rfl]
  ac_rfl

def packed (l : List Mark) (g : Mark → ℝ) := (l.map fun m => (m.ways:ℝ) * g m).sum

theorem packed_append (l r : List Mark) (g : Mark → ℝ) :
    packed (l++r) g = packed l g + packed r g := by simp [packed]

theorem packed_step (i r : ℕ) (l : List Mark) (g : Mark → ℝ) (ks : List ℕ) :
    packed (ks.flatMap (fun k => l.map (put i r k))) g =
      (ks.map fun k => (r.choose k:ℝ) * packed l (fun m => g (put i r k m))).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,packed_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [packed,packed,List.map_map,← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    change ((bc r k * m.ways : ℕ):ℝ) * g (put i r k m) = _
    rw [bc_eq,Nat.cast_mul,mul_assoc]

theorem packed_cons (i r : ℕ) (q : Power) (g : Mark → ℝ) :
    packed (vectors ((i,r)::q)) g =
      ∑ k ∈ range (r+1), (r.choose k:ℝ) * packed (vectors q) (fun m => g (put i r k m)) := by
  have h := packed_step i r (vectors q) g (List.range (r+1))
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at h
  exact h

theorem assign_unpack (q : Power) {f : List ℕ → ℝ} {g : Mark → ℝ} (hf : Symmetric f)
    (he : ∀ a ∈ labels (unpack q), ∀ m, Represents m a → f a = g m) :
    assign (unpack q) f = packed (vectors q) g := by
  induction q generalizing f g with
  | nil =>
    have h := he [] (by simp [labels,rows,unpack]) ⟨0,0,1,0⟩ ⟨rfl,rfl,rfl⟩
    change assign [] f = packed [⟨0,0,1,0⟩] g
    simp [h,packed]
  | cons u q ih =>
    obtain ⟨i,r⟩ := u
    change assign (List.replicate r i ++ unpack q) f = _
    rw [assign_append,assign_replicate,packed_cons]
    · refine sum_congr rfl fun k hk => congrArg ((r.choose k:ℝ) * ·) ?_
      apply ih (fun _ _ h => hf (h.append_left _))
      intro a ha m hm
      exact he _ (mem_append (block_mem i (Nat.le_of_lt_succ (mem_range.mp hk))) ha) _
        (hm.put_block i r k)
    intro a b h
    exact assign_congr fun _ _ => hf (h.append_right _)

theorem assign_packed (p : List ℕ) {f : List ℕ → ℝ} {g : Mark → ℝ} (hf : Symmetric f)
    (he : ∀ a ∈ labels p, ∀ m, Represents m a → f a = g m) :
    assign p f = packed (vectors (groups p)) g := by
  have h := assign_unpack (groups p) hf (g:=g)
  rw [unpack_groups] at h
  exact h he

/-! Five-bit fields do not carry across labels. -/
def code (a : List ℕ) := (a.map fun j => 32^j).sum

def down : ℕ → Option ℕ
  | 0 => none
  | j+1 => some j

theorem code_step (a : List ℕ) :
    code a = a.count 0 + 32*code (a.filterMap down) := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    cases j with
    | zero =>
      rw [show code (0::a) = 1 + code a from rfl,ih,List.count_cons_self]
      simp only [List.filterMap_cons,down]
      omega
    | succ j =>
      rw [show code ((j+1)::a) = 32^(j+1) + code a from rfl,ih]
      simp only [List.count_cons,beq_iff_eq,Nat.succ_ne_zero,ite_false,add_zero,
        List.filterMap_cons,down]
      rw [show code (j::a.filterMap down) = 32^j + code (a.filterMap down) from rfl,pow_succ]
      ring

theorem down_count (a : List ℕ) (j : ℕ) : (a.filterMap down).count j = a.count (j+1) := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    cases k <;> simp [List.filterMap_cons,down,List.count_cons,ih]

theorem code_digit (a : List ℕ) (ha : a.length < 32) (j : ℕ) :
    (code a / 32^j) % 32 = a.count j := by
  induction j generalizing a with
  | zero =>
    rw [pow_zero,Nat.div_one,code_step,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (List.count_le_length.trans_lt ha)]
  | succ j ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul,code_step,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (List.count_le_length.trans_lt ha),zero_add,
      ih _ ((List.length_filterMap_le ..).trans_lt ha),down_count]

theorem shifted_count (a : List ℕ) (h : ∀ j ∈ a, 0 < j) (j : ℕ) :
    (a.map (·-1)).count j = a.count (j+1) := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons,List.count_cons,ih h.2,beq_iff_eq,
      show k-1 = j ↔ k = j+1 by omega]

theorem Represents.get_count {m : Mark} {a : List ℕ} (hm : Represents m a)
    (hs : a.length < 32) (h : ∀ j ∈ a, 0 < j) (j : ℕ) : Grid.get m.bits j = a.count (j+1) := by
  change (m.bits >>> (5*j)) % 32 = _
  rw [hm.bits,Nat.shiftRight_eq_div_pow,pow_mul,← shifted_count a h,
    ← code_digit _ (by simpa using hs)]
  simp only [code,List.map_map,Function.comp_def,bitsOf,show 2^5 = (32:ℕ) by decide]

def powers (n : ℕ) := Model.firstPowers n ++ Model.lastPowers n
def powerCheck (n : ℕ) : Bool :=
  ((powers n).map fun e => e.1+1) == (decode n).dedup &&
    (powers n).all fun e => e.2 == (decode n).count (e.1+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem certified_powers : Cert.terms.all (fun r => powerCheck r.code) = true := by decide +kernel

theorem powers_spec {r : Cert.Term} (hr : r ∈ Cert.terms) :
    (powers r.code).map (fun e => e.1+1) = (decode r.code).dedup ∧
      ∀ e ∈ powers r.code, e.2 = (decode r.code).count (e.1+1) := by
  simpa only [powerCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] using
    List.all_eq_true.mp certified_powers r hr

theorem monomial_pattern {r : Cert.Term} (hr : r ∈ Cert.terms) (c : ℕ → ℕ) (u v : ℕ)
    (hu : ∀ j, j < 4 → Grid.get u j = c (j+1))
    (hv : ∀ j, 4 ≤ j → Grid.get v j = c (j+1)) :
    mon u (Model.firstPowers r.code) * mon v (Model.lastPowers r.code) =
      pattern c (decode r.code) := by
  let f (j : ℕ) := (c j).choose ((decode r.code).count j)
  have h (p : Power) (w : ℕ) (hp : ∀ e ∈ p, e ∈ powers r.code)
      (hw : ∀ e ∈ p, Grid.get w e.1 = c (e.1+1)) :
      mon w p = ((p.map (fun e => e.1+1)).map f).prod := by
    rw [mon_eq,List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    rw [hw _ he,(powers_spec hr).2 e (hp _ he)]
    rfl
  rw [h _ u (fun _ he => List.mem_append_left _ he)
      (fun e he => hu _ (of_decide_eq_true (List.mem_filter.mp he).2)),
    h _ v (fun _ he => List.mem_append_right _ he)
      (fun e he => hv _ (of_decide_eq_true (List.mem_filter.mp he).2)),
    ← List.prod_append,← List.map_append,← List.map_append]
  change (((powers r.code).map (fun e => e.1+1)).map f).prod = _
  rw [(powers_spec hr).1,← List.prod_toFinset f (List.nodup_dedup _),List.toFinset_dedup]
  rfl

theorem sum_list {α β : Type} [AddMonoid β] (f : α → β) (l : List α) :
    Model.listSum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Model.listSum_cons,List.map_cons,List.sum_cons,ih]

theorem channel_eq (s : Bool) (a b : Mark) (c : ℕ → ℕ)
    (hu : ∀ j, j < 4 → Grid.get a.bits j = c (j+1))
    (hv : ∀ j, 4 ≤ j → Grid.get b.bits j = c (j+1)) :
    Model.channel s a b = Weights.part s c := by
  rw [Model.channel,sum_list,Model.termList,List.map_map,Weights.part]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  simp only [Function.comp_apply,Model.monomial]
  rw [mul_left_comm,monomial_pattern hr c _ _ hu hv]
  split <;> simp

/-! The two packed alphabets and the unmarked tail. -/
def low (p : List ℕ) := p.filter fun i => Nat.blt i 2
def high (p : List ℕ) := p.filter fun i => Nat.ble 2 i && Nat.blt i 11
def rest (p : List ℕ) := p.filter fun i => !(Nat.blt i 11)

theorem partition_marked (p : List ℕ) :
    (low p ++ high p).Perm (p.filter fun i => Nat.blt i 11) := by
  have h := List.filter_append_perm (fun i => Nat.blt i 2) (p.filter fun i => Nat.blt i 11)
  rw [List.filter_filter,List.filter_filter] at h
  have h₁ : low p = p.filter (fun i => Nat.blt i 2 && Nat.blt i 11) := by
    apply List.filter_congr
    intro i _
    rw [Bool.eq_iff_iff,Bool.and_eq_true,Nat.blt_eq,Nat.blt_eq]
    omega
  have h₂ : high p = p.filter (fun i => !Nat.blt i 2 && Nat.blt i 11) := by
    apply List.filter_congr
    intro i _
    rw [Bool.eq_iff_iff,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      Nat.blt_eq,Nat.blt_eq,Nat.ble_eq]
    omega
  rw [h₁,h₂]
  exact h

theorem partition (p : List ℕ) : (low p ++ high p ++ rest p).Perm p :=
  ((partition_marked p).append_right _).trans (List.filter_append_perm (fun i => Nat.blt i 11) p)

theorem marked_eq (p : List ℕ) : marked p = (low p).length + (high p).length :=
  (partition_marked p).length_eq.symm.trans List.length_append

theorem rest_length (p : List ℕ) : marked p + (rest p).length = p.length := by
  rw [marked_eq,← List.length_append,← List.length_append]
  exact (partition p).length_eq

theorem low_range {a p : List ℕ} (ha : a ∈ labels (low p)) {j : ℕ} (hj : j ∈ a) :
    0 < j ∧ j ≤ 4 := by
  obtain ⟨h,he⟩ := mem_labels.mp ha
  have hl : forget j ∈ low p := he ▸ List.mem_map_of_mem hj
  have hi := (List.mem_filter.mp hl).2
  rw [Nat.blt_eq] at hi
  unfold forget at hi
  exact ⟨h _ hj,by omega⟩

theorem high_range {b p : List ℕ} (hb : b ∈ labels (high p)) {j : ℕ} (hj : j ∈ b) :
    4 < j ∧ j ≤ 22 := by
  have hl : forget j ∈ high p := (mem_labels.mp hb).2 ▸ List.mem_map_of_mem hj
  have hi := (List.mem_filter.mp hl).2
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hi
  unfold forget at hi
  omega

theorem rest_range {d p : List ℕ} (hd : d ∈ labels (rest p)) {j : ℕ} (hj : j ∈ d) :
    22 < j := by
  have hl : forget j ∈ rest p := (mem_labels.mp hd).2 ▸ List.mem_map_of_mem hj
  have hi := (List.mem_filter.mp hl).2
  rw [Bool.not_eq_true',← Bool.not_eq_true,Nat.blt_eq] at hi
  unfold forget at hi
  omega

theorem cost_sum (a : List ℕ) (ha : ∀ j ∈ a, 0 < j ∧ j ≤ 22) :
    (∑ i ∈ range 22, a.count (i+1) * Weights.cost (i+1)) = costOf a := by
  induction a with
  | nil => simp [costOf]
  | cons j a ih =>
    rw [List.forall_mem_cons] at ha
    have he (i : ℕ) : j = i+1 ↔ j-1 = i := by omega
    simp only [List.count_cons,beq_iff_eq,he,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      ih ha.2,sum_ite_eq,ite_eq_left (mem_range.mpr (show j-1 < 22 by omega)),
      Nat.sub_add_cancel ha.1.1]
    rw [add_comm]; rfl

structure Fits (p a b : List ℕ) (u v : Mark) : Prop where
  left : a ∈ labels (low p)
  right : b ∈ labels (high p)
  first : Represents u a
  last : Represents v b

namespace Fits
variable {p a b : List ℕ} {u v : Mark}

theorem length (h : Fits p a b u v) : (a++b).length = marked p := by
  rw [List.length_append,rows_length h.left,rows_length h.right,marked_eq]

theorem odd (h : Fits p a b u v) : numOdd (a++b) = u.odd + v.odd := by
  rw [odd_append,h.first.odd,h.last.odd]

theorem channel (h : Fits p a b u v) (hp : p.length ≤ 21) (s : Bool) :
    Model.channel s u v = Weights.part s (fun j => (a++b).count j) := by
  have hl := h.length
  rw [List.length_append] at hl
  have ht := rest_length p
  apply channel_eq
  · intro j hj
    rw [h.first.get_count (by omega) (mem_labels.mp h.left).1,List.count_append,
      List.count_eq_zero_of_not_mem (show j+1 ∉ b from fun e => by
        have := high_range h.right e; omega),add_zero]
  intro j hj
  rw [h.last.get_count (by omega) (mem_labels.mp h.right).1,List.count_append,
    List.count_eq_zero_of_not_mem (show j+1 ∉ a from fun e => by
      have := low_range h.left e; omega),zero_add]

theorem aux (h : Fits p a b u v) : Weights.aux (fun j => (a++b).count j) = Label.v u v := by
  have hh : ∀ j ∈ a++b, 0 < j ∧ j ≤ 22 := by
    intro j hj
    rcases List.mem_append.mp hj with he|he
    · have := low_range h.left he; omega
    have := high_range h.right he; omega
  rw [Weights.aux,cost_sum _ hh,costOf,List.map_append,List.sum_append]
  change _ = 1199 + (u.cost + v.cost)
  rw [h.first.cost,h.last.cost]
  rfl

end Fits

theorem marked_pair {p : List ℕ} (h : p.length = 2) (ht : 64 < top p) : marked p ≤ 1 := by
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp h
  have hu : 64 < right i + right j := by simpa [top] using ht
  have hn : ¬(i < 11 ∧ j < 11) := fun e => by
    have := (bin_bounds i).2.2 e.1
    have := (bin_bounds j).2.2 e.2
    omega
  simp only [marked,List.filter_cons,List.filter_nil,Nat.blt_eq]
  split_ifs <;> simp_all

theorem short_sign (a : List ℕ) (h : a.length ≤ 1) :
    0 ≤ Weights.value (fun j => a.count j) := by
  rcases eq_or_lt_of_le h with h|h
  · obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp h
    exact good_singleton_sign j (fun _ _ _ => rfl)
  have hz : a = [] := List.length_eq_zero_iff.mp (by omega)
  subst a
  rw [no_mark_value (c:=fun j => ([]:List ℕ).count j) (fun _ _ _ => rfl)]
  exact zero_le_one

theorem positive_part (a b : ℕ) :
    max (((a:ℝ) - b) / Cert.unit) 0 = ((a-b:ℕ):ℝ) / Cert.unit := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))
      (Nat.cast_nonneg _))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
    max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h))
      (Nat.cast_nonneg _))]

def goodOnly (k : Channel) : Bool := decide (k = .F)

def amountCore (k : Channel) (x y z : ℝ) : ℝ :=
  match k with
  | .F | .P => x
  | .N => y
  | .B => x + y
  | .J => y^2 / z

def amount (k : Channel) (u v : Mark) : ℝ :=
  amountCore k (Model.plus u v) (Model.minus u v) (Label.v u v)

def evenCount (o : ℕ) : ℝ := if o % 2 = 0 then 1 else 0
def goodCount (n o : ℕ) : ℝ := if n = 2 ∧ o = 2 then 1 else 0

def accept (good : Bool) (n o : ℕ) :=
  if good then goodCount n o else evenCount o - goodCount n o

def accepted (k : Channel) (a : List ℕ) := if numOdd a % 2 = 0 then score k a else 0

theorem symmetric_score (k : Channel) : Symmetric (accepted k) := by
  intro a b h
  have he : numOdd a = numOdd b := (h.filter _).length_eq
  have hg : GoodWord a ↔ GoodWord b := by rw [GoodWord,GoodWord,h.length_eq,he]
  have hw : wordData a = wordData b :=
    Weights.vector_congr hg (fun j _ _ => h.count_eq j)
  rw [accepted,accepted,he,score,score,hw]

theorem allowed_sum (k : Channel) (p : List ℕ) :
    ∑ a ∈ allowed p, score k a = assign p (accepted k) := by
  have he : allowed p = (labels p).filter fun a => numOdd a % 2 = 0 := by
    ext a; rw [mem_allowed,mem_filter]
  rw [he,sum_filter]; rfl

theorem read_from_parts (k : Channel) (n o : ℕ) (D : Signed.Data) (x y z : ℝ)
    (hF : D.F = if n = 2 ∧ o = 2 then x / Cert.unit else 0)
    (hP : D.P = if n = 2 ∧ o = 2 then 0 else x / Cert.unit)
    (hN : D.N = if n = 2 ∧ o = 2 then 0 else y / Cert.unit)
    (hJ : D.J = D.N^2 / (z / Cert.unit)) :
    (if o % 2 = 0 then k.read D else 0) =
      accept (goodOnly k) n o * (amountCore k x y z / Cert.unit) := by
  by_cases he : o % 2 = 0
  · rw [ite_eq_left he]
    by_cases hg : n = 2 ∧ o = 2
    · cases k <;> simp [Channel.read,hF,hP,hJ,hN,hg,accept,goodOnly,goodCount,evenCount,amountCore]
    cases k <;> simp [Channel.read,hF,hP,hJ,hN,hg,accept,goodOnly,goodCount,evenCount,he,amountCore]
    · norm_num [Cert.unit]
      ring
    exact (add_div ..).symm
  have hg : ¬(n = 2 ∧ o = 2) := by omega
  simp [he,hg,accept,goodCount,evenCount]

theorem split_if (p : Prop) [inst : Decidable p] (x y : ℝ) :
    @ite ℝ p (Classical.propDecidable p) x y = if p then x else y :=
  congrArg (fun d => @ite ℝ p d x y) (Subsingleton.elim _ inst)

theorem vector_read (k : Channel) (n o : ℕ) (c : ℕ → ℕ) (u v : Mark)
    (hs : n = 2 → 0 ≤ Weights.value c)
    (ht : ∀ s, Model.channel s u v = Weights.part s c)
    (hv : Weights.aux c = Label.v u v) :
    (if o % 2 = 0 then k.read (Weights.vector (n = 2 ∧ o = 2) c) else 0) =
      accept (goodOnly k) n o * (amount k u v / Cert.unit) := by
  have hw : max (Weights.value c) 0 = (Model.plus u v:ℝ) / Cert.unit := by
    rw [Weights.value,positive_part,Model.plus,ht,ht]
  have hn : max (-Weights.value c) 0 = (Model.minus u v:ℝ) / Cert.unit := by
    rw [Weights.value,← neg_div,neg_sub,positive_part,Model.minus,ht,ht]
  let D := Weights.vector (n = 2 ∧ o = 2) c
  have hF : D.F = if n = 2 ∧ o = 2 then (Model.plus u v:ℝ) / Cert.unit else 0 := by
    rw [← hw]
    exact split_if _ _ _
  have hP : D.P = if n = 2 ∧ o = 2 then 0 else (Model.plus u v:ℝ) / Cert.unit := by
    rw [← hw]
    exact split_if _ _ _
  have hN : D.N = if n = 2 ∧ o = 2 then 0 else (Model.minus u v:ℝ) / Cert.unit := by
    split
    · rename_i hg
      exact max_eq_right (neg_nonpos.mpr (hs hg.1))
    exact hn
  have hJ : D.J = D.N^2 / ((Label.v u v:ℝ) / Cert.unit) := by rw [← hv]; rfl
  exact read_from_parts k n o D _ _ _ hF hP hN hJ

theorem Fits.accepted_eq {p a b d : List ℕ} {u v : Mark} (h : Fits p a b u v)
    (hp : Cover.Active p) (hd : d ∈ labels (rest p)) (k : Channel) :
    accepted k (a++b++d) = accept (goodOnly k) p.length (u.odd + v.odd + numOdd d) *
      (amount k u v / Cert.unit) := by
  have hl : (a++b++d).length = p.length := by
    rw [List.length_append,h.length,rows_length hd,rest_length]
  have he : numOdd (a++b++d) = u.odd + v.odd + numOdd d := by rw [odd_append,h.odd]
  have hg : GoodWord (a++b++d) ↔ p.length = 2 ∧ u.odd + v.odd + numOdd d = 2 := by
    rw [GoodWord,he,hl,or_iff_right (by have := hp.1; omega)]
  have hw : wordData (a++b++d) = Weights.vector (p.length = 2 ∧ u.odd + v.odd + numOdd d = 2)
      (fun j => (a++b).count j) := by
    apply Weights.vector_congr hg
    intro j _ hj
    rw [List.count_append,List.count_eq_zero_of_not_mem (show j ∉ d from
      fun e => hj.not_gt (rest_range hd e)),add_zero]
  rw [accepted,score,he,hw]
  exact vector_read _ _ _ _ _ _ (fun h₂ => short_sign _ (h.length.le.trans
    (marked_pair h₂ hp.2.2.2.2.2))) (h.channel hp.2.1) h.aux

/-! With an unmarked factor left, one of the last two labels gives the
required total class. Without one we must test the marked parity itself. -/
@[simp] theorem odd_false (i : ℕ) (a : List ℕ) :
    numOdd (digit i false :: a) = numOdd a := by simp [numOdd]

@[simp] theorem odd_true (i : ℕ) (a : List ℕ) :
    numOdd (digit i true :: a) = numOdd a + 1 := by simp [numOdd]

theorem odd_le (a : List ℕ) : numOdd a ≤ a.length := List.length_filter_le _ _

theorem assign_even (q : List ℕ) (o : ℕ) :
    assign q (fun d => evenCount (o + numOdd d)) =
      if q = [] then evenCount o else (2:ℝ)^(q.length-1) := by
  induction q generalizing o with
  | nil => simp [numOdd]
  | cons i q ih =>
    rw [assign_cons,ite_eq_right (List.cons_ne_nil i q),List.length_cons,Nat.add_sub_cancel]
    have he (d : List ℕ) : o + (numOdd d + 1) = o + 1 + numOdd d := by omega
    simp only [odd_false,odd_true,he,ih]
    by_cases h : q = []
    · subst q
      simp only [ite_true,List.length_nil,pow_zero,evenCount]
      split_ifs <;> first | omega | norm_num
    rw [ite_eq_right h,ite_eq_right h,← two_mul,← pow_succ',
      Nat.sub_add_cancel (List.length_pos_iff.mpr h)]

theorem assign_odd_all (q : List ℕ) :
    assign q (fun d => if numOdd d = q.length then 1 else 0) = 1 := by
  induction q with
  | nil => simp [numOdd]
  | cons i q ih =>
    rw [assign_cons]
    simp only [odd_false,odd_true,List.length_cons,Nat.add_right_cancel_iff,ih,add_eq_right]
    apply sum_eq_zero
    intro d hd
    have h := (odd_le d).trans (rows_length hd).le
    exact ite_eq_right (by omega)

theorem assign_good {n m o : ℕ} (q : List ℕ) (h : m+q.length = n) (ho : o ≤ m) :
    assign q (fun d => goodCount n (o + numOdd d)) = if n = 2 ∧ m = o then 1 else 0 := by
  by_cases hg : n = 2 ∧ m = o
  · rw [ite_eq_left hg,← assign_odd_all q]
    apply assign_congr
    intro d _
    simp only [goodCount,show (n = 2 ∧ o + numOdd d = 2) ↔ numOdd d = q.length by omega]
  rw [ite_eq_right hg]
  apply sum_eq_zero
  intro d hd
  have hl := (odd_le d).trans (rows_length hd).le
  exact ite_eq_right (by omega)

def halfWays (good : Bool) (n m o : ℕ) :=
  if m < n ∨ o % 2 = 0 then
    if good then goodShare n m o else 2 - goodShare n m o
  else 0

def halfScale (n m : ℕ) : ℝ :=
  (2:ℝ)^(n-1) / (2 * (2:ℝ)^(if m < n then m else m-1))

theorem halfScale_eq (p : List ℕ) :
    halfScale p.length (marked p) = (2:ℝ)^(p.length-1) / parityDen p := by
  simp only [parityDen,Nat.mul_eq,Bool.cond_eq_ite,Nat.blt_eq,Nat.sub_eq,Nat.cast_mul,
    Nat.cast_ofNat,halfScale]
  have h (i : ℕ) : ((Nat.pow 2 i:ℕ):ℝ) = (2:ℝ)^i := by
    change (((2:ℕ)^i:ℕ):ℝ) = _
    rw [Nat.cast_pow,Nat.cast_ofNat]
  rw [h]

theorem ways_eq (p : List ℕ) (g : Bool) (u v : Mark) :
    ways p g u v = halfWays g p.length (marked p) (u.odd+v.odd) * (u.ways*v.ways) := by
  simp only [ways,Bool.cond_eq_ite,Nat.blt_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,
    Bool.or_eq_true,Nat.beq_eq,halfWays,ite_mul,zero_mul]
  rfl

theorem even_half {n m : ℕ} (q : List ℕ) (h : m+q.length = n) (o : ℕ) :
    assign q (fun d => evenCount (o + numOdd d)) =
      halfScale n m * (if m < n ∨ o % 2 = 0 then 2 else 0) := by
  rw [assign_even,halfScale]
  by_cases hq : q = []
  · subst q
    rw [List.length_nil,add_zero] at h
    subst n
    simp only [lt_self_iff_false,ite_false,false_or,ite_true,evenCount]
    split <;> field_simp
    ring
  have hl : m < n := by have := List.length_pos_iff.mpr hq; omega
  rw [ite_eq_right hq,ite_eq_left hl,ite_eq_left (Or.inl hl),
    show n-1 = m + (q.length-1) by omega,pow_add]
  field_simp

theorem good_half {n m o : ℕ} (hm : m ≤ n) (ho : o ≤ m) :
    (if n = 2 ∧ m = o then (1:ℝ) else 0) =
      halfScale n m * (if m < n ∨ o % 2 = 0 then (goodShare n m o:ℝ) else 0) := by
  by_cases hn : n = 2
  · subst n
    interval_cases m <;> interval_cases o <;> norm_num [halfScale,goodShare]
  simp only [hn,false_and,ite_false,goodShare,Bool.cond_eq_ite,Nat.beq_eq,Nat.cast_zero,
    ite_self,mul_zero]

theorem goodShare_le (n m o : ℕ) : goodShare n m o ≤ 2 := by
  simp only [goodShare,Bool.cond_eq_ite]
  split_ifs <;> decide

theorem assign_accept {n m o : ℕ} (q : List ℕ) (h : m+q.length = n) (ho : o ≤ m) (g : Bool) :
    assign q (fun d => accept g n (o+numOdd d)) =
      halfScale n m * (halfWays g n m o:ℝ) := by
  have hg := (assign_good q h ho).trans (good_half (by omega) ho)
  cases g
  · have he : assign q (fun d => accept false n (o+numOdd d)) =
        assign q (fun d => evenCount (o+numOdd d)) -
          assign q (fun d => goodCount n (o+numOdd d)) := by
      rw [assign,assign,assign,← sum_sub_distrib]; rfl
    rw [he,hg,even_half q h,← mul_sub]
    simp only [halfWays,Bool.false_eq_true,ite_false,Nat.cast_ite,Nat.cast_zero,
      Nat.cast_sub (goodShare_le _ _ _),Nat.cast_ofNat]
    split <;> ring
  simpa only [halfWays,ite_true,Nat.cast_ite,Nat.cast_zero,accept] using hg

def shareValue (p : List ℕ) (k : Channel) (u v : Mark) :=
  (halfWays (goodOnly k) p.length (marked p) (u.odd+v.odd):ℝ) * amount k u v

def packedTotal (p : List ℕ) (k : Channel) :=
  packed (lowerMarks p) (fun u => packed (higherMarks p) (shareValue p k u))

theorem packed_mul (l : List Mark) (c : ℝ) (f : Mark → ℝ) :
    packed l (fun u => c * f u) = c * packed l f := by
  simp only [packed,← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun _ _ => mul_left_comm ..

theorem Fits.tail_sum {p a b : List ℕ} {u v : Mark} (h : Fits p a b u v)
    (hp : Cover.Active p) (k : Channel) :
    assign (rest p) (fun d => accepted k (a++b++d)) =
      (halfScale p.length (marked p) / Cert.unit) * shareValue p k u v := by
  have ho : u.odd + v.odd ≤ marked p := by
    rw [← h.odd,← h.length]
    exact odd_le _
  have he : assign (rest p) (fun d => accepted k (a++b++d)) =
      assign (rest p) (fun d => accept (goodOnly k) p.length (u.odd+v.odd+numOdd d) *
        (amount k u v / Cert.unit)) := assign_congr fun _ hd => h.accepted_eq hp hd k
  rw [he,assign,← sum_mul]
  have ht := assign_accept (rest p) (rest_length p) ho (goodOnly k)
  unfold assign at ht
  rw [ht,shareValue]
  ring

theorem assigned_total {p : List ℕ} (hp : Cover.Active p) (k : Channel) :
    ∑ a ∈ allowed p, score k a =
      ((2:ℝ)^(p.length-1) / parityDen p / Cert.unit) * packedTotal p k := by
  rw [allowed_sum,← assign_perm (partition p) (symmetric_score k),
    assign_append,assign_append,← halfScale_eq,packedTotal,← packed_mul]
  apply assign_packed
  · intro a b h
    apply assign_congr
    intro c _
    exact assign_congr fun d _ => symmetric_score k ((h.append_right c).append_right d)
  intro a ha u hu
  rw [← packed_mul]
  apply assign_packed
  · intro b c h
    exact assign_congr fun d _ => symmetric_score k ((h.append_left a).append_right d)
  intro b hb v hv
  exact (Fits.mk ha hb hu hv).tail_sum hp k

def pairTotal (p : List ℕ) (f : Mark → Mark → ℝ) :=
  ((lowerMarks p).map fun u => ((higherMarks p).map (f u)).sum).sum

theorem pairTotal_congr {p : List ℕ} {f g : Mark → Mark → ℝ} (h : ∀ u v, f u v = g u v) :
    pairTotal p f = pairTotal p g := congrArg (pairTotal p) (funext fun u => funext (h u))

theorem packedTotal_eq (p : List ℕ) (k : Channel) :
    packedTotal p k =
      pairTotal p (fun u v => (ways p (goodOnly k) u v:ℝ) * amount k u v) := by
  unfold packedTotal packed pairTotal
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  dsimp only
  rw [ways_eq,shareValue,Nat.cast_mul,Nat.cast_mul]
  ring

theorem cast_accum {α : Type} (f : α → ℕ) (l : List α) :
    (accum f l:ℝ) = (l.map fun u => (f u:ℝ)).sum := by
  induction l with
  | nil => exact Nat.cast_zero
  | cons a l ih =>
    change ((f a + accum f l:ℕ):ℝ) = _
    rw [Nat.cast_add,ih,List.map_cons,List.sum_cons]

theorem cast_pairs (p : List ℕ) (f : Mark → Mark → ℕ) :
    (pairs p f:ℝ) = pairTotal p (fun u v => (f u v:ℝ)) := by
  simp only [pairs,cast_accum,pairTotal]

theorem cast_score (p : List ℕ) (g : Bool) (wp wn : Mark → Mark → ℕ) :
    (weightedScore wp wn p g:ℝ) = pairTotal p (fun u v =>
      (ways p g u v:ℝ) * (if g then (wp u v:ℝ) else (wp u v:ℝ) + wn u v)) := by
  rw [weightedScore,cast_pairs]
  apply pairTotal_congr
  intro u v
  simp only [Bool.cond_eq_ite,Nat.beq_eq,Nat.mul_eq,Nat.add_eq,Nat.cast_ite,Nat.cast_mul,
    Nat.cast_add,Nat.cast_zero]
  split
  · rename_i h
    rw [h,Nat.cast_zero,zero_mul]
  rfl

theorem cast_square (p : List ℕ) (wn : Mark → Mark → ℕ) :
    totalWith wn p =
      pairTotal p (fun u v => (ways p false u v:ℝ) * ((wn u v:ℝ)^2 / Label.v u v)) := by
  simp only [totalWith,sum_list]
  change pairTotal p (exactTaxWith wn p) = _
  apply pairTotal_congr
  intro u v
  rw [exactTaxWith,mul_div_assoc]

theorem total_good (p : List ℕ) : packedTotal p .F =
    ((if p.length = 2 then weightedScore Model.plus Model.minus p true else 0 : ℕ):ℝ) := by
  rw [packedTotal_eq]
  by_cases h : p.length = 2
  · rw [ite_eq_left h,cast_score]
    rfl
  rw [ite_eq_right h,Nat.cast_zero]
  have hz (u v : Mark) : ways p (goodOnly .F) u v = 0 := by
    change ways p true u v = 0
    rw [ways_eq]
    simp only [halfWays,goodShare,Bool.cond_eq_ite,Nat.beq_eq,h,ite_false,ite_true,
      ite_self,zero_mul]
  simp only [pairTotal,hz,Nat.cast_zero,zero_mul,List.sum_map_zero]

theorem total_bad (p : List ℕ) :
    packedTotal p .B = (weightedScore Model.plus Model.minus p false:ℝ) := by
  rw [packedTotal_eq,cast_score]
  rfl

theorem total_square (p : List ℕ) :
    packedTotal p .J = totalWith Model.minus p := by
  rw [packedTotal_eq,cast_square]
  rfl

/-- Exact class average in certificate units, also defined separately
for the positive and negative channels. -/
def average (k : Channel) (p : List ℕ) : ℝ := packedTotal p k / parityDen p

theorem average_good : average .F = Model.goodAvg :=
  funext fun p => congrArg (fun x : ℝ => x / parityDen p) (total_good p)

theorem average_bad : average .B = Model.badAvg :=
  funext fun p => congrArg (fun x : ℝ => x / parityDen p) (total_bad p)

theorem average_square : average .J = Model.squareAvg :=
  funext fun p => congrArg (fun x : ℝ => x / parityDen p) (total_square p)

theorem class_average {p : List ℕ} (hp : Cover.Active p) (k : Channel) :
    (∑ a ∈ allowed p, score k a) / (2:ℝ)^(p.length-1) = average k p / Cert.unit := by
  rw [assigned_total hp k,average]
  have h : (2:ℝ)^(p.length-1) ≠ 0 := by positivity
  rw [div_eq_iff h]
  ring

/-! Annular limits for each word and the finite sum. -/
def contribution (k : Channel) (p : List ℕ) : ℝ :=
  (∑ a ∈ allowed p, score k a) *
    (64 * Model.slice p / (2:ℝ)^(p.length-1)) / (stab p:ℝ)

def atom (k : Channel) : ℝ := if k = .F then 1 else 0

theorem active_contribution {p : List ℕ} (hp : Cover.Active p) (k : Channel) :
    contribution k p = Model.cell (average k) p := by
  have he := class_average hp k
  rw [contribution,Model.cell]
  calc
    _ = 64 * Model.slice p * ((∑ a ∈ allowed p, score k a) /
        (2:ℝ)^(p.length-1)) / stab p := by ring
    _ = _ := by rw [he];ring

theorem atom_split {g : Prop} (hg : g) {c : ℕ → ℕ} (hc : Weights.value c = 1) (k : Channel) :
    k.read (Weights.vector g c) = atom k := by
  have h (w v : ℝ) (hv : 0 < v) (hw : w = 1) :
      k.read (Weights.splitData g w v hv) = atom k := by
    subst w
    cases k <;> norm_num [Channel.read,Weights.splitData,hg,atom]
  exact h _ _ _ hc

theorem singleton_score (k : Channel) :
    (∑ a ∈ allowed [13], score k a) = atom k := by
  rw [allowed_sum,assign_cons,assign_nil,assign_nil,accepted,accepted,odd_false,odd_true]
  rw [ite_eq_left (by decide : numOdd [] % 2 = 0),
    ite_eq_right (by decide : ¬(numOdd [] + 1) % 2 = 0),add_zero]
  apply atom_split (Or.inl rfl : GoodWord [digit 13 false])
  apply no_mark_value
  intro j _ hj
  exact List.count_eq_zero_of_not_mem (by simp [digit];omega)

theorem singleton_contribution (k : Channel) : contribution k [13] = atom k := by
  have hs : Model.slice [13] = (1:ℝ)/64 := by
    norm_num [Model.slice,bottom,Model.dens,Model.band,left,width]
  rw [contribution,singleton_score,hs]
  norm_num [stab]

theorem single_vanish {i : ℕ} (hi : i < 13) : Model.slice [i] = 0 := by
  have hr : (right i:ℝ) ≤ 55 := by exact_mod_cast bin_order hi (by decide : 13 < 14)
  rw [Slice.right_eq,Slice.spanLen] at hr
  rw [Slice.slice_real,Model.dens,Model.band,ite_eq_right]
  simp only [bottom,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact fun h => by linarith [h.2]

theorem inactive_contribution {p : List ℕ} (hp : p ∈ words) (hn : p ≠ [13])
    (hi : ¬Cover.Active p) (k : Channel) : contribution k p = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mem_words.mp hp
  have hz : Model.slice p = 0 := by
    by_cases h : 2 ≤ p.length
    · by_cases hl : bottom p < 64
      · exact Slice.slice_top h (le_of_not_gt fun hu => hi ⟨h,h₁,h₂,h₃,hl,hu⟩)
      exact Slice.slice_off (le_of_not_gt hl)
    have hlen : p.length = 1 := by have := List.length_pos_iff.mpr h₀;omega
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu := h₂ i List.mem_cons_self
    have he : i ≠ 13 := fun e => hn (by rw [e])
    exact single_vanish (by omega)
  rw [contribution,hz,mul_zero,zero_div,mul_zero,zero_div]

theorem active_mem {p : List ℕ} (hp : Cover.Active p) : p ∈ words := by
  refine mem_words.mpr ⟨List.length_pos_iff.mp (by have := hp.1;omega),
    hp.2.1,hp.2.2.1,hp.2.2.2.1⟩

theorem total_contribution (k : Channel) :
    ∑ p ∈ words, contribution k p = Model.mass (atom k) (average k) Cover.cells := by
  have hs : insert [13] Cover.cells.toFinset ⊆ words := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · rw [mem_words]
      simp
    exact active_mem ((Cover.cells_iff _).mp (List.mem_toFinset.mp h))
  have hn : [13] ∉ Cover.cells.toFinset := by
    intro h
    have he := ((Cover.cells_iff _).mp (List.mem_toFinset.mp h)).1
    exact (by decide : ¬2 ≤ ([13]:List ℕ).length) he
  have hz : ∀ p ∈ words, p ∉ insert [13] Cover.cells.toFinset → contribution k p = 0 := by
    intro p hp h
    rw [mem_insert,List.mem_toFinset,Cover.cells_iff,not_or] at h
    exact inactive_contribution hp h.1 h.2 k
  rw [← sum_subset hs hz,sum_insert hn,singleton_contribution,Model.mass,sum_list,
    ← List.sum_toFinset _ Cover.cells_nodup]
  apply congrArg (atom k + ·)
  exact sum_congr rfl fun p hp => active_contribution
    ((Cover.cells_iff _).mp (List.mem_toFinset.mp hp)) k

def scaledWord (X : ℕ) (k : Channel) (p : List ℕ) : ℝ :=
  (∑ a ∈ allowed p, score k a * (4 * Real.log X / X * (shell X a).card)) / (stab p:ℝ)

theorem word_source_limit {p : List ℕ} (hp : p ∈ words) (k : Channel) :
    Tendsto (fun X => scaledWord X k p) atTop (𝓝 (contribution k p)) := by
  let f (a : List ℕ) (X : ℕ) := score k a * (4 * Real.log X / X * (shell X a).card)
  rw [contribution,sum_mul]
  apply Tendsto.div_const
  apply tendsto_finsetSum (f:=f)
  intro a ha
  have h := (mem_allowed.mp ha).1
  have he := (mem_labels.mp h).2
  have hn : a ≠ [] := by
    intro ht
    rw [ht,List.map_nil] at he
    exact (mem_words.mp hp).1 he.symm
  have ht := (distinguished_prime_limit a hn).const_mul (score k a)
  rw [he,rows_length h] at ht
  exact ht

theorem scaled_sum (X : ℕ) (k : Channel) :
    ∑ p ∈ words, scaledWord X k p = 4 * Real.log X / X * raw X k := by
  rw [raw,tower,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [scaledWord,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun a _ => mul_left_comm ..

end ClassSum
open ClassSum

def sourceMass (k : Channel) := Model.mass (atom k) (average k) Cover.cells

@[simp] theorem sourceMass_F : sourceMass .F = Model.goodMass := by
  rw [sourceMass,average_good];rfl

@[simp] theorem sourceMass_B : sourceMass .B = Model.badMass := by
  rw [sourceMass,average_bad];rfl

@[simp] theorem sourceMass_J : sourceMass .J = Model.squareMass := by
  rw [sourceMass,average_square];rfl

/-- One generator per oriented ray. The fixed factor four accounts for
the half annulus and the principal ideal class. The ray index is kept
separate from this unrestricted mass. -/
theorem source_mass_limit (k : Channel) :
    Tendsto (fun X : ℕ => 4 * Real.log X / X * raw X k) atTop (𝓝 (sourceMass k)) := by
  have h := tendsto_finsetSum (f:=fun p X => scaledWord X k p) (a:=contribution k)
    words (fun _ hp => word_source_limit hp k)
  rw [total_contribution] at h
  exact h.congr fun X => scaled_sum X k

theorem source_good_limit :
    Tendsto (fun X : ℕ => 4 * Real.log X / X * raw X .F) atTop (𝓝 Model.goodMass) := by
  rw [← sourceMass_F]; exact source_mass_limit _

theorem source_bad_limit :
    Tendsto (fun X : ℕ => 4 * Real.log X / X * raw X .B) atTop (𝓝 Model.badMass) := by
  rw [← sourceMass_B]; exact source_mass_limit _

theorem source_square_limit :
    Tendsto (fun X : ℕ => 4 * Real.log X / X * raw X .J) atTop (𝓝 Model.squareMass) := by
  rw [← sourceMass_J]; exact source_mass_limit _

theorem source_mass_add : sourceMass .P + sourceMass .N = Model.badMass := by
  apply tendsto_nhds_unique _ source_bad_limit
  apply ((source_mass_limit .P).add (source_mass_limit .N)).congr
  intro X
  rw [raw_add,mul_add]

theorem source_mass_nonneg (k : Channel) : 0 ≤ sourceMass k := by
  apply ge_of_tendsto (source_mass_limit k)
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  refine mul_nonneg (by positivity) ?_
  unfold raw tower
  exact sum_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun _ _ => mul_nonneg (score_nonneg _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Disc35
end
