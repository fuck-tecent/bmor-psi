import Mathlib
import Conjectures.Erdos.P52.Part013
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part015

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {b m q : ℕ}
variable {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q)

set_option maxHeartbeats 4000000 in
lemma Display.recover (u : Link c.idx (m+1) → Bool) (v : Fin (m+1) → Cable q)
    (h : ∀ i j, d.cell i j (u i) (v j)) :
    ∃ a, d.line a = u ∧ d.column a = v := by
  let x (i : c.idx) := u (.inl i)
  let z (j : Fin (m+1)) := u (.inr (.inl j))
  have get (j t) : u (d.query j t) = v j t := (h _ j).2.1 t rfl
  have eql : u = fetch x z := by
    funext i
    rcases i with i | (j|y)
    · rfl
    · rfl
    · exact (h _ 0).1 y rfl
  have tr : d.path x = z := by
    apply (d.unique x z).mp
    intro j
    rw [← eql]
    have r : (fun i => u (d.book.pred j i)) = fun i => v j (.inl i) :=
      funext fun i => get j (.inl i)
    rw [r,(h (.inr (.inl j)) j).2.2.2]
    exact (get j answer).symm
  have val : x ∈ Set.range c.val := by
    apply (d.valid x).mp
    rw [tr,← eql]
    exact (get 0 cert).trans (h (.inr (.inl 0)) 0).2.2.1
  obtain ⟨a,ha⟩ := val
  have r : d.line a = u := by rw [Display.line,ha,tr,← eql]
  refine ⟨a,r,funext fun j => funext fun t => ?_⟩
  rw [Display.column,Function.comp_apply,r,get]

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {m : ℕ}

set_option maxHeartbeats 4000000 in
lemma tile_area (t r d l : Plane) (h : t+r+d+l = 0) :
    area [t,r,d,l] = wedge t r + wedge t d + wedge r d := by
  have h' : [t,r,d].sum + [l].sum = 0 := by simpa [← add_assoc] using h
  change area ([t,r,d]++[l]) = _
  rw [area_append_closed _ _ h']
  simp [area,wedge]
  ring

def lineArea {a : ℕ} (f : Fin a → Plane) := area (List.ofFn f)
def flux {a : ℕ} (f : Fin a → Plane) := (List.ofFn f).sum

set_option maxHeartbeats 4000000 in
lemma row_formula (t r d l : Fin (m+1) → Plane)
    (close : ∀ i, t i+r i+d i+l i = 0)
    (edge : ∀ i : Fin m, l i.succ = -r i.castSucc)
    (endpt : r (Fin.last m) = 0) :
    flux t + flux d + l 0 = 0 ∧
    ∑ i, area [t i,r i,d i,l i] = lineArea t - lineArea d + wedge (flux t) (flux d) := by
  induction m with
  | zero =>
    have end0 : r 0 = 0 := endpt
    constructor
    · simpa [flux,List.ofFn_succ,end0] using close 0
    rw [Fin.sum_univ_one,tile_area _ _ _ _ (close 0),end0]
    simp [lineArea,flux,List.ofFn_succ,area,wedge]
  | succ m ih =>
    obtain ⟨bal,ar⟩ := ih (t ∘ Fin.succ) (r ∘ Fin.succ) (d ∘ Fin.succ) (l ∘ Fin.succ)
      (fun a => close _) (fun a => edge a.succ) endpt
    rw [Function.comp_apply,edge,Fin.castSucc_zero,← sub_eq_add_neg,sub_eq_zero] at bal
    have tail (g : Fin (m+1+1) → Plane) :
        flux g = g 0 + flux (g ∘ Fin.succ) := by
      rw [flux,List.ofFn_succ,List.sum_cons]
      rfl
    have top (g : Fin (m+1+1) → Plane) :
        lineArea g = lineArea (g ∘ Fin.succ) + wedge (g 0) (flux (g ∘ Fin.succ)) := by
      rw [lineArea,List.ofFn_succ,area_cons]
      rfl
    constructor
    · rw [tail,tail d,← close 0,← bal]
      abel
    simp only [Function.comp_apply] at ar
    rw [Fin.sum_univ_succ,tile_area _ _ _ _ (close 0),ar,top,top d,tail,tail d,← bal]
    simp only [wedge_add,add_wedge]
    rw [wedge_flip (flux (d ∘ Fin.succ)) (d 0)]
    abel

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

variable {n m b : ℕ}
abbrev Point (n m : ℕ) := Fin (n+1) × Fin (m+1)

def across : Dart (Point n m) → Dart (Point n m)
  | ((i,j),p) => match p with
    | 0 => Fin.cases ((0,j),0) (fun a => ((a.castSucc,j),2)) i
    | 2 => Fin.lastCases ((Fin.last n,j),2) (fun a => ((a.succ,j),0)) i
    | 1 => Fin.lastCases ((i,Fin.last m),1) (fun a => ((i,a.succ),3)) j
    | 3 => Fin.cases ((i,0),3) (fun a => ((i,a.castSucc),1)) j

@[simp] lemma north0 (j : Fin (m+1)) :
    across (n:=n) ((0,j),0) = ((0,j),0) := by simp [across]
@[simp] lemma north (i : Fin n) (j : Fin (m+1)) :
    across ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [across]
@[simp] lemma south0 (j : Fin (m+1)) :
    across ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [across]
@[simp] lemma south (i : Fin n) (j : Fin (m+1)) :
    across ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [across]
@[simp] lemma west0 (i : Fin (n+1)) :
    across (m:=m) ((i,0),3) = ((i,0),3) := by simp [across]
@[simp] lemma west (i : Fin (n+1)) (j : Fin m) :
    across ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [across]
@[simp] lemma east0 (i : Fin (n+1)) :
    across ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [across]
@[simp] lemma east (i : Fin (n+1)) (j : Fin m) :
    across ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [across]

def network (n m : ℕ) : Map (Point n m) where
  flip := across
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp

@[simp] lemma network_flip : (network n m).flip = across := rfl

set_option maxHeartbeats 4000000 in
lemma from_corner (i : Fin (n+1)) (j : Fin (m+1)) :
    (network n m).Reach (0,0) (i,j) := by
  induction j using Fin.induction with
  | zero =>
    induction i using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ a prev => exact prev.trans (Map.Adj.reach ⟨2,by simp⟩)
  | succ a prev => exact prev.trans (Map.Adj.reach ⟨1,by simp⟩)

set_option maxHeartbeats 4000000 in
lemma network_conn : (network n m).Preconn := fun v w =>
  (from_corner v.1 v.2).symm.trans (from_corner w.1 w.2)

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {n m b : ℕ}

def topPoint (h : b ≤ m+1) (i : Fin b) : Point n m := (0,Fin.castLE h i)
def rim (h : b ≤ m+1) : List (Dart (Point n m)) := List.ofFn fun i => (topPoint h i,0)

set_option maxHeartbeats 4000000 in
lemma rim_out (h : b ≤ m+1) (v : Point n m) {p : Port} (ne : p ≠ 0) :
    (v,p) ∉ rim h := by
  intro a
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp a
  exact ne (congrArg Prod.snd hi.symm)

set_option maxHeartbeats 4000000 in
lemma no_flux {h : b ≤ m+1} {u : Dart (Point n m) → Plane}
    (g : (network n m).Flow (rim h) u) (d) (off : d ∉ rim h) (free : across d = d) :
    u d = 0 := by
  have k := g.neg d off
  rw [network_flip,free] at k
  exact Prod.ext (neg_eq_self.mp (congrArg Prod.fst k.symm))
    (neg_eq_self.mp (congrArg Prod.snd k.symm))

set_option maxHeartbeats 4000000 in
lemma opposite {a : ℕ} (u : Fin a → Plane) :
    lineArea (fun i => -u i) = lineArea u := by
  have negSum (l : List Plane) : (l.map Neg.neg).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,add_comm]
  have neg (l : List Plane) : area (l.map Neg.neg) = area l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,area_cons,area_cons,ih,negSum]
      simp [wedge]
  rw [lineArea,lineArea,← neg (List.ofFn u),List.map_ofFn]
  rfl

set_option maxHeartbeats 4000000 in
lemma trim_top {a : ℕ} (f : Fin a → Plane) (h : b ≤ a) (z : ∀ i, b ≤ i.val → f i = 0) :
    lineArea f = lineArea (fun i => f (Fin.castLE h i)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have empty (j : ℕ) : area (List.replicate j (0 : Plane)) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,area_cons,ih]; simp [wedge]
  have tail : List.ofFn (fun i => f (Fin.natAdd b i)) = List.replicate r 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp,?_⟩
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact z _ (Nat.le_add_right ..)
  unfold lineArea
  rw [List.ofFn_add,tail,area_append,empty]
  simp [wedge]

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {n m b : ℕ} {h : b ≤ m+1}

def layer (u : Dart (Point n m) → Plane) (i : Fin (n+1)) (p : Port) :=
  lineArea (fun j => u ((i,j),p))

set_option maxHeartbeats 4000000 in
lemma total_row {u : Dart (Point n m) → Plane} (g : (network n m).Flow (rim h) u)
    (i : Fin (n+1)) :
    ∑ j, vertexArea u (i,j) = layer u i 0 - layer u i 2 := by
  have left := no_flux g ((i,0),3) (rim_out h _ (by decide)) (by simp)
  have last := no_flux g ((i,Fin.last m),1) (rim_out h _ (by decide)) (by simp)
  obtain ⟨bal,ar⟩ := row_formula
    (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
    (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
    (fun j => by simpa [Fin.sum_univ_four] using g.sum (i,j))
    (fun j => by simpa using g.neg ((i,j.castSucc),1) (rim_out h _ (by decide))) last
  rw [left,add_zero] at bal
  have cross {x y : Plane} (a : x+y=0) : wedge x y = 0 := by
    rw [eq_neg_of_add_eq_zero_left a]
    simp [wedge,mul_comm]
  rw [cross bal,add_zero] at ar
  exact ar

set_option maxHeartbeats 4000000 in
lemma disk_array (h : b ≤ m+1) : (network n m).Disk (rim h) := by
  intro u g
  have pair (i : Fin n) : layer u i.succ 0 = layer u i.castSucc 2 := by
    unfold layer
    rw [← opposite (fun j => u ((i.castSucc,j),2))]
    apply congrArg lineArea
    exact funext fun j => by simpa using g.neg ((i.castSucc,j),2) (rim_out h _ (by decide))
  have out : layer u (Fin.last n) 2 = 0 := by
    unfold layer
    rw [trim_top _ (Nat.zero_le _) (fun j _ => no_flux g _ (rim_out h _ (by decide)) (by simp))]
    simp [lineArea,area]
  rw [totalArea_eq,Fintype.sum_prod_type]
  simp_rw [total_row g]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => layer u i 2),out,add_zero]
  simp_rw [pair]
  rw [add_sub_cancel_right,rim,List.map_ofFn]
  apply trim_top (fun j => u ((0,j),0)) h
  intro j hj
  apply no_flux g _ _ (by simp)
  intro a
  obtain ⟨i,e⟩ := List.mem_ofFn.mp a
  have ei : Fin.castLE h i = j := congrArg (fun z => z.1.2) e
  subst j
  exact Nat.not_lt_of_ge hj i.isLt

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

variable {n m b : ℕ}
def terminal (b : ℕ) (x : Point n m) : Option (Fin b) :=
  if p : x.1 = 0 ∧ x.2.val < b then some ⟨x.2,p.2⟩ else none

set_option maxHeartbeats 4000000 in
lemma terminal_at (h : b ≤ m+1) (v : Point n m) (i : Fin b) :
    terminal b v = some i ↔ v = topPoint h i := by
  unfold terminal
  constructor
  · split
    · rename_i a
      intro e
      cases Option.some.inj e
      exact Prod.ext a.1 rfl
    simp
  rintro rfl
  simp [topPoint]

set_option maxHeartbeats 4000000 in
lemma boundary_panel (h : b ≤ m+1) : (network n m).Panel (terminal b) where
  preconn := network_conn
  each i := ⟨topPoint h i,(terminal_at h _ i).mpr rfl,fun v e => (terminal_at h v i).mp e⟩
  stub := by
    rintro ⟨i,j⟩ e
    by_cases k : i = 0
    · subst i
      simp
    simp [terminal,k] at e
  disk_of r hr := by
    have : r = topPoint h := funext fun i => (terminal_at h _ _).mp (hr i)
    subst r
    exact disk_array h

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof

structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ

instance instP52LocalRulefinite : (fun {α : Sort _} (_ : α) => α) (@LocalRule.finite) := @LocalRule.finite

variable {V I : Type} {r : V → LocalRule} {w w' : ℕ}

namespace LocalRule

structure Small (u : LocalRule) (w : ℕ) : Prop where
  card : Nat.card u.state ≤ 2^w
  fst : ∀ x p, (u.msg x p).1 < 2^w
  snd : ∀ x p, (u.msg x p).2 < 2^w
  wt : ∀ x, |u.wt x| ≤ 1

set_option maxHeartbeats 4000000 in
theorem Small.mono {u : LocalRule} (h : u.Small w) (e : w ≤ w') : u.Small w' := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) e
  exact ⟨h.card.trans a,fun x i => (h.fst x i).trans_le a,fun x i => (h.snd x i).trans_le a,h.wt⟩

def messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) :=
  (r d.1).msg (s d.1) d.2

set_option maxHeartbeats 4000000 in
theorem card_states [Finite V] (h : ∀ v, (r v).Small w) :
    Nat.card (∀ v, (r v).state) ≤ 2^(w * Nat.card V) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_pi,pow_mul]
  calc
    _ ≤ ∏ _ : V, (2:ℕ)^w := Finset.prod_le_prod fun v _ => (h v).card
    _ = _ := by simp [Nat.card_eq_fintype_card]

set_option maxHeartbeats 4000000 in
theorem abs_prod_wt [Fintype V] (h : ∀ v, (r v).Small w) (s : ∀ v, (r v).state) :
    |∏ v, (r v).wt (s v)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun v _ => (h v).wt _)

end LocalRule

namespace Map

variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)

structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip : ∀ d, d ∉ Set.range leg → m (G.flip d) = (m d).swap
  leg : ∀ i, m (leg i) = x i

def partition : ℤ := ∑ᶠ s : ∀ v, (r v).state,
  if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v) else 0

set_option maxHeartbeats 4000000 in
theorem partition_eq [Fintype V] [Fintype (∀ v, (r v).state)] :
    G.partition r leg x = ∑ s : ∀ v, (r v).state,
      if G.Matched leg x (LocalRule.messages r s) then ∏ v, (r v).wt (s v) else 0 := by
  simp only [partition,finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype]

set_option maxHeartbeats 4000000 in
theorem abs_partition_le [Finite V] (h : ∀ v, (r v).Small w) :
    |G.partition r leg x| ≤ 2^(w * Nat.card V) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  rw [partition_eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) ?_
  · intro s _
    split
    · exact LocalRule.abs_prod_wt h s
    simp
  rw [Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_eq_nat_card]
  exact_mod_cast LocalRule.card_states h

end Map

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
instance instP52Slabfinite : (fun {α : Sort _} (_ : α) => α) (@Slab.finite) := @Slab.finite

namespace Slab
variable {b : ℕ} (s : Slab b)
structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small : ∀ v, (s.rule v).Small w

set_option maxHeartbeats 4000000 in
lemma Small.mono {n w a k : ℕ} {s : Slab b} (h : s.Small n w) (i : n ≤ a) (j : w ≤ k) :
    s.Small a k := ⟨h.size.trans i,fun v => (h.small v).mono j⟩

def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i) then
      ∏ᶠ v, (s.rule v).wt (u v) else 0
end Slab

structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1

variable {D : Type}
def Kit.weight {b : ℕ} (L : Kit b D) (m : Multiset L.R) := (m.map L.wt).prod

structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D

def CostGate.Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d
def CostGate.exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) := j + cost C.τ
def CostGate.coeff (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℝ :=
  if C.Accept j cost then (2:ℝ)^C.exponent j cost else 0

variable {I : Type} [Fintype I] {b : I → ℕ}
def bundleValue (U : ∀ i, Kit (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (U i).Cfg (x i),
    let cost := ∑ i, (U i).cost (c i).rows
    if C.Accept j cost then
      (2:ℝ)^C.exponent j cost * ((∏ i, (U i).weight (c i).rows : ℤ) : ℝ)
    else 0

namespace Grammar
structure Well {b : ℕ} (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat : ∀ r, U.heat r ≤ K
  charge : ∀ r d, |U.charge r d| ≤ Z
  records : ∀ h, Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)

set_option maxHeartbeats 4000000 in
lemma Well.card {b K w Z n : ℕ} {U : Kit b D} (h : Well U K w Z n) :
    Nat.card U.R ≤ 2^((K+1)*w) :=
  (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    (fun _ _ e => congrArg Subtype.val e)).trans (h.records K)
end Grammar

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Display

open CircuitBook
variable {α : Type} {n m q b : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q) (r : Fin (n+1) ≃ Link c.idx (m+1))

abbrev Tile (p : Point n m) :=
  {z : Bool × Cable q // d.cell (r p.1) p.2 z.1 z.2}

def code {β : Type} [Finite β] (z : β) : ℕ := Finite.equivFin β z

set_option maxHeartbeats 4000000 in
lemma code_injective {β : Type} [Finite β] : Function.Injective (code (β:=β)) :=
  Fin.val_injective.comp (Finite.equivFin β).injective

def paint {p : Point n m} (v : d.Tile r p) (t : Port) :=
  if t = 1 ∨ t = 3 then code v.val.1 else code v.val.2

def table (p : Point n m) : LocalRule where
  state := d.Tile r p
  msg v t := (d.paint r v t,d.paint r v t)
  wt v := if p = (0,0) then price v.val.2 else 1

set_option maxHeartbeats 4000000 in
lemma table_small (p : Point n m) : (d.table r p).Small (q+6) := by
  have room : Nat.card (Bool × Cable q) = 2^(q+6) := by
    rw [Nat.card_prod,cables,show Nat.card Bool = 2 by simp,
      show q+6 = (q+5)+1 by rfl,pow_succ 2 (q+5),mul_comm]
  have bound (v : d.Tile r p) (t) : d.paint r v t < 2^(q+6) := by
    unfold paint
    split
    · apply (Finite.equivFin Bool v.val.1).isLt.trans_le
      rw [Nat.card_eq_fintype_card,Fintype.card_bool]
      exact Nat.le_self_pow (by omega) 2
    apply (Finite.equivFin (Cable q) v.val.2).isLt.trans_le
    rw [cables]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans room.le,
    bound,bound,?_⟩
  intro v
  change |if p = (0,0) then price v.val.2 else (1:ℤ)| ≤ 1
  split
  · exact price_bound _
  decide

def slab (h : b ≤ m+1) : Slab b where
  V := Point n m
  G := network n m
  terminal := terminal b
  panel := boundary_panel h
  rule := d.table r
  bit _ z := z.val.2 portBit

set_option maxHeartbeats 4000000 in
lemma small (h : b ≤ m+1) : (d.slab r h).Small ((n+1)*(m+1)) (q+6) := by
  refine ⟨?_,d.table_small r⟩
  change Nat.card (Point n m) ≤ _
  rw [Point,Nat.card_prod,Nat.card_fin,Nat.card_fin]

end SumProductProof.First.Display

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Display

open CircuitBook
variable {α : Type} {n m q b : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q) (r : Fin (n+1) ≃ Link c.idx (m+1))

abbrev Fill := ∀ v, d.Tile r v

def runs (a : α) : d.Fill r :=
  fun p => ⟨(d.line a (r p.1),d.column a p.2),d.valid_cell a _ _⟩

def joined (f : d.Fill r) : Prop :=
  (network n m).Match (LocalRule.messages (d.table r) f)

set_option maxHeartbeats 4000000 in
lemma inject : Function.Injective (d.runs r) := by
  intro a a' e
  apply d.line_inj
  funext i
  obtain ⟨k,rfl⟩ := r.surjective i
  exact congrArg (fun z => z.val.1) (congrFun e (k,0))

set_option maxHeartbeats 4000000 in
lemma runs_join (a : α) : d.joined r (d.runs r a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [network_flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk,north0,north] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk,east0,east] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk,south0,south] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk,west0,west] <;> rfl

set_option maxHeartbeats 4000000 in
lemma unique_run (f : d.Fill r) (h : d.joined r f) : f ∈ Set.range (d.runs r) := by
  let u (i) := (f (r.symm i,0)).val.1
  let v (j) := (f (0,j)).val.2
  have horiz (i j) : (f (i,j)).val.1 = u (r i) := by
    induction j using Fin.induction with
    | zero => exact congrArg (fun k => (f (k,0)).val.1) (r.symm_apply_apply i).symm
    | succ j ih =>
      have step := h ((i,j.castSucc),1)
      rw [network_flip,east] at step
      exact (code_injective (congrArg Prod.fst step)).trans ih
  have vert (i j) : (f (i,j)).val.2 = v j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have step := h ((i.castSucc,j),2)
      rw [network_flip,south] at step
      exact (code_injective (congrArg Prod.fst step)).trans ih
  have each (i j) : d.cell i j (u i) (v j) := by
    obtain ⟨i,rfl⟩ := r.surjective i
    rw [← horiz i j,← vert i j]
    exact (f (i,j)).property
  obtain ⟨a,ha,hb⟩ := d.recover u v each
  refine ⟨a,funext fun (i,j) => Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (congrFun ha _).trans (horiz i j).symm
  · exact (congrFun hb _).trans (vert i j).symm

end SumProductProof.First.Display

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {n : ℕ} {z : I → σ → ℤ}

set_option maxHeartbeats 4000000 in
lemma sum_on_support {M : Type*} [AddCommMonoid M] [Finite α] [Finite β]
    {f : α → M} {g : β → M} (e : α → β) (inj : Function.Injective e)
    (agree : ∀ a, g (e a) = f a) (cover : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  symm
  exact Fintype.sum_of_injective e inj f g
    (fun b h => Classical.byContradiction fun nz => h (cover b nz)) (fun a => (agree a).symm)

set_option maxHeartbeats 4000000 in
lemma Low.prod (t : Finset I) (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card*(k+3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const 1
  | @insert i t he ih =>
    simp only [Finset.prod_insert he,Finset.card_insert_of_notMem he]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))).mono (by omega)

set_option maxHeartbeats 4000000 in
lemma Low.sum (t : Finset I) (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card*(k+2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i t he ih =>
    simp only [Finset.sum_insert he,Finset.card_insert_of_notMem he]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).mono (by omega)

set_option maxHeartbeats 4000000 in
lemma Digits.sum (t : Finset I) (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (b : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card*((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) :=
  of_low ((Low.sum t (fun i hi => (h i hi).low _)).mono (by exact le_of_eq (by ring))) b

set_option maxHeartbeats 4000000 in
lemma Digits.prod (t : Finset I) (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (b : ∀ s, (∏ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card*((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) :=
  of_low ((Low.prod t (fun i hi => (h i hi).low _)).mono (by exact le_of_eq (by ring))) b

set_option maxHeartbeats 4000000 in
lemma Digits.prod_sign (t : Finset I) (h : ∀ i ∈ t, Digits w S k (z i))
    (b : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card*(2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  refine prod t h 0 ?_
  clear h
  intro s
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t he ih =>
    rw [Finset.prod_insert he,Int.natAbs_mul]
    exact Nat.mul_le_mul (b i (by simp) s) (ih (fun j hj => b j (by simp [hj])))

set_option maxHeartbeats 4000000 in
lemma Digits.eq {x y : σ → ℤ} (a : Digits w S k x) (b : Digits w S l y) (n : ℕ)
    (h : ∀ s, (x s).natAbs ≤ 2^n) (g : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  have r : (Codec.signed n).Easy w S k (fun s => ⟨x s,h s⟩) := Codec.easy_signed_iff.mpr a
  have t : (Codec.signed n).Easy w S l (fun s => ⟨y s,g s⟩) := Codec.easy_signed_iff.mpr b
  simpa only [Codec.len_signed,Subtype.mk.injEq] using r.eq t

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Display

open CircuitBook
variable {α : Type} {n m q b : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q) (r : Fin (n+1) ≃ Link c.idx (m+1))

set_option maxHeartbeats 4000000 in
lemma output_test (h : b ≤ m+1) (x : Fin b → Bool) (a : α) :
    (∀ v i, (d.slab r h).terminal v = some i →
      (d.slab r h).bit v (d.runs r a v) = x i) ↔ lab a = x := by
  constructor
  · intro e
    funext i
    exact (d.column_bit h a i).symm.trans (e (topPoint h i) i ((terminal_at h _ _).mpr rfl))
  · rintro rfl v i hv
    have : v = topPoint h i := (terminal_at h _ _).mp hv
    subst v
    exact d.column_bit h a i

set_option maxHeartbeats 4000000 in
lemma at_corner (h : b ≤ m+1) (a : α) (hu : ∀ a, |wt a| ≤ 1) :
    ∏ᶠ v, ((d.slab r h).rule v).wt (d.runs r a v) = wt a := by
  change ∏ᶠ v : Point n m, (if v = (0,0) then price (d.column a v.2) else 1) = wt a
  rw [finprod_eq_prod_of_fintype,Fintype.prod_ite_eq', d.column_price hu]

set_option maxHeartbeats 4000000 in
lemma eval (h : b ≤ m+1) (hu : ∀ a, |wt a| ≤ 1) (x : Fin b → Bool) :
    (d.slab r h).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  let := c.finite_dom
  rw [Slab.value]
  apply sum_on_support _ (d.inject r)
  · intro a
    have con : (d.slab r h).G.Match (LocalRule.messages (d.slab r h).rule (d.runs r a)) :=
      d.runs_join r a
    exact if_congr ((and_iff_right con).trans (d.output_test r h x a))
      (d.at_corner r h a hu) rfl
  · intro f nz
    split at nz
    · rename_i hp
      exact d.unique_run r f hp.1
    exact (nz rfl).elim

end SumProductProof.First.Display

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {k w l j b M : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}

set_option maxHeartbeats 4000000 in
lemma circuit_panel (good : c.Fast w k) (expose : (Codec.word _).Easy w c.src l lab)
    (pay : Digits w c.src j wt) (unit : ∀ a, |wt a| ≤ 1)
    (cost : k + (b*l + 2*j) ≤ M) (term : b ≤ M) :
    ∃ s : Slab b, s.Small ((k+M+3)*(M+1)) (max 4 w + 6) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  obtain ⟨d⟩ := display good expose pay (cost.trans (Nat.le_succ M)) le_rfl
  have card : Nat.card (Link c.idx (M+1)) = c.len+M+2+1 := by
    unfold Link
    rw [Nat.card_sum,Nat.card_sum,Nat.card_fin,show Nat.card Bool = 2 by simp]
    unfold Codec.len
    omega
  let r := ((Finite.equivFin (Link c.idx (M+1))).trans (finCongr card)).symm
  have e := term.trans (Nat.le_succ M)
  refine ⟨d.slab r e,(d.small r e).mono (Nat.mul_le_mul_right _ ?_) le_rfl,d.eval r e unit⟩
  have := good.len_le
  omega

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Scale

variable (s : Scale)

abbrev headLen := s.headerCodec.len
abbrev ports := s.headLen + s.L*s.n
abbrev socket (a : Fin s.L) (j : Fin s.n) : Fin s.ports :=
  Fin.natAdd s.headLen (finProdFinEquiv (a,j))
def slotH (i : Fin s.headLen) : Fin s.ports := i.castAdd _
def stamp (u : s.Header) (i : Fin s.headLen) :=
  s.headerCodec.val u ((Finite.equivFin _).symm i)

def around (u : s.Invoc) : Fin s.ports → Bool :=
  Fin.addCases (s.stamp u.1) (fun t => Function.uncurry u.2 (finProdFinEquiv.symm t))

@[simp] lemma at_head (u : s.Invoc) (i) : s.around u (s.slotH i) = s.stamp u.1 i := by
  simp [around,slotH]

@[simp] lemma at_socket (u : s.Invoc) (a j) : s.around u (s.socket a j) = u.2 a j := by
  rw [socket,around,Fin.addCases_right,Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 4000000 in
lemma split_ports (i : Fin s.ports) :
    (∃ k, i = s.slotH k) ∨ (∃ a j, i = s.socket a j) := by
  refine Fin.addCases (fun k => .inl ⟨k,rfl⟩) (fun t => .inr ?_) i
  obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  exact ⟨a,j,rfl⟩

set_option maxHeartbeats 4000000 in
lemma around_inj : Function.Injective s.around := by
  intro u v e
  refine Prod.ext (s.headerCodec.inj (funext fun i => ?_)) (funext fun a => funext fun j => ?_)
  · obtain ⟨j,rfl⟩ := (Finite.equivFin s.headerCodec.idx).symm.surjective i
    exact (s.at_head u j).symm.trans ((congrFun e (s.slotH j)).trans (s.at_head v j))
  simpa only [at_socket] using congrFun e (s.socket a j)

set_option maxHeartbeats 4000000 in
lemma around_easy {w k : ℕ} :
    (Codec.word _).Easy w s.invocCodec.src k s.around := by
  have whole : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro i
  change Bit _ _ _ (fun u => s.around u i)
  rcases s.split_ports i with ⟨k,rfl⟩|⟨a,j,rfl⟩
  · simp_rw [at_head]
    exact whole.fst _
  simp_rw [at_socket]
  exact whole.snd.apply a j

end SumProductProof.Scale

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

abbrev z₁ := peak + 20000
abbrev p₁ : ℕ := 10^32
abbrev k₁ : ℕ := 10^31

variable {s : Scale}
set_option maxHeartbeats 4000000 in
lemma port_pos (s : Scale) : 0 < s.ports :=
  (Nat.mul_pos s.L_pos (s.B_pos peak)).trans_le (Nat.le_add_left ..)

set_option maxHeartbeats 4000000 in
lemma port_bound (s : Scale) [s.Ample] : s.ports ≤ s.B z₁ := by
  have h : s.headLen ≤ s.B 10006 := s.header_len.trans (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  apply Scale.Bpay (Scale.Bsum h (Scale.Bprod (s:=s) (i:=10000) (j:=peak) le_rfl le_rfl))
  decide

def Handles (A : Slab s.ports) (F : Host s) := ∀ u, A.value (s.around u) = F.run u

set_option maxHeartbeats 4000000 in
lemma panel_of_host [s.Ample] {F : Host s} (h : F.Fast) :
    ∃ A : Slab s.ports, A.Small (s.B p₁) (s.B 100) ∧ Handles A F := by
  have e := (port_bound s).trans (s.B_mono (show z₁ ≤ k₁ by decide))
  obtain ⟨A,small,val⟩ := circuit_panel (s.fast_invocCodec (w:=0)) (s.around_easy (k:=0))
    h.digits (fun a => h.bound ..) (by rw [mul_zero,zero_add]; (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide)) e
  refine ⟨A,small.mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | apply SumProductProof.Scale.Bsum | apply SumProductProof.Scale.Bprod | apply SumProductProof.Scale.Bpow | exact (SumProductProof.Scale.T_lt s).le | exact SumProductProof.Scale.base_size s (by decide)); done | decide)) (s.base_size (by decide) |>.trans (s.B_mono (by decide))),?_⟩
  intro u
  rw [val,finsum_eq_sum_of_fintype]
  simp [s.around_inj.eq_iff]

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Scale

variable (s : Scale)

abbrev Setting := s.Pin × s.Wiring
def zeroID : s.pid := fun _ => false
def atNode (x : s.Input) (a : s.Setting) (p : s.pid) : s.Invoc := ((p,x p,a.1),a.2.val p)
def words (x : s.Input) (a : s.Setting) (p : s.pid) := s.around (s.atNode x a p)

set_option maxHeartbeats 4000000 in
lemma inject_words (x : s.Input) : Function.Injective (s.words x) := by
  intro a b eq
  have each (p : s.pid) : s.atNode x a p = s.atNode x b p := s.around_inj (congrFun eq p)
  exact Prod.ext (congrArg (fun u => u.1.2.2) (each s.zeroID))
    (Subtype.ext (funext fun p => congrArg Prod.snd (each p)))

def power (a : s.Setting) : ℤ := -(a.1.val : ℤ)
set_option maxHeartbeats 4000000 in
lemma power_nonpos (a : s.Setting) : s.power a ≤ 0 := by simp [power]

open First
set_option maxHeartbeats 4000000 in
lemma all_ports [s.Ample] : ∑ _ : s.pid, s.ports ≤ s.N * s.B z₁ := by
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,pid_card]
  exact Nat.mul_le_mul_left _ (port_bound s)

set_option maxHeartbeats 4000000 in
lemma settings [s.Ample] (x : s.Input) : Fintype.card s.Setting ≤ 2^(s.N*s.B z₁) := by
  apply (Fintype.card_le_of_injective _ (s.inject_words x)).trans
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pid_card,← pow_mul,
    mul_comm]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (port_bound s))

set_option maxHeartbeats 4000000 in
lemma evaluate_settings {A : Slab s.ports} {F : Host s} (matchF : Handles A F) (x : s.Input) :
    F.val x = ∑ a : s.Setting, (2:ℝ)^(s.power a) *
      ((∏ p, A.value (s.words x a p) : ℤ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold Handles at matchF
  simp only [Host.val,Host.pinCounts,finsum_eq_sum_of_fintype,Int.cast_sum,Finset.mul_sum,
    words,matchF]
  rfl

end SumProductProof.Scale

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

abbrev capacity (s : Scale) := s.N * s.B (peak + 30000)

structure Library (s : Scale) where
  D : Type
  [finite : Finite D]
  L : Kit s.ports D
  C : CostGate D
instance instP52Libraryfinite : (fun {α : Sort _} (_ : α) => α) (@Library.finite) := @Library.finite

namespace Library
variable {s : Scale} (B : Library s)

abbrev Row := s.Header × B.L.R
abbrev head (x : s.Input) (a : s.Setting) (p : s.pid) : s.Header := (p,x p,a.1)
def first (r : B.L.R) := B.L.terminal r = some ⟨0,B.L.pos⟩
def identity (r : B.Row) : s.pid × Bool := (r.1.1,r.1.2.1)
def anchor (r : B.Row) := B.first r.2 ∧ r.1.1 = s.zeroID
def adjust (i : s.Pin) (d : B.D) := B.C.slope d * (-(i.val : ℤ)) - B.C.limit d
def delta (r : B.Row) := B.L.charge r.2 + if B.anchor r then B.adjust r.1.2.2 else 0
def power (r : B.Row) := B.L.charge r.2 B.C.τ + if B.anchor r then -(r.1.2.2.val : ℤ) else 0

def roots (m : Multiset B.Row) := m.filter fun r => B.first r.2
def marked (m : Multiset B.Row) := (B.roots m).map B.identity
def markAll (x : s.Input) := Multiset.tab fun p => (p,x p)
def aggregate (m : Multiset B.Row) := (m.map B.delta).sum
def exponent (m : Multiset B.Row) := (m.map B.power).sum
def term (m : Multiset B.Row) : ℝ := (2:ℝ)^B.exponent m * (m.map (fun r => B.L.wt r.2)).prod

structure Checks (x : s.Input) (m : Multiset B.Row) : Prop where
  marks : B.marked m = markAll x
  gate : ∀ d, B.aggregate m d ≤ 0
  cap : m.card ≤ capacity s
  lo : -(s.D : ℤ) ≤ B.exponent m
  hi : B.exponent m ≤ 0

abbrev Job (x : s.Input) := Σ a : s.Setting, ∀ p, B.L.Cfg (s.words x a p)
variable {x : s.Input}

def rows (t : B.Job x) := ∑ p, (t.2 p).rows.map (Prod.mk (head x t.1 p))
def price (t : B.Job x) := ∑ p, B.L.cost (t.2 p).rows
def accepted (t : B.Job x) := B.C.Accept (s.power t.1) (B.price t)
def packed (t : B.Job x) := B.C.exponent (s.power t.1) (B.price t)

def Feasible := ∀ x (t : B.Job x), B.accepted t →
  (∑ p, (t.2 p).rows.card) ≤ capacity s ∧ -(s.D : ℤ) ≤ B.packed t ∧ B.packed t ≤ 0

end Library

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Scale

variable (s : Scale)

set_option maxHeartbeats 4000000 in
lemma neighbor_induct {P : s.pid → Prop} (p : s.pid) (hp : P p)
    (step : ∀ t d, P t → P (s.neighbor t d)) : ∀ q, P q := by
  intro q
  let mix (a : Finset (Fin s.L)) : s.pid := fun j => if j ∈ a then q j else p j
  have build (a) : P (mix a) := by
    induction a using Finset.induction_on with
    | empty => simpa [mix] using hp
    | insert i a ni ih =>
      by_cases e : p i = q i
      · have h : mix (insert i a) = mix a := by
          funext j
          by_cases z : j = i <;> simp [mix,z,e]
        exact h.symm ▸ ih
      have h : mix (insert i a) = s.neighbor (mix a) i := by
        funext j
        by_cases z : j = i
        · subst j
          have r : q i = !(p i) := by cases u : p i <;> cases v : q i <;> simp_all
          simp [mix,neighbor,r,ni]
        simp [mix,neighbor,z]
      rw [h]
      exact step _ _ ih
  simpa [mix] using build Finset.univ

set_option maxHeartbeats 4000000 in
lemma easy_neighbor {σ : Type} {w k : ℕ} {D : Signals σ} {p : σ → s.pid}
    (a : s.pidCodec.Easy w D k p) (i : Fin s.L) :
    s.pidCodec.Easy w D (k+1) (fun t => s.neighbor (p t) i) := by
  intro j
  change Fin s.L at j
  change Bit _ _ _ (fun t => if j = i then !(p t i) else p t j)
  split
  · exact (a i).not
  · exact (a j).mono (Nat.le_succ _)

end SumProductProof.Scale

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

def Reads (r : B.Row) :=
  ∀ i, B.L.terminal r.2 = some (s.slotH i) → B.L.bit r.2 = s.stamp r.1 i

def wire (v : Dart B.L.R) (a : Fin s.L) (j : Fin s.n) :=
  v.2 = 0 ∧ B.L.terminal v.1 = some (s.socket a j)

def joinable (v w : Dart B.L.R) :=
  B.L.sock w.1 w.2 = (B.L.sock v.1 v.2).swap

def inner (v w : Dart B.L.R) := B.joinable v w ∧ ¬ ∃ a j, B.wire v a j

def outer (v w : Dart B.L.R) (a : Fin s.L) :=
  B.joinable v v ∧ B.L.bit v.1 = B.L.bit w.1 ∧ ∃ j, B.wire v a j ∧ B.wire w a j.rev

abbrev strip (d : Dart B.Row) : Dart B.L.R := (d.1.2,d.2)
def Link (d e : Dart B.Row) :=
  (B.inner (B.strip d) (B.strip e) ∧ e.1.1 = d.1.1) ∨
    ∃ a, B.outer (B.strip d) (B.strip e) a ∧
      e.1.1.1 = s.neighbor d.1.1.1 a ∧ e.1.1.2.2 = d.1.1.2.2

def check (e : Env B.Row) :=
  B.Reads e.self ∧ ∀ i, B.Link (e.self,i) (e.nbr i)

def Layout {V : Type} (G : Map V) (f : V → B.Row) :=
  ∀ v, B.check (G.env f v)

set_option maxHeartbeats 4000000 in
lemma socket_inj {i k : Fin s.L} {j l : Fin s.n} (e : s.socket i j = s.socket k l) :
    i = k ∧ j = l := by
  have eq := congrArg Fin.val e
  have h : (i,j) = (k,l) := finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel eq))
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

set_option maxHeartbeats 4000000 in
lemma neither (p : s.pid) (i : Fin s.L) : s.neighbor p i ≠ p := by
  intro h
  have k := congrFun h i
  simp [Scale.neighbor] at k

variable {B} {d e : Dart B.Row}
set_option maxHeartbeats 4000000 in
lemma Link.across {i j} (h : B.Link d e) (k : B.wire (B.strip d) i j) :
    B.wire (B.strip e) i j.rev ∧ B.L.bit d.1.2 = B.L.bit e.1.2 ∧
      e.1.1.1 = s.neighbor d.1.1.1 i ∧ e.1.1.2.2 = d.1.1.2.2 := by
  rcases h with ⟨⟨_,a⟩,_⟩ | ⟨a,⟨_,b,t,q,z⟩,p,r⟩
  · exact (a ⟨i,j,k⟩).elim
  obtain ⟨rfl,rfl⟩ := socket_inj (Option.some.inj (k.2.symm.trans q.2))
  exact ⟨z,b,p,r⟩

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Knit

variable {b : ℕ} {D : Type} {V : Type} [Finite V]

variable {L : Knit b D} {m : Multiset L.R}

set_option maxHeartbeats 4000000 in
lemma roots_eq_of_panel {f : V → L.R} {G : Map V} (p : G.Panel (L.terminal ∘ f)) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots,Multiset.map_tab,Multiset.count_tab,Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,u⟩ := p.each ⟨0,L.pos⟩
  exact ⟨⟨fun a b => Subtype.ext ((u a a.2).trans (u b b.2).symm)⟩,⟨⟨v,hv⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma existsUnique_valid (h : Bal L.sock m) (a : L.roots m ≤ 1) (ne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hg⟩ := bal_tab.mp h
  have big : Nonempty I := by
    rw [Ne,← Multiset.card_eq_zero,Multiset.card_tab] at ne
    exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ne)).1
  have p := (L.sound big G f hg a).2
  refine ⟨fun i => L.bit (f (p.root i)),⟨h,roots_eq_of_panel p,exposes_tab.mpr ?_⟩,?_⟩
  · intro v i e
    rw [p.eq_root (v:=v) e]
  intro x hx
  exact funext fun i => (exposes_tab.mp hx.exposes _ i (p.terminal_root i)).symm

set_option maxHeartbeats 4000000 in
lemma roots_pos (h : Bal L.sock m) (ne : m ≠ 0) : 0 < L.roots m := by
  by_contra! no
  obtain ⟨_,c,_⟩ := existsUnique_valid (L:=L) h (by omega) ne
  exact no.not_gt (Nat.one_pos.trans_eq c.roots.symm)

def mass (L : Knit b D) (q : ℕ) (m : Multiset L.R) := (m.map (fun r => q^L.heat r)).sum
set_option maxHeartbeats 4000000 in
lemma card_le_mass {q} (hq : 0 < q) (m : Multiset L.R) : m.card ≤ L.mass q m := by
  induction m using Multiset.induction_on with
  | empty => simp [mass]
  | cons x m ih =>
    rw [Multiset.card_cons,mass,Multiset.map_cons,Multiset.sum_cons,add_comm]
    exact Nat.add_le_add (Nat.pow_pos hq) ih

end SumProductProof.Knit

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

set_option maxHeartbeats 4000000 in
lemma map_pile {I A C : Type} (f : A → C) (z : I → Multiset A) (u : Finset I) :
    (∑ i ∈ u, z i).map f = ∑ i ∈ u, (z i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

set_option maxHeartbeats 4000000 in
lemma select_pile {I A : Type} (P : A → Prop) [DecidablePred P]
    (z : I → Multiset A) (u : Finset I) :
    (∑ i ∈ u, z i).filter P = ∑ i ∈ u, (z i).filter P := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u e ih => rw [Finset.sum_insert e,Finset.sum_insert e,Multiset.filter_add,ih]

def pile (m : Multiset B.Row) (p : s.pid) :=
  (m.filter (fun r => r.1.1 = p)).map Prod.snd

set_option maxHeartbeats 4000000 in
lemma pile_rows (t : B.Job x) (p : s.pid) : B.pile (B.rows t) p = (t.2 p).rows := by
  rw [pile,rows,select_pile,Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [Multiset.filter_map,Multiset.map_map]
    simp [head]
  intro q _ ne
  rw [Multiset.filter_map]
  simp [head,ne]

set_option maxHeartbeats 4000000 in
lemma rows_injective (x : s.Input) : Function.Injective (B.rows (x:=x)) := by
  rintro ⟨a,f⟩ ⟨a',g⟩ eq
  have e (p) : (f p).rows = (g p).rows :=
    (B.pile_rows ⟨a,f⟩ p).symm.trans ((congrArg (B.pile · p) eq).trans (B.pile_rows ⟨a',g⟩ p))
  have same : a = a' := by
    apply s.inject_words x
    funext p
    have h := (f p).valid
    have h' := (g p).valid
    rw [← e] at h'
    have ne : (f p).rows ≠ 0 := by
      intro z
      simpa [Knit.roots,z] using h.roots
    exact (Knit.existsUnique_valid h.bal h.roots.le ne).unique h h'
  subst a'
  exact congrArg (Sigma.mk a) (funext fun p => Knit.Cfg.ext (e p))

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

set_option maxHeartbeats 4000000 in
lemma count_first (m : Multiset B.L.R) : (m.filter B.first).card = B.L.roots m := by
  rw [Knit.roots,Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

set_option maxHeartbeats 4000000 in
lemma root_values {A : Type} (t : B.Job x) (f : s.Header → A) :
    (B.roots (B.rows t)).map (fun r => f r.1) = Multiset.tab (fun p => f (head x t.1 p)) := by
  rw [roots,rows,select_pile,map_pile,Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map,Multiset.map_map]
  change (((t.2 p).rows.filter B.first).map (fun _ => f (head x t.1 p))) = _
  simp [B.count_first,(t.2 p).valid.roots]

set_option maxHeartbeats 4000000 in
lemma mark_rows (t : B.Job x) : B.marked (B.rows t) = markAll x :=
  B.root_values t (fun h => (h.1,h.2.1))

set_option maxHeartbeats 4000000 in
lemma sum_pick {A C : Type} [AddCommMonoid C] (m : Multiset A) (P : A → Prop) [DecidablePred P]
    (f : A → C) :
    (m.map (fun r => if P r then f r else 0)).sum = ((m.filter P).map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => by_cases h : P a <;> simp [h,ih]

set_option maxHeartbeats 4000000 in
lemma origin {A : Type} [AddCommMonoid A] (t : B.Job x) (f : s.Pin → A) :
    ((B.rows t).map (fun r => if B.anchor r then f r.1.2.2 else 0)).sum = f t.1.1 := by
  let g (u : s.Header) := if u.1 = s.zeroID then f u.2.2 else 0
  have eq : (fun r => if B.anchor r then f r.1.2.2 else 0) =
      (fun r => if B.first r.2 then g r.1 else 0) := by
    funext r
    by_cases h : B.first r.2 <;> simp [anchor,h,g]
  rw [eq,sum_pick]
  change ((B.roots (B.rows t)).map (fun r => g r.1)).sum = _
  rw [B.root_values,Multiset.sum_tab]
  simp [g,head]

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

set_option maxHeartbeats 4000000 in
lemma add_price (t : B.Job x) :
    ((B.rows t).map (fun r => B.L.charge r.2)).sum = B.price t := by
  rw [rows,map_pile,Multiset.sum_sum]
  simp only [Multiset.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma add_power (t : B.Job x) : B.exponent (B.rows t) = B.packed t := by
  unfold exponent power
  rw [Multiset.sum_map_add,B.origin t (fun i => -(i.val : ℤ)),add_comm,packed,
    CostGate.exponent,← B.add_price,Pi.multiset_sum_apply,Multiset.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma aggr (t : B.Job x) :
    B.aggregate (B.rows t) = B.price t + B.adjust t.1.1 := by
  unfold aggregate delta
  rw [Multiset.sum_map_add,B.add_price,B.origin]

set_option maxHeartbeats 4000000 in
lemma gate (t : B.Job x) :
    (∀ d, B.aggregate (B.rows t) d ≤ 0) ↔ B.accepted t := by
  rw [B.aggr]
  apply forall_congr'
  intro d
  change B.price t d + (B.C.slope d * s.power t.1 - B.C.limit d) ≤ 0 ↔ _
  rw [← add_sub_assoc,sub_nonpos]

set_option maxHeartbeats 4000000 in
lemma check_rows (h : B.Feasible) (t : B.Job x) :
    B.Checks x (B.rows t) ↔ B.accepted t := by
  refine ⟨fun c => (B.gate t).mp c.gate,fun a => ?_⟩
  obtain ⟨le,lo,hi⟩ := h _ _ a
  rw [← B.add_power] at lo hi
  exact ⟨B.mark_rows t,(B.gate _).mpr a,by simpa [rows,Multiset.card_sum] using le,lo,hi⟩

set_option maxHeartbeats 4000000 in
lemma job_product (t : B.Job x) : B.term (B.rows t) =
    (2:ℝ)^B.packed t * ((∏ p, B.L.weight (t.2 p).rows : ℤ) : ℝ) := by
  rw [term,B.add_power,rows,map_pile,Multiset.prod_sum]
  simp only [Multiset.map_map]
  rfl

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s)

structure Trace (x : s.Input) (V : Type) [Finite V] where
  G : Map V
  f : V → B.Row
  links : B.Layout G f
  marks : B.marked (Multiset.tab f) = markAll x

namespace Trace
variable {B} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

abbrev Part (p : s.pid) := {v // (t.f v).1.1 = p}
abbrev tile (p : s.pid) (v : t.Part p) := (t.f v.val).2
abbrev hdr (p : s.pid) (v : t.Part p) := (t.f v.val).1
abbrev block (p : s.pid) := t.G.induce (fun v => (t.f v).1.1 = p)
abbrev Starts := {v // B.first (t.f v).2}

set_option maxHeartbeats 4000000 in
lemma starts :
    ∃ e : t.Starts ≃ s.pid, ∀ v, B.identity (t.f v.val) = (e v,x (e v)) := by
  have h := t.marks
  rw [marked,roots,Multiset.filter_tab,Multiset.map_tab] at h
  exact Multiset.tab_eq_iff.mp h

set_option maxHeartbeats 4000000 in
lemma start_bit {p} (v : t.Part p) (h : B.first (t.tile p v)) : (t.hdr p v).2.1 = x p := by
  obtain ⟨e,k⟩ := t.starts
  have z := k ⟨v.val,h⟩
  have he : e ⟨v.val,h⟩ = p := (congrArg Prod.fst z).symm.trans v.property
  exact (congrArg Prod.snd z).trans (congrArg x he)

set_option maxHeartbeats 4000000 in
lemma root (p : s.pid) : ∃! v : t.Part p, B.first (t.tile p v) := by
  obtain ⟨e,k⟩ := t.starts
  obtain ⟨v,rfl⟩ := e.surjective p
  refine ⟨⟨v.val,congrArg Prod.fst (k v)⟩,v.property,?_⟩
  intro w hw
  have a : e ⟨w.val,hw⟩ = e v := (congrArg Prod.fst (k ⟨w.val,hw⟩)).symm.trans w.property
  exact Subtype.ext (congrArg (fun z : t.Starts => z.val) (e.injective a))

set_option maxHeartbeats 4000000 in
lemma one (p : s.pid) : B.L.roots (Multiset.tab (t.tile p)) = 1 := by
  rw [Knit.roots,Multiset.map_tab,Multiset.count_tab,Nat.card_eq_one_iff_unique]
  obtain ⟨v,h,u⟩ := t.root p
  exact ⟨⟨fun a b => Subtype.ext ((u _ a.property).trans (u _ b.property).symm)⟩,⟨⟨v,h⟩⟩⟩
end Trace

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library.Trace

variable {s : Scale} {B : Library s} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

set_option maxHeartbeats 4000000 in
lemma edge (d : Dart V) : B.Link (onDart t.f d) (onDart t.f (t.G.flip d)) :=
  (t.links d.1).2 d.2

set_option maxHeartbeats 4000000 in
lemma internal (p : s.pid) (d : Dart (t.Part p)) :
    B.joinable (onDart (t.tile p) d) (onDart (t.tile p) ((t.block p).flip d)) ∧
      t.hdr p ((t.block p).flip d).1 = t.hdr p d.1 := by
  let a : Dart V := (d.1.val,d.2)
  have here : (t.f a.1).1.1 = p := d.1.property
  rcases t.edge a with ⟨⟨u,_⟩,eq⟩ | ⟨i,⟨u,_⟩,eq,_⟩
  · have inside : (t.f (t.G.flip a).1).1.1 = p := (congrArg Prod.fst eq).trans here
    rw [Map.induce_flip_of_pos _ _ _ inside]
    exact ⟨u,eq⟩
  have outside : (t.f (t.G.flip a).1).1.1 ≠ p := fun e =>
    neither _ _ (eq.symm.trans (e.trans here.symm))
  rw [Map.induce_flip_of_neg _ _ _ outside]
  exact ⟨u,rfl⟩

set_option maxHeartbeats 4000000 in
lemma matched (p) : (t.block p).Match (onPorts B.L.sock (t.tile p)) :=
  fun d => (t.internal p d).1

set_option maxHeartbeats 4000000 in
lemma full (p) : Function.Injective (onPorts B.L.sock (t.tile p)) ∧
    (t.block p).Panel (B.L.terminal ∘ t.tile p) := by
  obtain ⟨v,_⟩ := (t.root p).exists
  exact B.L.sound ⟨v⟩ _ _ (t.matched p) (t.one p).le

set_option maxHeartbeats 4000000 in
lemma common (p) (v w : t.Part p) : t.hdr p v = t.hdr p w :=
  ((t.full p).2.preconn v w).const _ (fun d => (t.internal p d).2.symm)

def header (p : s.pid) : s.Header := t.hdr p (t.root p).exists.choose

set_option maxHeartbeats 4000000 in
lemma head_eq (p) (v : t.Part p) : t.hdr p v = t.header p := t.common p v _
set_option maxHeartbeats 4000000 in
lemma head_address (p) : (t.header p).1 = p := (t.root p).exists.choose.property
set_option maxHeartbeats 4000000 in
lemma head_input (p) : (t.header p).2.1 = x p :=
  t.start_bit _ (t.root p).exists.choose_spec

end SumProductProof.First.Library.Trace

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library.Trace

variable {s : Scale} {B : Library s} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

abbrev endAt (p : s.pid) (i : Fin s.ports) := (t.full p).2.root i
def bits (p : s.pid) (i : Fin s.ports) := B.L.bit (t.tile p (t.endAt p i))
def cables (p : s.pid) : s.Cables := fun a j => t.bits p (s.socket a j)

set_option maxHeartbeats 4000000 in
lemma bits_eq (p i) (v : t.Part p) (h : B.L.terminal (t.tile p v) = some i) :
    B.L.bit (t.tile p v) = t.bits p i :=
  congrArg (fun w => B.L.bit (t.tile p w)) ((t.full p).2.eq_root h)

set_option maxHeartbeats 4000000 in
lemma next (p : s.pid) (a : Fin s.L) (j : Fin s.n) :
    t.cables p a j = t.cables (s.neighbor p a) a j.rev ∧
      (t.header p).2.2 = (t.header (s.neighbor p a)).2.2 := by
  let v := t.endAt p (s.socket a j)
  let d : Dart V := (v.val,0)
  let w := (t.G.flip d).1
  have wire_v : B.wire (B.strip (onDart t.f d)) a j :=
    ⟨rfl,(t.full p).2.terminal_root _⟩
  obtain ⟨obj,hb,hn,hp⟩ := (t.edge d).across wire_v
  have hw : (t.f w).1.1 = s.neighbor p a := hn.trans (congrArg (s.neighbor · a) v.property)
  let z : t.Part (s.neighbor p a) := ⟨w,hw⟩
  refine ⟨hb.trans (t.bits_eq _ _ z obj.2),?_⟩
  rw [← t.head_eq p v,← t.head_eq _ z]
  exact hp.symm

set_option maxHeartbeats 4000000 in
lemma common_pin (p) : (t.header p).2.2 = (t.header s.zeroID).2.2 := by
  refine s.neighbor_induct (P:=fun q => (t.header q).2.2 = (t.header s.zeroID).2.2)
    s.zeroID rfl ?_ p
  intro q a h
  exact (t.next q a ⟨0,s.B_pos peak⟩).2.symm.trans h

def setting : s.Setting :=
  ((t.header s.zeroID).2.2,⟨t.cables,fun p a j => (t.next p a j).1⟩)

set_option maxHeartbeats 4000000 in
lemma stamp_eq (p) (v : t.Part p) : t.hdr p v = head x t.setting p := by
  rw [t.head_eq]
  exact Prod.ext (t.head_address p) (Prod.ext (t.head_input p) (t.common_pin p))

end SumProductProof.First.Library.Trace

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library.Trace

variable {s : Scale} {B : Library s} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

set_option maxHeartbeats 4000000 in
lemma displays (p) (v : t.Part p) (i) (h : B.L.terminal (t.tile p v) = some i) :
    B.L.bit (t.tile p v) = s.words x t.setting p i := by
  rw [Scale.words]
  rcases s.split_ports i with ⟨k,rfl⟩|⟨a,j,rfl⟩
  · rw [s.at_head]
    have e : (t.f v.val).1 = (s.atNode x t.setting p).1 := t.stamp_eq p v
    exact ((t.links v.val).1 k h).trans (congrArg (s.stamp · k) e)
  rw [s.at_socket]
  exact t.bits_eq p _ v h

def job : B.Job x := ⟨t.setting,fun p => ⟨Multiset.tab (t.tile p),
  ⟨bal_tab.mpr ⟨_,t.matched p⟩,t.one p,Knit.exposes_tab.mpr (t.displays p)⟩⟩⟩

def split : Sigma t.Part ≃ V where
  toFun u := u.2.val
  invFun v := ⟨(t.f v).1.1,⟨v,rfl⟩⟩
  left_inv := by rintro ⟨p,⟨v,rfl⟩⟩; rfl
  right_inv _ := rfl

set_option maxHeartbeats 4000000 in
lemma recovered : B.rows t.job = Multiset.tab t.f := by
  rw [← Multiset.tab_reindex t.split t.f,Multiset.tab_sigma,Multiset.sum_tab,rows]
  apply Finset.sum_congr rfl
  intro p _
  change (Multiset.tab (t.tile p)).map (Prod.mk (head x t.setting p)) = _
  rw [Multiset.map_tab]
  exact congrArg Multiset.tab (funext fun v => Prod.ext (t.stamp_eq p v).symm rfl)

end SumProductProof.First.Library.Trace

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {I : Type} {V B : I → Type} (G : ∀ i, Map (V i))
  (stub : ∀ i, B i → Dart (V i)) (inj : ∀ i, Injective (stub i))
  (fixed : ∀ i s, (G i).flip (stub i s) = stub i s) (φ : Sigma B → Sigma B)
  (inv : Involutive φ)

abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) := onDart (Sigma.mk i)
def embedStub (s : Sigma B) : Dart (Sigma V) := embedDart s.1 (stub s.1 s.2)
set_option maxHeartbeats 4000000 in
lemma dart_cases {P : Dart (Sigma V) → Prop} (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun ⟨⟨i,v⟩,p⟩ => h i (v,p)
set_option maxHeartbeats 4000000 in
lemma stub_cases {P : Dart (Sigma V) → Prop} (a : ∀ s, P (embedStub stub s))
    (g : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d := by
  refine dart_cases fun i d => ?_
  by_cases e : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := e
    exact a ⟨i,s⟩
  exact g i d e

def routeDart (i : I) (d : Dart (V i)) : Dart (Sigma V) :=
  if h : d ∈ Set.range (stub i) then embedStub stub (φ ⟨i,h.choose⟩)
  else embedDart i ((G i).flip d)
def joinFlip (d : Dart (Sigma V)) := routeDart G stub φ d.1.1 (d.1.2,d.2)
include inj in
set_option maxHeartbeats 4000000 in
lemma joinFlip_stub (s : Sigma B) : joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  rcases s with ⟨i,x⟩
  change routeDart G stub φ i (stub i x) = _
  have mem := Set.mem_range_self (f:=stub i) x
  rw [routeDart,dite_eq_left mem,inj i mem.choose_spec]
set_option maxHeartbeats 4000000 in
lemma joinFlip_other (i : I) (d : Dart (V i)) (h : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) := dite_eq_right h

def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub inj,joinFlip_stub G stub inj,inv s]
    · intro i d h
      have out : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact h ⟨s,(G i).involutive.injective ((fixed i s).trans e)⟩
      rw [joinFlip_other G stub φ i d h,joinFlip_other G stub φ i _ out,flip_flip]

set_option maxHeartbeats 4000000 in
lemma join_flip_stub (s : Sigma B) :
    (join G stub inj fixed φ inv).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub inj φ s
set_option maxHeartbeats 4000000 in
lemma join_flip_other (i : I) (d : Dart (V i)) (h : d ∉ Set.range (stub i)) :
    (join G stub inj fixed φ inv).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d h

end SumProductProof.Map

end
end
