import Mathlib
import Conjectures.Erdos.P52.Part001
import Conjectures.Erdos.P52.Part002
import Conjectures.Erdos.P52.Part004

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

namespace Incidence
variable {n k : ℕ}

def rise (i : Fin n) (A : Level n k) (C : Level n (k+1)) :=
  if i ∉ A.val ∧ insert i A.val = C.val then parity i A.val else 0

def fall (i : Fin n) (A : Level n k) (C : Level n (k-1)) :=
  if i ∈ A.val ∧ A.val.erase i = C.val then parity i A.val else 0

set_option maxHeartbeats 4000000 in
lemma higher (i j : Fin n) (A B : Level n k) :
    (∑ C, rise i A C * rise j B C) =
      if upper i j A.val B.val then parity i A.val * parity j B.val else 0 := by
  by_cases hi : i ∈ A.val
  · simp [rise,upper,hi]
  let T : Level n (k+1) :=
    ⟨insert i A.val, by rw [Finset.card_insert_of_notMem hi,A.property]⟩
  have h (C : Level n (k+1)) : rise i A C = if C = T then parity i A.val else 0 := by
    simp [rise,hi,Subtype.ext_iff,T,eq_comm]
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [rise,T,hi,upper,mul_ite,eq_comm]

set_option maxHeartbeats 4000000 in
lemma lower_sum (i j : Fin n) (A B : Level n k) :
    (∑ C, fall j A C * fall i B C) =
      if lower i j A.val B.val then parity j A.val * parity i B.val else 0 := by
  by_cases hj : j ∈ A.val
  · let T : Level n (k-1) :=
      ⟨A.val.erase j, by rw [Finset.card_erase_of_mem hj,A.property]⟩
    have h (C : Level n (k-1)) : fall j A C = if C = T then parity j A.val else 0 := by
      simp [fall,hj,Subtype.ext_iff,T,eq_comm]
    simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [fall,T,hj,lower,mul_ite,eq_comm]
  simp [fall,hj,lower]

set_option maxHeartbeats 4000000 in
theorem adjacent (i j : Fin n) (A B : Level n k) :
    (∑ C, rise i A C * rise j B C) + (∑ C, fall j A C * fall i B C) =
      (if i = j then (1:ℤ) else 0) * wire (Level n k) ℤ (A,B) := by
  rw [higher,lower_sum,relation]
  simp only [wire,Subtype.ext_iff]

end Incidence

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

structure Balance (I : Type) (d c : ℝ) where
  R : Type
  P : Type
  Q : Type
  [fr : Fintype R]
  [fp : Fintype P]
  [fq : Fintype Q]
  [nr : Nonempty R]
  [np : Nonempty P]
  [nq : Nonempty Q]
  plus : I → R → P → ℤ
  minus : I → R → Q → ℤ
  joint : ∀ i j r s,
    (∑ t, plus i r t * plus j s t) + (∑ t, minus j r t * minus i s t) =
      (if i = j then (1:ℤ) else 0) * wire R ℤ (r,s)
  upper : d * log (Nat.card P) ≤ d * log (Nat.card R) + c
  lower : d * log (Nat.card Q) ≤ d * log (Nat.card R) - c

instance instP52Balancefr : (fun {α : Sort _} (_ : α) => α) (@Balance.fr) := @Balance.fr
instance instP52Balancefp : (fun {α : Sort _} (_ : α) => α) (@Balance.fp) := @Balance.fp
instance instP52Balancefq : (fun {α : Sort _} (_ : α) => α) (@Balance.fq) := @Balance.fq
instance instP52Balancenr : (fun {α : Sort _} (_ : α) => α) (@Balance.nr) := @Balance.nr
instance instP52Balancenp : (fun {α : Sort _} (_ : α) => α) (@Balance.np) := @Balance.np
instance instP52Balancenq : (fun {α : Sort _} (_ : α) => α) (@Balance.nq) := @Balance.nq

set_option maxHeartbeats 4000000 in
lemma balance_exists (I : Type) [Finite I] {d : ℝ} (hd : 0 < d) (c : ℝ) :
    Nonempty (Balance I d c) := by
  let _ := Fintype.ofFinite I
  obtain ⟨r,s,hr,hs,hn,ha,hb⟩ := adjacent_sizes (Fintype.card I) (Real.exp_pos (c/d))
  have hi : Fintype.card I ≤ Fintype.card (Fin (r+s)) := by rwa [Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
  obtain ⟨u,v⟩ := level_logits hd hr hs ha hb
  let _ : Nonempty (Level (r+s) r) := level_live (by omega)
  let _ : Nonempty (Level (r+s) (r+1)) := level_live (by omega)
  let _ : Nonempty (Level (r+s) (r-1)) := level_live (by omega)
  refine ⟨⟨Level (r+s) r,Level (r+s) (r+1),Level (r+s) (r-1),
    fun i => Incidence.rise (e i),fun i => Incidence.fall (e i),?_,u,v⟩⟩
  intro i j a b
  simpa only [e.injective.eq_iff] using Incidence.adjacent (e i) (e j) a b

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Fintype I] [Finite Z] {H : Book S}
    {p : ℕ} {ρ h d c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S} {D : Finset S}

namespace Balance
variable (M : Balance I d c)

def up (x : I × Z → ℤ) := spread x (gram M.plus)
def down (x : I × Z → ℤ) := spread x (turn (gram M.minus))

omit [Finite Z] in
set_option maxHeartbeats 4000000 in
lemma inverse (x : I × Z → ℤ) (i : I) (w : Z) (r s : M.R) :
    (M.up x + M.down x) (i,w,r,s) = x (i,w) * wire M.R ℤ (r,s) := by
  have hh (j : I) : gram M.plus i j r s + turn (gram M.minus) i j r s =
      (if i = j then (1:ℤ) else 0) * wire M.R ℤ (r,s) := by
    unfold gram turn
    rw [← M.joint]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Pi.add_apply, up,down,spread,← Finset.sum_add_distrib,← mul_add,hh]
  simp [ite_mul,mul_ite]

set_option maxHeartbeats 4000000 in
lemma recover (hab : F a b)
    (hu : Tight H p ρ F (wired z a b I M.R C) (M.up x) (h+H.cost a b M.R))
    (hv : Tight H p ρ F (wired z a b I M.R C) (M.down x) (h+H.cost a b M.R))
    (hD : D.Nonempty) (hs : (wired z a b I M.R C).supp ⊆ D) (hr : Inside D F) :
    Tight H p ρ F (atSite z I C) x (h+H.toll D) := by
  apply Tight.drop hab M.R
  rw [add_right_comm h]
  exact (hu.add hv hD hs hr).pull (f:=fun y => (y.1.1,y.1.2,y.2))
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun u => (M.inverse x _ _ _ _).symm)

end Balance

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [NormedAddCommGroup S] {B : Board S X} {C : Board S Y}

def Board.shift (B : Board S X) (d : S) : Board S X where
  rel s := B.rel (s-d)
  laws s := B.laws (s-d)
  detect h := B.detect fun s => by simpa using h (s+d)
  choose x u := by
    obtain ⟨y,h⟩ := B.choose x (fun s => u (s+d))
    exact ⟨y,fun s => by simpa using h (s-d)⟩
  bounded := by
    obtain ⟨D,hD⟩ := B.bounded
    exact ⟨D.image (· + d),fun s hs => hD _ (fun h =>
      hs (Finset.mem_image.mpr ⟨s-d,h,sub_add_cancel ..⟩))⟩

@[simp] lemma Board.shift_prod (B : Board S X) (C : Board S Y) (d : S) :
    (B.prod C).shift d = (B.shift d).prod (C.shift d) := rfl

@[simp] lemma Board.shift_wire (s t d : S) (X : Type) :
    (Board.wire s t X).shift d = Board.wire (s+d) (t+d) X := by
  apply Board.ext
  intro i x y
  simp [Board.wire,Board.shift,sub_eq_iff_eq_add]

set_option maxHeartbeats 4000000 in
lemma Board.shift_pow (B : Board S X) (d : S) (n : ℕ) :
    (B.pow n).shift d = (B.shift d).pow n := rfl

structure Geometric (H : Book S) : Prop where
  invariant {X : Type} [Finite X] (B : Board S X) (x : X → ℤ) (d : S) :
    H.val (B.shift d) x = H.val B x
  segment (s t : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost s t J = dist s t * log (Nat.card J)

variable [Finite X] {x : X → ℤ} {H : Book S} {p : ℕ} {ρ a : ℝ}

set_option maxHeartbeats 4000000 in
lemma Geometric.unit_cost (hg : Geometric H) (s t d : S) (J : Type) [Finite J] :
    H.cost (s+d) (t+d) J = H.cost s t J := by
  unfold Book.cost Book.real
  rw [← Board.shift_wire,hg.invariant]

set_option maxHeartbeats 4000000 in
lemma Geometric.real (hg : Geometric H) (B : Board S X) (x : X → ℤ) (d : S) :
    H.real (B.shift d) x = H.real B x := by rw [Book.real,hg.invariant,Book.real]

set_option maxHeartbeats 4000000 in
lemma Plain.shift_sites (h : Plain H p ρ B x a) (hg : Geometric H) (d : S) :
    Plain H p ρ (B.shift d) x a := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨s,hx,hc,hs⟩ := hn
  rw [← Board.shift_pow]
  exact ⟨s,hx,hc,fun i => by rw [hg.invariant]; exact hs i⟩

def directed (D : Finset S) (s t : S) := t-s ∈ D
set_option maxHeartbeats 4000000 in
lemma Ride.shift_sites {D : Finset S} (h : Ride H p ρ (directed D) B x a)
    (hg : Geometric H) (d : S) : Ride H p ρ (directed D) (B.shift d) x a := by
  induction h with
  | plain h => exact .plain (h.shift_sites hg d)
  | @drop _ _ _ _ _ s t hr J _ _ _ ih =>
    have h' : directed D (s+d) (t+d) := by simpa [directed] using hr
    apply Ride.drop h' J
    rw [Board.shift_prod,Board.shift_wire] at ih
    rw [hg.unit_cost]
    exact ih

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {H : Book S}

def center (a b : S) := (2:ℝ)⁻¹ • a + (2:ℝ)⁻¹ • b

set_option maxHeartbeats 4000000 in
lemma center_symm (a b : S) : center a b = center b a := add_comm _ _

@[simp] lemma center_same (a : S) : center a a = a := by
  rw [center,← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

set_option maxHeartbeats 4000000 in
lemma center_left (a b : S) : dist a (center a b) = dist a b / 2 := by
  have h : a - center a b = (2:ℝ)⁻¹ • (a-b) := by
    unfold center
    module
  rw [dist_eq_norm,dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  ring

set_option maxHeartbeats 4000000 in
lemma center_right (a b : S) : dist (center a b) b = dist a b / 2 := by
  rw [dist_comm,center_symm,center_left,dist_comm]

variable {J : Type} [Finite J] [Nonempty J]

omit [NormedSpace ℝ S] in
set_option maxHeartbeats 4000000 in
lemma Geometric.self (hg : Geometric H) (s : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost s s J = 0 := by rw [hg.segment,dist_self,zero_mul]

omit [NormedSpace ℝ S] in
set_option maxHeartbeats 4000000 in
lemma Geometric.reverse (hg : Geometric H) (s t : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost t s J = H.cost s t J := by rw [hg.segment,hg.segment,dist_comm]

set_option maxHeartbeats 4000000 in
lemma Geometric.first (hg : Geometric H) (a b : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost a (center a b) J = H.cost a b J / 2 := by
  rw [hg.segment,hg.segment,center_left]
  ring

set_option maxHeartbeats 4000000 in
lemma Geometric.second (hg : Geometric H) (a b : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost (center a b) b J = H.cost a b J / 2 := by
  rw [hg.segment,hg.segment,center_right]
  ring

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [NormedAddCommGroup S] [Fintype I] [Finite Z]
    {H : Book S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b : S}

omit [NormedAddCommGroup S] in
set_option maxHeartbeats 4000000 in
lemma Tight.min {X : Type} [Finite X] {B : Board S X} {y : X → ℤ}
    (u : Tight H p ρ F B y h) (v : Tight H p ρ F B y k) :
    Tight H p ρ F B y (min h k) := by
  rcases le_total h k with he|he
  · rw [min_eq_left he]
    exact u
  rw [min_eq_right he]
  exact v

namespace Balance
variable (M : Balance I (dist a b) c)

set_option maxHeartbeats 4000000 in
lemma up_bounds (hg : Geometric H)
    (u : Tight H p ρ F (atSite a I C) x h) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (wired a a b I M.R C) (M.up x) (min h (k+c)+H.cost a b M.R) ∧
    Tight H p ρ F (wired b a b I M.R C) (M.up x) (k+H.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.left b (gram M.plus)).min ((v.send a a M.plus).mono ?_),
    (v.send a b M.plus).mono ?_⟩
  · rw [hg.self,hg.segment,hg.segment]
    linarith only [M.upper]
  rw [hg.self]
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma down_bounds (hg : Geometric H)
    (u : Tight H p ρ F (atSite a I C) x h) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (wired a a b I M.R C) (M.down x) (h+H.cost a b M.R) ∧
    Tight H p ρ F (wired b a b I M.R C) (M.down x) (min k (h-c)+H.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.send b a M.minus).reverse_ends.mono ?_,
    ((v.left a (gram M.minus)).reverse_ends.mono ?_).min
      ((u.send b b M.minus).reverse_ends.mono ?_)⟩
  · rw [hg.self,hg.reverse a b]
    exact le_of_eq (by ring)
  · rw [hg.reverse a b]
  rw [hg.self,hg.reverse a b,hg.segment,hg.segment]
  linarith only [M.lower]

end Balance

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype I] [Finite Z]
    {H : Book S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b : S} {D : Finset S}

namespace Balance
variable (M : Balance I (dist a b) c)

set_option maxHeartbeats 4000000 in
lemma up_middle (hg : Geometric H) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (wired (center a b) a b I M.R C) (M.up x)
      (k+c/2+H.cost a b M.R) := by
  refine (v.send a (center a b) M.plus).mono ?_
  rw [hg.first,hg.second,hg.segment,hg.segment]
  linarith only [M.upper]

set_option maxHeartbeats 4000000 in
lemma down_middle (hg : Geometric H) (u : Tight H p ρ F (atSite a I C) x h) :
    Tight H p ρ F (wired (center a b) a b I M.R C) (M.down x)
      (h-c/2+H.cost a b M.R) := by
  refine (u.send b (center a b) M.minus).reverse_ends.mono ?_
  rw [center_symm,hg.first,hg.second,hg.reverse a b,hg.reverse a b,hg.segment,hg.segment]
  linarith only [M.lower]

end Balance

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [Finite Z] in
set_option maxHeartbeats 4000000 in
lemma atSite_supp (I : Type) (ha : a ∈ D) (hs : C.supp ⊆ D) :
    (atSite a I C).supp ⊆ D :=
  (Board.supp_prod ..).trans (Set.union_subset
    ((Board.supp_atom a I).trans (Set.singleton_subset_iff.mpr ha)) hs)

set_option maxHeartbeats 4000000 in
lemma middle_loss (hg : Geometric H) (hab : a ≠ b) (hR : F a b)
    (hz : center a b ∈ D) (hs : C.supp ⊆ D) (hr : Inside D F)
    (u : Tight H p ρ F (atSite a I C) x h) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (atSite (center a b) I C) x ((h+k)/2+H.toll D) := by
  obtain ⟨M⟩ := balance_exists I (dist_pos.mpr hab) (h-k)
  refine M.recover hR ((M.up_middle hg v).mono (le_of_eq (by ring)))
    ((M.down_middle hg u).mono (le_of_eq (by ring))) ⟨_,hz⟩ ?_ hr
  exact atSite_supp _ hz (hr.extra hs hR M.R)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Finite I] [Finite Z] {H : Book S} {p n : ℕ}
    {ρ h : ℝ} {F : S → S → Prop} {C : Board S Z} {x : I × Z → ℤ} {a : S}

def grouped (x : I × Z → ℤ) (n : ℕ) (u : (Fin n → I) × (Fin n → Z)) :=
  ∏ i, x (u.1 i,u.2 i)

set_option maxHeartbeats 4000000 in
lemma Tight.group (h₀ : Tight H p ρ F (atSite a I C) x h) (n : ℕ) :
    Tight H p ρ F (atSite a (Fin n → I) (C.pow n)) (grouped x n) (n*h) := by
  apply (h₀.power n).pull (f:=fun u i => (u.1 i,u.2 i))
  · intro s u v e i
    exact ⟨fun h => congrFun (e.1 h) i,e.2 i⟩
  · exact fun _ => rfl

set_option maxHeartbeats 4000000 in
lemma Tight.ungroup (hn : 0 < n)
    (h₀ : Tight H p ρ F (atSite a (Fin n → I) (C.pow n)) (grouped x n) (n*h)) :
    Tight H p ρ F (atSite a I C) x h := by
  apply Tight.root hn
  exact h₀.pull (f:=fun u => (Prod.fst ∘ u,Prod.snd ∘ u))
    (fun _ _ _ e => ⟨fun h => funext fun i => (e i).1 h,fun i => (e i).2⟩) (fun _ => rfl)

set_option maxHeartbeats 4000000 in
lemma Tight.group_limit {G : ℝ} (h₀ : ∀ n : ℕ,
    Tight H p ρ F (atSite a (Fin n → I) (C.pow n)) (grouped x n) (n*h+G)) :
    Tight H p ρ F (atSite a I C) x h := by
  apply Tight.tight
  intro ε he
  obtain ⟨n,hn,hg⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and (big he G)).exists
  apply Tight.ungroup hn
  exact (h₀ n).mono (by linarith only [hg])

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Finite I] [Finite Z]
    {H : Book S} {p : ℕ} {ρ h k : ℝ} {D : Finset S} {C : Board S Z}
    {x : I × Z → ℤ} {a b : S}

def withinSet (D : Finset S) (s t : S) : Prop := s ∈ D ∧ t ∈ D

set_option maxHeartbeats 4000000 in
lemma withinSet.inside (D : Finset S) : Inside D (withinSet D) := fun _ _ h => h

set_option maxHeartbeats 4000000 in
lemma withinSet.more {A : Finset S} (h : A ⊆ D) (s t : S) :
    withinSet A s t → withinSet D s t := fun e => ⟨h e.1,h e.2⟩

variable [NormedAddCommGroup S] [NormedSpace ℝ S]

set_option maxHeartbeats 4000000 in
lemma first_middle (hg : Geometric H)
    (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D) (hs : C.supp ⊆ D)
    (u : Tight H p ρ (withinSet D) (atSite a I C) x h)
    (v : Tight H p ρ (withinSet D) (atSite b I C) x k) :
    Tight H p ρ (withinSet D) (atSite (center a b) I C) x ((h+k)/2) := by
  by_cases hab : a = b
  · subst b
    rw [center_same]
    exact (u.min v).mono (by linarith only [min_le_left h k,min_le_right h k])
  apply Tight.group_limit (G:=H.toll D)
  intro n
  let _ := Fintype.ofFinite I
  exact (middle_loss hg hab (show withinSet D a b from ⟨ha,hb⟩) hz ((C.supp_pow _).trans hs)
    (withinSet.inside D) (u.group n) (v.group n)).mono (le_of_eq (by ring))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I : Type} {A : Board S X} {B : Board S Y} {C : Board S Z} {e : X ≃ Y}
    {D : Finset S} {a b : S} {n : ℕ}

def Correspond (e : X ≃ Y) (A : Board S X) (B : Board S Y) :=
  ∀ s x y, A.rel s x y ↔ B.rel s (e x) (e y)

set_option maxHeartbeats 4000000 in
lemma Correspond.forward (h : Correspond e A B) : A.Local B e :=
  fun s x y => (h s x y).mp

set_option maxHeartbeats 4000000 in
lemma Correspond.backward (h : Correspond e A B) : B.Local A e.symm := by
  intro s x y hr
  exact (h _ _ _).mpr (by simpa)

set_option maxHeartbeats 4000000 in
lemma Correspond.supp (h : Correspond e A B) : A.supp ⊆ B.supp :=
  fun _ ⟨x,y,he⟩ => ⟨e x,e y,fun i => he ((h _ _ _).mpr i)⟩

set_option maxHeartbeats 4000000 in
lemma Correspond.fwd [Finite X] [Finite Y] {H : Book S} {p : ℕ} {ρ t : ℝ}
    {R : S → S → Prop} {x : X → ℤ} (he : Correspond e A B) (hx : Tight H p ρ R A x t) :
    Tight H p ρ R B (x ∘ e.symm) t := hx.pull he.backward (fun _ => rfl)

set_option maxHeartbeats 4000000 in
lemma Correspond.bwd [Finite X] [Finite Y] {H : Book S} {p : ℕ} {ρ t : ℝ}
    {R : S → S → Prop} {x : X → ℤ} (he : Correspond e A B)
    (hx : Tight H p ρ R B (x ∘ e.symm) t) :
    Tight H p ρ R A x t := hx.pull (f:=e) he.forward (fun _ => by simp)

variable [NormedAddCommGroup S] [NormedSpace ℝ S]

inductive Walk (D : Finset S) : ℕ → {X : Type} → Board S X → Board S X → Board S X → Prop
  | fixed {X : Type} {A : Board S X} (hs : A.supp ⊆ D) : Walk D 0 A A A
  | next {n : ℕ} {X I Y : Type} [Finite I] [Finite Y] {A B C : Board S X}
      {L R M : Board S Y} {a b : S}
      (w : Walk D n L R M) (ha : a ∈ D) (hb : b ∈ D) (hc : center a b ∈ D)
      (e : X ≃ I × Y) (p : Correspond e A (atSite a I L))
      (q : Correspond e B (atSite b I R))
      (r : Correspond e C (atSite (center a b) I M)) : Walk D (n+1) A B C

variable {L R M : Board S X}

set_option maxHeartbeats 4000000 in
lemma Walk.support (w : Walk D n L R M) :
    L.supp ⊆ D ∧ R.supp ⊆ D ∧ M.supp ⊆ D := by
  induction w with
  | fixed hs => exact ⟨hs,hs,hs⟩
  | next _ ha hb hc _ p q r ih =>
    exact ⟨p.supp.trans (atSite_supp _ ha ih.1), q.supp.trans (atSite_supp _ hb ih.2.1),
      r.supp.trans (atSite_supp _ hc ih.2.2)⟩

set_option maxHeartbeats 4000000 in
lemma Walk.push [Finite X] [Finite I] (w : Walk D n L R M)
    (ha : a ∈ D) (hb : b ∈ D) (hc : center a b ∈ D) :
    Walk D (n+1) (atSite a I L) (atSite b I R) (atSite (center a b) I M) :=
  w.next ha hb hc (Equiv.refl (I × X)) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I : Type} {A : Board S X} {L : Board S Y}
    {e : X ≃ I × Y} {a : S} {D : Finset S} {n : ℕ}

def append_fixed (e : X ≃ I × Y) (Z : Type) : X × Z ≃ I × Y × Z :=
  (e.prodCongr (Equiv.refl Z)).trans (Equiv.prodAssoc I Y Z)

set_option maxHeartbeats 4000000 in
lemma Correspond.append (h : Correspond e A (atSite a I L)) (B : Board S Z) :
    Correspond (append_fixed e Z) (A.prod B) (atSite a I (L.prod B)) := by
  intro s x y
  change (A.rel s x.1 y.1 ∧ B.rel s x.2 y.2) ↔ _
  rw [h]
  exact and_assoc

def by_block (e : X ≃ I × Y) (n : ℕ) :
    (Fin n → X) ≃ (Fin n → I) × (Fin n → Y) where
  toFun x := (fun i => (e (x i)).1,fun i => (e (x i)).2)
  invFun p i := e.symm (p.1 i,p.2 i)
  left_inv x := by ext; simp
  right_inv p := by ext <;> simp

set_option maxHeartbeats 4000000 in
lemma Correspond.blocks (h : Correspond e A (atSite a I L)) (n : ℕ) :
    Correspond (by_block e n) (A.pow n) (atSite a (Fin n → I) (L.pow n)) := by
  intro s x y
  constructor
  · intro p
    exact ⟨fun hs => funext fun i => ((h _ _ _).mp (p i)).1 hs,
      fun i => ((h _ _ _).mp (p i)).2⟩
  intro p i
  exact (h _ _ _).mpr ⟨fun hs => congrFun (p.1 hs) i,p.2 i⟩

variable [NormedAddCommGroup S] [NormedSpace ℝ S] {B C : Board S X}

set_option maxHeartbeats 4000000 in
lemma Walk.append [Finite Z] (w : Walk D n A B C) {M : Board S Z} (hm : M.supp ⊆ D) :
    Walk D n (A.prod M) (B.prod M) (C.prod M) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_prod ..).trans (Set.union_subset hs hm))
  | next _ ha hb hc e p q r ih =>
    exact ih.next ha hb hc (append_fixed e Z) (p.append M) (q.append M) (r.append M)

set_option maxHeartbeats 4000000 in
lemma Walk.blocks (w : Walk D n A B C) (m : ℕ) :
    Walk D n (A.pow m) (B.pow m) (C.pow m) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_pow ..).trans hs)
  | next _ ha hb hc e p q r ih =>
    exact ih.next ha hb hc (by_block e m) (p.blocks m) (q.blocks m) (r.blocks m)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

def mix (η h k l m : ℝ) := (h+m)/2 + η*((l-m)-(h-k))

def pivot (h k l m : ℝ) := ((h-k)+(l-m))/2

set_option maxHeartbeats 4000000 in
lemma mix_quarter (h k l m : ℝ) : mix (1/4) h k l m = ((h+k)/2 + (l+m)/2)/2 := by
  unfold mix
  ring

set_option maxHeartbeats 4000000 in
lemma mix_gain (η h k l m r : ℝ) :
    mix η (h+r) (k+r) (l+r) (m+r) = mix η h k l m + r := by
  unfold mix
  ring

set_option maxHeartbeats 4000000 in
lemma mix_scale (η h k l m v : ℝ) :
    mix η (v*h) (v*k) (v*l) (v*m) = v*mix η h k l m := by
  unfold mix
  ring

set_option maxHeartbeats 4000000 in
lemma mix_up (η h k l m r : ℝ) :
    mix η (min h (k+pivot h k l m)+r) (k+r)
      (min l (m+pivot h k l m)+r) (m+r) ≤ mix (η/2) h k l m + r := by
  rw [mix_gain]
  unfold pivot mix
  rcases le_total (h-k) (l-m) with e|e
  · rw [min_eq_left (by linarith only [e] : h ≤ k+((h-k)+(l-m))/2),
      min_eq_right (by linarith only [e] : m+((h-k)+(l-m))/2 ≤ l)]
    exact le_of_eq (by ring)
  rw [min_eq_right (by linarith only [e] : k+((h-k)+(l-m))/2 ≤ h),
    min_eq_left (by linarith only [e] : l ≤ m+((h-k)+(l-m))/2)]
  linarith only [e]

set_option maxHeartbeats 4000000 in
lemma mix_down (η h k l m r : ℝ) :
    mix η (h+r) (min k (h-pivot h k l m)+r)
      (l+r) (min m (l-pivot h k l m)+r) ≤ mix (η/2) h k l m + r := by
  rw [mix_gain]
  unfold pivot mix
  rcases le_total (h-k) (l-m) with e|e
  · rw [min_eq_right (by linarith only [e] : h-((h-k)+(l-m))/2 ≤ k),
      min_eq_left (by linarith only [e] : m ≤ l-((h-k)+(l-m))/2)]
    exact le_of_eq (by ring)
  rw [min_eq_left (by linarith only [e] : k ≤ h-((h-k)+(l-m))/2),
    min_eq_right (by linarith only [e] : l-((h-k)+(l-m))/2 ≤ m)]
  linarith only [e]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

def Midway (H : Book S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ) : Prop :=
  ∀ {Z : Type} [Finite Z] {L R M : Board S Z}, Walk D n L R M →
    ∀ {x : Z → ℤ} {h m : ℝ},
    Tight H p ρ (withinSet D) L x h → Tight H p ρ (withinSet D) R x m →
    Tight H p ρ (withinSet D) M x ((h+m)/2)

def FourBound (H : Book S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ)
    (a b : S) (η : ℝ) : Prop :=
  ∀ {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z}, Walk D n L R M →
    ∀ {x : I × Z → ℤ} {h k l m : ℝ},
    Tight H p ρ (withinSet D) (atSite a I L) x h →
    Tight H p ρ (withinSet D) (atSite b I L) x k →
    Tight H p ρ (withinSet D) (atSite a I R) x l →
    Tight H p ρ (withinSet D) (atSite b I R) x m →
    Tight H p ρ (withinSet D) (atSite (center a b) I M) x (mix η h k l m)

variable {H : Book S} {p n : ℕ} {ρ η : ℝ} {D : Finset S} {a b : S}

set_option maxHeartbeats 4000000 in
lemma Midway.along {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z}
    (h : Midway H p ρ D n) (w : Walk D n L R M) (ha : a ∈ D)
    {x : I × Z → ℤ} {u v : ℝ}
    (hu : Tight H p ρ (withinSet D) (atSite a I L) x u)
    (hv : Tight H p ρ (withinSet D) (atSite a I R) x v) :
    Tight H p ρ (withinSet D) (atSite a I M) x ((u+v)/2) := by
  have hs : (Board.atom a I).supp ⊆ D :=
    (Board.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ha)
  have t := h (w.append hs) (x:=x ∘ Prod.swap)
    (hu.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl))
    (hv.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl))
  exact t.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)

set_option maxHeartbeats 4000000 in
lemma Midway.start (h : Midway H p ρ D n) (hg : Geometric H)
    (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D) :
    FourBound H p ρ D n a b (1/4) := by
  intro Z I _ _ L R M w x u v f g e₁ e₂ e₃ e₄
  rw [mix_quarter]
  exact h.along w hz (first_middle hg ha hb hz w.support.1 e₁ e₂)
    (first_middle hg ha hb hz w.support.2.1 e₃ e₄)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {H : Book S} {p n : ℕ} {ρ η : ℝ} {D : Finset S} {a b : S}

set_option maxHeartbeats 4000000 in
lemma supp_line {S : Type} {a b : S} {D : Finset S}
    (ha : a ∈ D) (hb : b ∈ D) (I : Type) :
    (Board.wire a b I).supp ⊆ D :=
  (Board.supp_prod ..).trans (Set.union_subset
    ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
    ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))

set_option maxHeartbeats 4000000 in
lemma FourBound.improve_aux (f : FourBound H p ρ D n a b η) (hg : Geometric H)
    (hab : a ≠ b) (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D)
    {Z I : Type} [Finite Z] [Fintype I] {L R M : Board S Z} (w : Walk D n L R M)
    {x : I × Z → ℤ} {h k l m : ℝ}
    (u : Tight H p ρ (withinSet D) (atSite a I L) x h)
    (v : Tight H p ρ (withinSet D) (atSite b I L) x k)
    (q : Tight H p ρ (withinSet D) (atSite a I R) x l)
    (r : Tight H p ρ (withinSet D) (atSite b I R) x m) :
    Tight H p ρ (withinSet D) (atSite (center a b) I M) x
      (mix (η/2) h k l m+H.toll D) := by
  obtain ⟨J⟩ := balance_exists I (dist_pos.mpr hab) (pivot h k l m)
  have w' := w.append (supp_line ha hb J.R)
  have h₁ := J.up_bounds hg u v
  have h₂ := J.up_bounds hg q r
  have h₃ := J.down_bounds hg u v
  have h₄ := J.down_bounds hg q r
  exact J.recover ⟨ha,hb⟩
    ((f w' h₁.1 h₁.2 h₂.1 h₂.2).mono (mix_up ..))
    ((f w' h₃.1 h₃.2 h₄.1 h₄.2).mono (mix_down ..))
    ⟨_,hz⟩ (atSite_supp _ hz w'.support.2.2) (withinSet.inside D)

set_option maxHeartbeats 4000000 in
lemma FourBound.improve (f : FourBound H p ρ D n a b η) (hg : Geometric H)
    (hab : a ≠ b) (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D) :
    FourBound H p ρ D n a b (η/2) := by
  intro Z I _ _ L R M w x h k l m u v q r
  let _ := Fintype.ofFinite I
  apply Tight.group_limit (G:=H.toll D)
  intro j
  rw [← mix_scale]
  exact f.improve_aux hg hab ha hb hz (w.blocks j)
    (u.group j) (v.group j) (q.group j) (r.group j)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {H : Book S} {p n : ℕ} {ρ : ℝ} {D : Finset S} {a b : S}

set_option maxHeartbeats 4000000 in
lemma Midway.next_leg (old : Midway H p ρ D n) (hg : Geometric H)
    (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D)
    {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z} (w : Walk D n L R M)
    {x : I × Z → ℤ} {h m : ℝ}
    (u : Tight H p ρ (withinSet D) (atSite a I L) x h)
    (r : Tight H p ρ (withinSet D) (atSite b I R) x m) :
    Tight H p ρ (withinSet D) (atSite (center a b) I M) x ((h+m)/2) := by
  by_cases hab : a = b
  · subst b
    rw [center_same]
    exact old.along w ha u r
  have steps (j : ℕ) : FourBound H p ρ D n a b ((1/4)/(2^j)) := by
    induction j with
    | zero =>
      rw [pow_zero,div_one]
      exact old.start hg ha hb hz
    | succ j ih =>
      rw [pow_succ,← div_div]
      exact ih.improve hg hab ha hb hz
  let k := H.real (atSite b I L) x
  let l := H.real (atSite a I R) x
  have v : Tight H p ρ (withinSet D) (atSite b I L) x k :=
    Tight.initial (H.val_le_real ..)
  have q : Tight H p ρ (withinSet D) (atSite a I R) x l :=
    Tight.initial (H.val_le_real ..)
  apply Tight.tight
  intro ε he
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (((1/4)*((l-m)-(h-k)))/ε)
    (show (1:ℝ) < 2 by norm_num)
  apply (steps j w u v q r).mono
  unfold mix
  apply add_le_add_right
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 2^j)]
  linarith only [(div_lt_iff₀ he).mp hj]

set_option maxHeartbeats 4000000 in
theorem Geometric.midway (hg : Geometric H) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ) :
    Midway H p ρ D n := by
  induction n with
  | zero =>
    intro Z _ L R M w x h m u r
    cases w with
    | fixed _ => exact (u.min r).mono (by linarith only [min_le_left h m,min_le_right h m])
  | succ n ih =>
    intro Z _ L R M w x h m u r
    cases w with
    | next q ha hb hz e e₁ e₂ e₃ =>
      exact e₃.bwd (ih.next_leg hg ha hb hz q (e₁.fwd u) (e₂.fwd r))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X}
    {v : X → ℤ} {a c : ℝ} {p : ℕ} {D : Finset S} {F : S → S → Prop}

set_option maxHeartbeats 4000000 in
lemma Budget.no_rate (h : Budget H p 0 B v a c) (hd : D.Nonempty) (hs : B.supp ⊆ D) :
    H.val B v ≤ ↑(a + H.width D * c) := by
  obtain ⟨w,rfl,hc,hw⟩ := h
  by_cases ht : Fintype.card w.J = 0
  · let := Fintype.card_eq_zero_iff.mp ht
    simp [Series.apply]
  apply H.sum hd hs
  · intro i _
    by_cases z : (p:ℤ)^w.index i = 0
    · simp [z]
    rw [H.scale _ _ z]
    simpa [rate] using hw i
  rw [Finset.card_univ]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hc

set_option maxHeartbeats 4000000 in
lemma Plain.no_rate (h : Plain H p 0 B v a) (hd : D.Nonempty) (hs : B.supp ⊆ D) :
    H.val B v ≤ ↑a := by
  by_cases z : v = 0
  · simp [z]
  rw [H.val_eq_real B z,WithBot.coe_le_coe]
  by_contra! t
  have l : 0 < 1 + H.width D := by linarith only [H.positive D]
  let ε := (H.real B v - a)/(1+H.width D)
  have he : 0 < ε := div_pos (sub_pos.mpr t) l
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop (0:ℕ)).and (h _ (half_pos he))).exists
  have w := k.no_rate hd ((B.supp_pow _).trans hs)
  rw [H.power,H.val_eq_real B z,← WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_le_coe] at w
  have u : ε*(1+H.width D) = H.real B v - a := div_mul_cancel₀ _ l.ne'
  linarith only [w,congrArg (fun x : ℝ => (n:ℝ)*x) u,
    mul_pos (show 0 < (n:ℝ) from by exact_mod_cast hn) (sub_pos.mpr t)]

set_option maxHeartbeats 4000000 in
lemma Ride.no_rate (h : Ride H p 0 F B v a)
    (hd : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D F) : H.val B v ≤ ↑a := by
  induction h with
  | plain h => exact h.no_rate hd hs
  | @drop X _ B v a s t e J _ _ _ ih =>
    have l := ih (hr.extra hs e J)
    by_cases z : v = 0
    · simp [z]
    rw [H.pair,H.val_eq_real _ z,H.val_eq_real _ (wire_live _),
      ← WithBot.coe_add,WithBot.coe_le_coe] at l
    rw [H.val_eq_real _ z,WithBot.coe_le_coe]
    exact le_of_add_le_add_right l

set_option maxHeartbeats 4000000 in
lemma Tight.no_rate (h : Tight H p 0 (withinSet D) B v a)
    (hd : D.Nonempty) (hs : B.supp ⊆ D) : H.val B v ≤ ↑a := by
  by_cases z : v = 0
  · simp [z]
  rw [H.val_eq_real B z,WithBot.coe_le_coe]
  apply le_of_forall_pos_le_add
  intro ε he
  have t := (h ε he).no_rate hd hs (withinSet.inside D)
  rwa [H.val_eq_real B z,WithBot.coe_le_coe] at t

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

def StepAlong {S : Type} (τ : Tariff S) (a b z : S) :=
  (b = a ∧ z = a) ∨ (τ.Mid a b z ∧ 0 < τ.gap a b)

inductive Travel {S : Type} (τ : Tariff S) (D : Finset S) : ℕ → {X : Type} → Board S X → Board S X → Board S X → Prop
  | fixed {X : Type} {A : Board S X} (hs : A.supp ⊆ D) : Travel τ D 0 A A A
  | next {n : ℕ} {X I Y : Type} [Finite I] [Finite Y] {A B C : Board S X}
      {L R M : Board S Y} {a b z : S}
      (w : Travel τ D n L R M) (way : StepAlong τ a b z) (ha : a ∈ D) (hb : b ∈ D) (hc : z ∈ D)
      (e : X ≃ I × Y) (p : Correspond e A (atSite a I L))
      (q : Correspond e B (atSite b I R))
      (r : Correspond e C (atSite z I M)) : Travel τ D (n+1) A B C

variable {S X : Type} {τ : Tariff S} {D : Finset S} {n : ℕ} {L R M : Board S X}

set_option maxHeartbeats 4000000 in
lemma Travel.support (w : Travel τ D n L R M) :
    L.supp ⊆ D ∧ R.supp ⊆ D ∧ M.supp ⊆ D := by
  induction w with
  | fixed hs => exact ⟨hs,hs,hs⟩
  | next _ _ ha hb hc _ p q r ih =>
    exact ⟨p.supp.trans (atSite_supp _ ha ih.1), q.supp.trans (atSite_supp _ hb ih.2.1),
      r.supp.trans (atSite_supp _ hc ih.2.2)⟩

variable {Z : Type} {A B C : Board S X}
set_option maxHeartbeats 4000000 in
lemma Travel.append [Finite Z] (w : Travel τ D n A B C) {M : Board S Z} (hm : M.supp ⊆ D) :
    Travel τ D n (A.prod M) (B.prod M) (C.prod M) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_prod ..).trans (Set.union_subset hs hm))
  | next _ hw ha hb hc e p q r ih =>
    exact ih.next hw ha hb hc (append_fixed e Z) (p.append M) (q.append M) (r.append M)

set_option maxHeartbeats 4000000 in
lemma Travel.blocks (w : Travel τ D n A B C) (m : ℕ) :
    Travel τ D n (A.pow m) (B.pow m) (C.pow m) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_pow ..).trans hs)
  | next _ hw ha hb hc e p q r ih =>
    exact ih.next hw ha hb hc (by_block e m) (p.blocks m) (q.blocks m) (r.blocks m)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} {τ : Tariff S} {n : ℕ}

set_option maxHeartbeats 4000000 in
lemma shared_peel (u : Fin (n+1) → S) (X : Type) :
    Correspond (peel n X) (Board.shared u X)
      (atSite (u 0) X (Board.shared (fun i : Fin n => u i.succ) X)) :=
  fun _ _ _ => ⟨fun p => ⟨p 0,fun i => p i.succ⟩,fun p i => Fin.cases p.1 (fun j => p.2 j) i⟩

set_option maxHeartbeats 4000000 in
lemma Travel.all [Finite X] {D : Finset S} {u v w : Fin n → S}
    (h : ∀ i, StepAlong τ (u i) (v i) (w i))
    (hu : ∀ i, u i ∈ D) (hv : ∀ i, v i ∈ D) (hw : ∀ i, w i ∈ D) :
    Travel τ D n (Board.shared u X) (Board.shared v X) (Board.shared w X) := by
  induction n with
  | zero =>
    have e : u = v := Subsingleton.elim .. 
    have t : u = w := Subsingleton.elim ..
    subst v w
    apply fixed
    exact (Board.supp_shared ..).trans (Set.range_subset_iff.mpr hu)
  | succ n ih =>
    have z := ih (u:=fun i => u i.succ) (v:=fun i => v i.succ) (w:=fun i => w i.succ)
      (fun i => h i.succ) (fun i => hu i.succ) (fun i => hv i.succ) (fun i => hw i.succ)
    exact z.next (h 0) (hu 0) (hv 0) (hw 0) (peel n X)
      (shared_peel _ _) (shared_peel _ _) (shared_peel _ _)

set_option maxHeartbeats 4000000 in
lemma Travel.exists [Finite X] [Nonempty (Fin n)] {u v w : Fin n → S}
    (h : ∀ i, StepAlong τ (u i) (v i) (w i)) :
    ∃ D, D.Nonempty ∧
      Travel τ D n (Board.shared u X) (Board.shared v X) (Board.shared w X) := by
  let D := Finset.univ.image u ∪ Finset.univ.image v ∪ Finset.univ.image w
  have e (i : Fin n) : u i ∈ D := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨_,Finset.mem_univ i,rfl⟩))
  exact ⟨D,⟨_,e (Classical.arbitrary _)⟩,all h e
    (fun i => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
    (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Fintype I] [Finite Z]
    {τ : Tariff S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S} {D : Finset S}

set_option maxHeartbeats 4000000 in
lemma Tariff.edge_self (τ : Tariff S) (s : S) (J : Type) [Finite J] [Nonempty J] :
    τ.book.cost s s J = 0 := by rw [τ.edge_book,τ.gap_self,zero_mul]

set_option maxHeartbeats 4000000 in
lemma Tariff.edge_reverse (τ : Tariff S) (s t : S) (J : Type) [Finite J] [Nonempty J] :
    τ.book.cost t s J = τ.book.cost s t J := by
  rw [τ.edge_book,τ.edge_book,τ.gap_swap]
namespace Balance
variable (M : Balance I (τ.gap a b) c)

set_option maxHeartbeats 4000000 in
lemma up_fixed
    (u : Tight τ.book p ρ F (atSite a I C) x h) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (wired a a b I M.R C) (M.up x) (min h (k+c)+τ.book.cost a b M.R) ∧
    Tight τ.book p ρ F (wired b a b I M.R C) (M.up x) (k+τ.book.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.left b (gram M.plus)).min ((v.send a a M.plus).mono ?_),
    (v.send a b M.plus).mono ?_⟩
  · rw [τ.edge_self,τ.edge_book,τ.edge_book]
    linarith only [M.upper]
  rw [τ.edge_self]
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma down_fixed
    (u : Tight τ.book p ρ F (atSite a I C) x h) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (wired a a b I M.R C) (M.down x) (h+τ.book.cost a b M.R) ∧
    Tight τ.book p ρ F (wired b a b I M.R C) (M.down x) (min k (h-c)+τ.book.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.send b a M.minus).reverse_ends.mono ?_,
    ((v.left a (gram M.minus)).reverse_ends.mono ?_).min
      ((u.send b b M.minus).reverse_ends.mono ?_)⟩
  · rw [τ.edge_self,τ.edge_reverse a b]
    exact le_of_eq (by ring)
  · rw [τ.edge_reverse a b]
  rw [τ.edge_self,τ.edge_reverse a b,τ.edge_book,τ.edge_book]
  linarith only [M.lower]

end Balance

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Fintype I] [Finite Z]
    {τ : Tariff S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S} {D : Finset S}
namespace Balance
variable (M : Balance I (τ.gap a b) c)

set_option maxHeartbeats 4000000 in
lemma up_mid (hg : τ.Mid a b z) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (wired z a b I M.R C) (M.up x)
      (k+c/2+τ.book.cost a b M.R) := by
  refine (v.send a z M.plus).mono ?_
  rw [τ.edge_book,τ.edge_book,τ.edge_book,hg.1,hg.2]
  linarith only [M.upper]

set_option maxHeartbeats 4000000 in
lemma down_mid (hg : τ.Mid a b z) (u : Tight τ.book p ρ F (atSite a I C) x h) :
    Tight τ.book p ρ F (wired z a b I M.R C) (M.down x)
      (h-c/2+τ.book.cost a b M.R) := by
  refine (u.send b z M.minus).reverse_ends.mono ?_
  rw [τ.edge_book,τ.edge_book,τ.edge_book,τ.gap_swap b z,τ.gap_swap z a,hg.1,hg.2]
  linarith only [M.lower]

end Balance

set_option maxHeartbeats 4000000 in
lemma via_mid (hg : τ.Mid a b z) (hab : 0 < τ.gap a b) (hR : F a b)
    (hz : z ∈ D) (hs : C.supp ⊆ D) (hr : Inside D F)
    (u : Tight τ.book p ρ F (atSite a I C) x h) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (atSite z I C) x ((h+k)/2+τ.book.toll D) := by
  obtain ⟨M⟩ := balance_exists I (hab) (h-k)
  refine M.recover hR ((M.up_mid hg v).mono (le_of_eq (by ring)))
    ((M.down_mid hg u).mono (le_of_eq (by ring))) ⟨_,hz⟩ ?_ hr
  exact atSite_supp _ hz (hr.extra hs hR M.R)

section
set_option maxHeartbeats 4000000 in
lemma single_mid (hg : τ.Mid a b z) (hab : 0 < τ.gap a b)
    (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D) (hs : C.supp ⊆ D)
    (u : Tight τ.book p ρ (withinSet D) (atSite a I C) x h)
    (v : Tight τ.book p ρ (withinSet D) (atSite b I C) x k) :
    Tight τ.book p ρ (withinSet D) (atSite z I C) x ((h+k)/2) := by
  apply Tight.group_limit (G:=τ.book.toll D)
  intro n
  exact (via_mid hg hab (show withinSet D a b from ⟨ha,hb⟩) hz ((C.supp_pow _).trans hs)
    (withinSet.inside D) (u.group n) (v.group n)).mono (le_of_eq (by ring))

end

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} 

def Halfway (τ : Tariff S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ) : Prop :=
  ∀ {Z : Type} [Finite Z] {L R M : Board S Z}, Travel τ D n L R M →
    ∀ {x : Z → ℤ} {h m : ℝ},
    Tight τ.book p ρ (withinSet D) L x h → Tight τ.book p ρ (withinSet D) R x m →
    Tight τ.book p ρ (withinSet D) M x ((h+m)/2)

def FourMetric (τ : Tariff S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ)
    (a b z : S) (η : ℝ) : Prop :=
  ∀ {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z}, Travel τ D n L R M →
    ∀ {x : I × Z → ℤ} {h k l m : ℝ},
    Tight τ.book p ρ (withinSet D) (atSite a I L) x h →
    Tight τ.book p ρ (withinSet D) (atSite b I L) x k →
    Tight τ.book p ρ (withinSet D) (atSite a I R) x l →
    Tight τ.book p ρ (withinSet D) (atSite b I R) x m →
    Tight τ.book p ρ (withinSet D) (atSite z I M) x (mix η h k l m)

variable {τ : Tariff S} {p n : ℕ} {ρ η : ℝ} {D : Finset S} {a b z : S}

set_option maxHeartbeats 4000000 in
lemma Halfway.along {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z}
    (h : Halfway τ p ρ D n) (w : Travel τ D n L R M) (ha : a ∈ D)
    {x : I × Z → ℤ} {u v : ℝ}
    (hu : Tight τ.book p ρ (withinSet D) (atSite a I L) x u)
    (hv : Tight τ.book p ρ (withinSet D) (atSite a I R) x v) :
    Tight τ.book p ρ (withinSet D) (atSite a I M) x ((u+v)/2) := by
  have hs : (Board.atom a I).supp ⊆ D :=
    (Board.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ha)
  have t := h (w.append hs) (x:=x ∘ Prod.swap)
    (hu.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl))
    (hv.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl))
  exact t.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)

set_option maxHeartbeats 4000000 in
lemma Halfway.start (h : Halfway τ p ρ D n) (hg : τ.Mid a b z) (hab : 0 < τ.gap a b)
    (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D) :
    FourMetric τ p ρ D n a b z (1/4) := by
  intro Z I _ _ L R M w x u v f g e₁ e₂ e₃ e₄
  let := Fintype.ofFinite I
  rw [mix_quarter]
  exact h.along w hz (single_mid hg hab ha hb hz w.support.1 e₁ e₂)
    (single_mid hg hab ha hb hz w.support.2.1 e₃ e₄)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} 
    {τ : Tariff S} {p n : ℕ} {ρ η : ℝ} {D : Finset S} {a b z : S}

set_option maxHeartbeats 4000000 in
lemma FourMetric.improve_aux (f : FourMetric τ p ρ D n a b z η)
    (hab : 0 < τ.gap a b) (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D)
    {Z I : Type} [Finite Z] [Fintype I] {L R M : Board S Z} (w : Travel τ D n L R M)
    {x : I × Z → ℤ} {h k l m : ℝ}
    (u : Tight τ.book p ρ (withinSet D) (atSite a I L) x h)
    (v : Tight τ.book p ρ (withinSet D) (atSite b I L) x k)
    (q : Tight τ.book p ρ (withinSet D) (atSite a I R) x l)
    (r : Tight τ.book p ρ (withinSet D) (atSite b I R) x m) :
    Tight τ.book p ρ (withinSet D) (atSite z I M) x
      (mix (η/2) h k l m+τ.book.toll D) := by
  obtain ⟨J⟩ := balance_exists I (hab) (pivot h k l m)
  have w' := w.append (supp_line ha hb J.R)
  have h₁ := J.up_fixed u v
  have h₂ := J.up_fixed q r
  have h₃ := J.down_fixed u v
  have h₄ := J.down_fixed q r
  exact J.recover ⟨ha,hb⟩
    ((f w' h₁.1 h₁.2 h₂.1 h₂.2).mono (mix_up ..))
    ((f w' h₃.1 h₃.2 h₄.1 h₄.2).mono (mix_down ..))
    ⟨_,hz⟩ (atSite_supp _ hz w'.support.2.2) (withinSet.inside D)

set_option maxHeartbeats 4000000 in
lemma FourMetric.improve (f : FourMetric τ p ρ D n a b z η)
    (hab : 0 < τ.gap a b) (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D) :
    FourMetric τ p ρ D n a b z (η/2) := by
  intro Z I _ _ L R M w x h k l m u v q r
  let _ := Fintype.ofFinite I
  apply Tight.group_limit (G:=τ.book.toll D)
  intro j
  rw [← mix_scale]
  exact f.improve_aux hab ha hb hz (w.blocks j)
    (u.group j) (v.group j) (q.group j) (r.group j)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} 
    {τ : Tariff S} {p n : ℕ} {ρ : ℝ} {D : Finset S} {a b z : S}

set_option maxHeartbeats 4000000 in
lemma Halfway.next_leg (old : Halfway τ p ρ D n) (way : StepAlong τ a b z)
    (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D)
    {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z} (w : Travel τ D n L R M)
    {x : I × Z → ℤ} {h m : ℝ}
    (u : Tight τ.book p ρ (withinSet D) (atSite a I L) x h)
    (r : Tight τ.book p ρ (withinSet D) (atSite b I R) x m) :
    Tight τ.book p ρ (withinSet D) (atSite z I M) x ((h+m)/2) := by
  rcases way with ⟨rfl,rfl⟩|⟨hg,hab⟩
  · exact old.along w ha u r
  have steps (j : ℕ) : FourMetric τ p ρ D n a b z ((1/4)/(2^j)) := by
    induction j with
    | zero =>
      rw [pow_zero,div_one]
      exact old.start hg hab ha hb hz
    | succ j ih =>
      rw [pow_succ,← div_div]
      exact ih.improve hab ha hb hz
  let k := τ.book.real (atSite b I L) x
  let l := τ.book.real (atSite a I R) x
  have v : Tight τ.book p ρ (withinSet D) (atSite b I L) x k :=
    Tight.initial (τ.book.val_le_real ..)
  have q : Tight τ.book p ρ (withinSet D) (atSite a I R) x l :=
    Tight.initial (τ.book.val_le_real ..)
  apply Tight.tight
  intro ε he
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (((1/4)*((l-m)-(h-k)))/ε)
    (show (1:ℝ) < 2 by norm_num)
  apply (steps j w u v q r).mono
  unfold mix
  apply add_le_add_right
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 2^j)]
  linarith only [(div_lt_iff₀ he).mp hj]

set_option maxHeartbeats 4000000 in
theorem Tariff.midway (τ : Tariff S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ) :
    Halfway τ p ρ D n := by
  induction n with
  | zero =>
    intro Z _ L R M w x h m u r
    cases w with
    | fixed _ => exact (u.min r).mono (by linarith only [min_le_left h m,min_le_right h m])
  | succ n ih =>
    intro Z _ L R M w x h m u r
    cases w with
    | next q way ha hb hz e e₁ e₂ e₃ =>
      exact e₃.bwd (ih.next_leg way ha hb hz q (e₁.fwd u) (e₂.fwd r))

end
end Ledger
end

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

variable {S R : Type} (τ : Tariff S) {f g z : R → S}

set_option maxHeartbeats 4000000 in
lemma by_steps [Nonempty R] (W : Pack R) (h : ∀ i, StepAlong τ (f i) (g i) (z i)) :
    (τ.pull z).cost W ≤ ((τ.pull f).cost W + (τ.pull g).cost W)/2 := by
  let T := insert (Classical.arbitrary R) W.B.finite_supp.toFinset
  let e := Fintype.equivFin ↥T
  let u : Fin (Fintype.card ↥T) → R := fun i => (e.symm i).val
  let : Nonempty (Fin (Fintype.card ↥T)) :=
    ⟨e ⟨_,Finset.mem_insert_self ..⟩⟩
  have k : W.B.supp ⊆ Set.range u := by
    intro r hr
    have rt : r ∈ T := Finset.mem_insert_of_mem (W.B.finite_supp.mem_toFinset.mpr hr)
    exact ⟨e ⟨r,rt⟩,by simp [u]⟩
  obtain ⟨v,_,w⟩ := express (S:=S) k
  obtain ⟨D,hD,t⟩ := Travel.exists (X:=W.X) (u:=f ∘ u) (v:=g ∘ u) (w:=z ∘ u)
    (τ:=τ) (fun i => h (u i))
  have b := τ.midway 1 0 D _ t (Tight.initial (w τ f).le) (Tight.initial (w τ g).le)
  have l := b.no_rate hD t.support.2.2
  rwa [w,WithBot.coe_le_coe] at l

set_option maxHeartbeats 4000000 in
lemma cost_mid [Nonempty R] (W : Pack R) (h : ∀ i, τ.Mid (f i) (g i) (z i)) :
    (τ.pull z).cost W ≤ ((τ.pull f).cost W + (τ.pull g).cost W)/2 := by
  let fix (k : R → S) (i : R) := if 0 < τ.gap (f i) (g i) then k i else f i
  have hz : ∀ i, StepAlong τ (f i) (fix g i) (fix z i) := by
    intro i
    by_cases e : 0 < τ.gap (f i) (g i)
    · simp only [fix,e,ite_true]
      exact Or.inr ⟨h i,e⟩
    simp only [fix,e,ite_false]
    exact Or.inl ⟨rfl,rfl⟩
  have l (i : R) : τ.gap (fix g i) (g i) = 0 ∧ τ.gap (fix z i) (z i) = 0 := by
    by_cases e : 0 < τ.gap (f i) (g i)
    · simp [fix,e]
    have r := le_antisymm (le_of_not_gt e) (τ.gap_pos _ _)
    simp [fix,r,(h i).1]
  rw [τ.zero_moves W (fun i _ => (l i).2),τ.zero_moves W (fun i _ => (l i).1)]
  exact τ.by_steps W hz

end
end Ledger.Tariff
end

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
variable {S R : Type} {τ : Tariff S} {f g z : R → S}
    {a b c d r s : S}

set_option maxHeartbeats 4000000 in
lemma tile_mid [Nonempty R] (x : Tile R) (h : ∀ i, τ.Mid (f i) (g i) (z i)) :
    (τ.pull z).tile x ≤ ((τ.pull f).tile x + (τ.pull g).tile x)/2 :=
  Quotient.inductionOn x (fun W => τ.cost_mid W h)

set_option maxHeartbeats 4000000 in
lemma menu_mid [Nonempty R] (A : Menu R) (h : ∀ i, τ.Mid (f i) (g i) (z i)) :
    (τ.pull z) A ≤ ((τ.pull f) A + (τ.pull g) A)/2 := by
  refine (τ.pull z).upper (fun x hx => (tile_mid x h).trans ?_)
  exact div_le_div_of_nonneg_right (add_le_add
    ((τ.pull f).given (Gives.of_mem hx)) ((τ.pull g).given (Gives.of_mem hx))) (by norm_num)

set_option maxHeartbeats 4000000 in
lemma Mid.joint (l : τ.Mid a b r) (k : τ.Mid c d s) :
    τ.gap r s ≤ (τ.gap a c + τ.gap b d)/2 := by
  have t := menu_mid (τ:=τ) (f:=ports a c) (g:=ports b d) (z:=ports r s)
    (just (bit false true)) (by intro i;cases i;exact l;exact k)
  simp only [bit_cost,pull_gap,ports] at t
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
  linarith only [t]

set_option maxHeartbeats 4000000 in
lemma Mid.unique (l : τ.Mid a b r) (k : τ.Mid a b s) : τ.gap r s = 0 :=
  le_antisymm (by simpa using l.joint k) (τ.gap_pos _ _)

set_option maxHeartbeats 4000000 in
lemma Mid.reverse (l : τ.Mid a b r) : τ.Mid b a r := by
  rw [Mid,τ.gap_swap b r,τ.gap_swap r a,τ.gap_swap b a]
  exact ⟨l.2,l.1⟩

@[simp] lemma same_mid (τ : Tariff S) (a : S) : τ.Mid a a a := by simp [Mid]

end
end Ledger.Tariff
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

def Limited (q : ι → Tariff S) (F : Filter ι) : Prop :=
  ∀ s t, ∃ c : ℝ, ∀ᶠ i in F, (q i).gap s t ≤ c

set_option maxHeartbeats 4000000 in
lemma Limited.cost [Nonempty S] (h : Limited q F) (W : Pack S) :
    ∃ c : ℝ, ∀ᶠ i in F, (q i).cost W ≤ c := by
  let s := Classical.arbitrary S
  let D := W.B.finite_supp.toFinset
  choose c hc using fun t => h t s
  have t : ∀ᶠ i in F, ∀ x ∈ D, (q i).gap x s ≤ c x :=
    (eventually_all_finset D).mpr (fun x _ => hc x)
  refine ⟨(∑ x ∈ D, c x)*log (Nat.card W.X),?_⟩
  filter_upwards [t] with i hi
  exact ((q i).star W s (D:=D) (by simp [D])).trans
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum hi)
      (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=W.X)))))

set_option maxHeartbeats 4000000 in
lemma Limited.menu [Nonempty S] (h : Limited q F) (A : Menu S) :
    ∃ c : ℝ, ∀ᶠ i in F, q i A ≤ c := by
  choose c hc using fun x : Tile S => h.cost x.read
  let M := A.val.sup' (nonempty A) c
  have t : ∀ᶠ i in F, ∀ x ∈ A.val, (q i).cost x.read ≤ c x :=
    (eventually_all_finset _).mpr (fun x _ => hc x)
  refine ⟨M,?_⟩
  filter_upwards [t] with i hi
  apply (q i).upper
  intro x hx
  have e := hi x hx
  rw [Tariff.cost,Tile.make_read] at e
  exact e.trans (Finset.le_sup' c hx)

def Approaches (q : ι → Tariff S) (F : Filter ι) (p : Tariff S) :=
  ∀ A : Menu S, Tendsto (fun i => q i A) F (𝓝 (p A))

set_option maxHeartbeats 4000000 in
lemma limit_tariff [F.NeBot] (r : Menu S → ℝ)
    (h : ∀ A : Menu S, Tendsto (fun i => q i A) F (𝓝 (r A))) :
    ∃ p, Approaches q F p := by
  refine ⟨⟨r,fun A => ?_,fun {A B} k => ?_,fun A B => ?_,fun A B => ?_⟩,h⟩
  · exact ge_of_tendsto (h A) (Eventually.of_forall fun i => (q i).positive A)
  · exact le_of_tendsto_of_tendsto (h A) (h B) (Eventually.of_forall fun i => (q i).order k)
  · exact tendsto_nhds_unique (h _) (((h A).add (h B)).congr'
      (Eventually.of_forall fun i => ((q i).times ..).symm))
  exact tendsto_nhds_unique (h _) (((h A).max (h B)).congr'
    (Eventually.of_forall fun i => ((q i).either ..).symm))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

set_option maxHeartbeats 4000000 in
lemma Limited.select [Nonempty S] [F.NeBot] (h : Limited q F) :
    ∃ (G : Filter ι) (_ : G.NeBot), G ≤ F ∧ ∃ p, Approaches q G p := by
  let U := Ultrafilter.of F
  have e : (U : Filter ι) ≤ F := Ultrafilter.of_le F
  refine ⟨U,inferInstance,e,?_⟩
  have k (A : Menu S) : ∃ x, Tendsto (fun i => q i A) (U : Filter ι) (𝓝 x) := by
    obtain ⟨c,hc⟩ := h.menu A
    let v : ι → ℝ := fun i => q i A
    have g : (↑(U.map v) : Filter ℝ) ≤ Filter.principal (Set.Icc 0 c) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact (hc.filter_mono e).mono (fun i hi => ⟨(q i).positive A,hi⟩)
    obtain ⟨x,_,w⟩ := isCompact_Icc.ultrafilter_le_nhds _ g
    rw [Ultrafilter.coe_map] at w
    exact ⟨x,w⟩
  choose r hr using k
  exact limit_tariff r hr

set_option maxHeartbeats 4000000 in
lemma Approaches.gap (h : Approaches q F p) (s t : S) :
    Tendsto (fun i => (q i).gap s t) F (𝓝 (p.gap s t)) := by
  have w := (h (just (bit s t))).div_const (log 2)
  simpa only [Tariff.bit_cost,mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] using w

set_option maxHeartbeats 4000000 in
lemma Approaches.pull (h : Approaches q F p) (f : R → S) :
    Approaches (fun i => (q i).pull f) F (p.pull f) := fun A => h (send f A)

set_option maxHeartbeats 4000000 in
lemma Approaches.cost (h : Approaches q F p) (W : Pack S) :
    Tendsto (fun i => (q i).cost W) F (𝓝 (p.cost W)) := h (just (Tile.make W))

set_option maxHeartbeats 4000000 in
lemma Approaches.width (h : Approaches q F p) (D : Finset S) :
    Tendsto (fun i => (q i).width D) F (𝓝 (p.width D)) :=
  (h (just (Tile.diag (Subtype.val : ↥D → S) (Fin 2)))).div_const _

set_option maxHeartbeats 4000000 in
lemma Approaches.unique [F.NeBot] (h : Approaches q F p) {r : Tariff S}
    (k : Approaches q F r) : p = r := Tariff.ext fun A => tendsto_nhds_unique (h A) (k A)

set_option maxHeartbeats 4000000 in
lemma Approaches.preserves [F.NeBot] (h : Approaches q F p) {r : Tariff R}
    {f : R → S} (k : ∀ A, ∀ᶠ i in F, (q i).pull f A = r A) :
    p.pull f = r :=
  (h.pull f).unique (fun A => tendsto_const_nhds.congr' ((k A).mono fun _ e => e.symm))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

set_option maxHeartbeats 4000000 in
lemma Limited.basepoint (s : S) (h : ∀ t, ∃ c : ℝ, ∀ᶠ i in F, (q i).gap s t ≤ c) :
    Limited q F := by
  intro a b
  obtain ⟨u,hu⟩ := h a
  obtain ⟨v,hv⟩ := h b
  refine ⟨u+v,?_⟩
  filter_upwards [hu,hv] with i hi hj
  exact ((q i).gap_triangle a s b).trans (add_le_add (((q i).gap_swap a s).trans_le hi) hj)

set_option maxHeartbeats 4000000 in
lemma Approaches.packs [F.NeBot] (h : Approaches q F p) {r : Tariff R}
    {f : R → S} (k : ∀ W, ∀ᶠ i in F, ((q i).pull f).cost W = r.cost W) :
    p.pull f = r := by
  apply Ledger.Tariff.ext; intro A
  exact (p.pull f).equal (fun W => tendsto_nhds_unique ((h.pull f).cost W)
    (tendsto_const_nhds.congr' ((k W).mono fun _ e => e.symm))) A

set_option maxHeartbeats 4000000 in
lemma Approaches.mid [F.NeBot] (h : Approaches q F p) {a b z : S}
    (k : ∀ᶠ i in F, (q i).Mid a b z) : p.Mid a b z := by
  constructor
  · exact tendsto_nhds_unique (h.gap a z)
      (((h.gap a b).div_const 2).congr' (k.mono fun _ t => t.1.symm))
  exact tendsto_nhds_unique (h.gap z b)
    (((h.gap a b).div_const 2).congr' (k.mono fun _ t => t.2.symm))

set_option maxHeartbeats 4000000 in
lemma Tariff.Mid.pull {a b z : R} {f : R → S} (h : p.Mid (f a) (f b) (f z)) :
    (p.pull f).Mid a b z := by simpa only [Mid,pull_gap] using h

set_option maxHeartbeats 4000000 in
lemma Tariff.Mid.image {r : Tariff R} {a b z : R} {f : R → S} (h : r.Mid a b z)
    (e : p.pull f = r) : p.Mid (f a) (f b) (f z) := h.map e

set_option maxHeartbeats 4000000 in
lemma Tariff.pull_same {f g : R → S} {W : Pack R}
    (h : ∀ i ∈ W.B.supp, f i = g i) :
    (p.pull f).cost W = (p.pull g).cost W := by
  simp only [Tariff.pull_cost,Pack.send,Board.map_same h]

end
end Ledger
end

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

set_option maxHeartbeats 4000000 in
lemma mid_approx (p : Tariff S) (a b : S) (D : Finset S) :
    ∃ (q : Tariff (Option S)) (f : S → S), q.pull some = p.pull f ∧
      (∀ s ∈ D, f s = s) ∧ q.Mid (some a) (some b) none := by
  let G := insert a D
  let u : ↥G → S := Subtype.val
  let : Nonempty ↥G := ⟨⟨a,by simp [G]⟩⟩
  let v := Function.invFun u
  obtain ⟨q,hq,h⟩ := (p.pull u).midpoint (v a) (v b)
  refine ⟨q.pull (Option.map v),u ∘ v,?_,fun s hs => ?_,Mid.pull h⟩
  · rw [pull_twice,show Option.map v ∘ some = some ∘ v from rfl,← pull_twice,hq,pull_twice]
  exact Function.invFun_eq (show ∃ i, u i = s from ⟨⟨s,Finset.mem_insert_of_mem hs⟩,rfl⟩)

set_option maxHeartbeats 4000000 in
theorem extend_mid (p : Tariff S) (a b : S) :
    ∃ q : Tariff (Option S), q.pull some = p ∧ q.Mid (some a) (some b) none := by
  choose q f e w t using p.mid_approx a b
  have gh (x y : S) :
      ∀ᶠ D : Finset S in atTop, (q D).gap (some x) (some y) = p.gap x y := by
    filter_upwards [eventually_ge_atTop ({x,y} : Finset S)] with D hd
    rw [← pull_gap,e,pull_gap,w _ x (hd (by simp)),w _ y (hd (by simp))]
  have h : Limited q atTop := by
    apply Limited.basepoint (some a)
    rintro (_|y)
    · refine ⟨p.gap a b/2,?_⟩
      filter_upwards [gh a b] with D hd
      rw [(t D).1,hd]
    exact ⟨p.gap a y,(gh a y).mono fun _ h => h.le⟩
  obtain ⟨F,hn,hf,r,hr⟩ := h.select
  refine ⟨r,hr.packs (fun W => ?_),hr.mid (Eventually.of_forall t)⟩
  filter_upwards [(eventually_ge_atTop W.B.finite_supp.toFinset).filter_mono hf] with D hd
  rw [e]
  exact (pull_same (p:=p) (g:=id) (W:=W)
    (fun i hi => w D _ (hd (W.B.finite_supp.mem_toFinset.mpr hi)))).trans (by rw [pull_id])

end
end Ledger.Tariff
end
