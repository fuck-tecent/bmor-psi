import Mathlib
import Conjectures.Erdos.P52.Part012

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}

set_option maxHeartbeats 4000000 in
lemma from_supply [Finite X] (h : (supply u v).B.Res (supply u v).rat P (Int.cast ∘ f : X → ℚ)) :
    ∃ c, Has P f (u+v) c := by
  let Q : Board Site (Wires u v) := (supply u v).B
  let T : Wires u v → ℚ := (supply u v).rat
  change Q.Res T P _ at h
  rw [Board.res_iff] at h
  obtain ⟨F,hF,e⟩ := h
  obtain ⟨A,B,C,D,hA,hB,hC,hD,k⟩ := factors hF
  let i₀ : Label u := 0
  let a₀ : Label v := 0
  let L : Table X ℚ u v := fun x i b => A (setFour i i₀ a₀ b,x)
  let M : Table X ℚ u v := fun x i a => B (setFour i i₀ a a₀,x)
  let N : Table X ℚ u v := fun x j a => C (setFour i₀ j a a₀,x)
  let R : Table X ℚ u v := fun x j b => D (setFour i₀ j a₀ b,x)
  have l : Local P 0 L := fun _ _ _ _ h => hA _ _ ⟨Q.refl _ _,h⟩
  have m : Local P 1 M := fun _ _ _ _ h => hB _ _ ⟨Q.refl _ _,h⟩
  have n : Local P 2 N := fun _ _ _ _ h => hC _ _ ⟨Q.refl _ _,h⟩
  have r : Local P 3 R := fun _ _ _ _ h => hD _ _ ⟨Q.refl _ _,h⟩
  apply rational l m n r
  intro x
  have t : (f x:ℚ) = ∑ i, ∑ j, ∑ a, ∑ b, F (setFour i j a b,x) :=
    (e x).trans (collapse (fun t : Wires u v => F (t,x)))
  rw [t,value]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [k]
  have a1 : A (setFour i j a b,x) = L x i b := by
    apply hA
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  have a2 : B (setFour i j a b,x) = M x i a := by
    apply hB
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  have a3 : C (setFour i j a b,x) = N x j a := by
    apply hC
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  have a4 : D (setFour i j a b,x) = R x j b := by
    apply hD
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  rw [a1,a2,a3,a4]

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

def edge (s t : Site) := Tile.edge s t (Fin 2)

set_option maxHeartbeats 4000000 in
lemma powered (s t : Site) (w : ℕ) :
    edge s t ^ w = Tile.make (Pack.line s t (Label w)) := by
  change Tile.edge s t (Fin 2) ^ w = Tile.edge s t (Label w)
  rw [Tile.edge_diag,Tile.edge_diag,Tile.diag_power]
  apply Tile.diag_eq
  exact Fintype.equivOfCardEq (by simp [Label])

def cross := edge 0 2 * edge 1 3
def horiz := edge 0 1 * edge 2 3
def vert := edge 1 2 * edge 0 3
def offers := alt (just horiz) (just vert)
abbrev target (w : ℕ) := pair 0 2 1 3 w

set_option maxHeartbeats 4000000 in
lemma cross_power (w : ℕ) : cross ^ w = Tile.make (target w) := by
  rw [cross,mul_pow,powered,powered]
  rfl

set_option maxHeartbeats 4000000 in
lemma sources (u v : ℕ) : horiz ^ u * vert ^ v = Tile.make (supply u v) := by
  rw [horiz,vert,mul_pow,mul_pow,powered,powered,powered,powered]
  rfl

set_option maxHeartbeats 4000000 in
lemma built {x : Tile Site} (h : x ∈ (offers^w).val) :
    ∃ u v : ℕ, u+v=w ∧ x = horiz ^ u * vert ^ v := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at h
    exact ⟨0,0,rfl,by rw [Finset.mem_singleton.mp h,pow_zero,pow_zero,mul_one]⟩
  | succ w ih =>
    rw [pow_succ] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := Menu.mem_mul.mp h
    obtain ⟨u,v,e,rfl⟩ := ih hx
    simp only [offers,alt_val,just_val,Finset.mem_union,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact ⟨u+1,v,by omega,by rw [pow_succ];ac_rfl⟩
    exact ⟨u,v+1,by omega,by rw [pow_succ,mul_assoc]⟩

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}
variable {x : Tile Site} {D : Finset (ℕ × Tile Site)}

set_option maxHeartbeats 4000000 in
lemma certificate (h : Gives (offers^n) x) : ∃ c : ℕ, Supported x n c := by
  obtain ⟨y,h,g⟩ := h
  obtain ⟨u,v,rfl,rfl⟩ := built h
  rw [sources,← Tile.make_read x] at g
  have a := Tile.make_le.mp g
  exact from_supply (P:=x.read.B) (f:=x.read.x) a

set_option maxHeartbeats 4000000 in
theorem network (h : Valid D offers) : ∃ c : ℕ,
    ∀ {n : ℕ} {X : Type} [Finite X] {P : Board Site X} {f : X → ℤ}, Outputs D n P f → Has P f n (c*n) := by
  choose d e using fun t : ↥D => certificate (h _ t.2).2
  let c := Finset.univ.sup d
  have u (t : ↥D) : d t ≤ c := Finset.le_sup (f:=d) (Finset.mem_univ t)
  have b (t) (ht : t ∈ D) : Supported t.2 t.1 (c*t.1) := by
    have r := (u ⟨t,ht⟩).trans (Nat.le_mul_of_pos_right c (h t ht).1)
    exact Has.mono (e ⟨t,ht⟩) r
  exact ⟨c,fun {_ _ _ _ _} u => outputs b u⟩

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

set_option maxHeartbeats 4000000 in
lemma price (p : Tariff Site) (s t : Site) : p.tile (edge s t) = p.gap s t * log 2 :=
  p.edge_width _ _

set_option maxHeartbeats 4000000 in
lemma simulated (h : ¬ NonTree) : Sim (just cross) offers := by
  apply Compare.sim
  apply compare_of_prices
  intro p hp
  let q := Tariff.fromPrice hp
  have k : ¬ BadFour q 0 1 2 3 := fun e => h ⟨_,q,_,_,_,_,e⟩
  unfold BadFour at k
  have m := mul_le_mul_of_nonneg_right (le_of_not_gt k) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [max_mul_of_nonneg _ _ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    q.gap_swap 0 3,q.gap_swap 2 1] at m
  change q.tile cross ≤ q offers
  rw [cross,offers,horiz,vert,q.either]
  change _ ≤ max (q.tile (edge 0 1 * edge 2 3)) (q.tile (edge 1 2 * edge 0 3))
  simp only [q.tile_mul,price]
  rw [q.gap_swap 0 3,add_comm (q.gap 1 2 * log 2)]
  simpa only [add_mul] using m

set_option maxHeartbeats 4000000 in
lemma offered (h : ¬ NonTree) (ε : ℝ) (hε : 0 < ε) (a : ℕ) :
    ∃ D, Valid D offers ∧ ∃ b, ∀ᶠ n : ℕ in atTop,
      Approx D n (target n).B (target n).x (a*n) (b*n) (exp (ε*n)) := by
  let E : Finset (ℕ × Tile Site) := {(1,cross)}
  have he : Valid E (just cross) := by
    intro d k
    rw [Finset.mem_singleton.mp k]
    simp
  obtain ⟨D,u,b,r⟩ := simulated h E he ε hε a
  refine ⟨D,u,b,?_⟩
  filter_upwards [r] with n hn
  apply hn
  rw [outputs_pack,← cross_power]
  have m := (Word.take (D:=E) (Finset.mem_singleton_self (1,cross))).power n
  rwa [Nat.mul_one] at m

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u+v=w
  A : Table (Label w) ℤ u v
  B : Table (Label w) ℤ u v
  C : Table (Label w) ℤ u v
  D : Table (Label w) ℤ u v
  denom : ℕ

def Term.small (t : Term w) (h : ℕ) := t.denom ≤ h ∧
    Fits t.A h ∧ Fits t.B h ∧ Fits t.C h ∧ Fits t.D h

def Term.total (t : Term w) (x : Duo w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b, t.A x.1.1 i b * t.B x.2.1 i a * t.C x.1.2 j a * t.D x.2.2 j b

def Term.read (t : Term w) (x : Duo w) : ℝ := (t.total x:ℝ)/box t.denom
def demand (x : Duo w) : ℝ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0

def Resolves (w a d c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Term w),
    Fintype.card I ≤ 2^(w/d) ∧ (∀ i, (t i).small (c*w)) ∧
      ∀ x, Close (a*w) (demand x) (∑ i, (t i).read x)

def Crossing := ∀ a d : ℕ, 0 < d → ∃ c, ∀ᶠ w in atTop, Resolves w a d c

set_option maxHeartbeats 4000000 in
lemma Term.small.mono {t : Term w} (h : t.small c) (e : c ≤ b) : t.small b :=
  ⟨h.1.trans e,h.2.1.mono e,h.2.2.1.mono e,h.2.2.2.1.mono e,h.2.2.2.2.mono e⟩

set_option maxHeartbeats 4000000 in
lemma demand_eq (x : Duo w) : demand x = ((target w).x x : ℝ) := by
  change demand x = ((wire (Label w) ℤ x.1 * wire (Label w) ℤ x.2 : ℤ) : ℝ)
  simp only [wire,demand,ite_mul,one_mul,zero_mul,← ite_and]
  split <;> simp

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {A B C D : Table (Duo w) ℤ u v}

abbrev ports (w : ℕ) : Board Site (Duo w) :=
  (Board.wire 0 2 (Label w)).prod (Board.wire 1 3 (Label w))

def pin (r : Label w) : Duo w := ((r,r),(r,r))
def view (A : Table (Duo w) ℤ u v) : Table (Label w) ℤ u v := fun r => A (pin r)

def make (k : u+v=w) (A B C D : Table (Duo w) ℤ u v) (z : ℤ) (n : ℕ) : Term w :=
  ⟨u,v,k,fun x i j => z * view A x i j,view B,view C,view D,n⟩

set_option maxHeartbeats 4000000 in
lemma make_bound (k : u+v=w) (a : Fits A c) (b : Fits B c) (f : Fits C c) (g : Fits D c)
    {z : ℤ} (hz : |(z:ℝ)| ≤ box (n+n)) :
    (make k A B C D z n).small (n+n+c) := by
  have h {T : Table (Duo w) ℤ u v} (t : Fits T c) : Fits (view T) (n+n+c) :=
    fun x i j => t.mono (Nat.le_add_left ..) (pin x) i j
  refine ⟨Nat.le_trans (Nat.le_add_left n n) (Nat.le_add_right _ _),?_,h b,h f,h g⟩
  intro x i j
  change |((z*view A x i j:ℤ):ℝ)| ≤ _
  rw [Int.cast_mul,abs_mul,Dyad.add]
  exact mul_le_mul hz (a (pin x) _ _) (abs_nonneg _) (pos _).le

set_option maxHeartbeats 4000000 in
lemma make_value (k : u+v=w) (a : Local (ports w) 0 A) (b : Local (ports w) 1 B)
    (f : Local (ports w) 2 C) (g : Local (ports w) 3 D)
    (z : ℤ) (n : ℕ) (x : Duo w) : (make k A B C D z n).total x = z*value A B C D x := by
  have l : (ports w).rel 0 (pin x.1.1) x := by simp [ports,Board.wire,pin,Site]
  have r : (ports w).rel 1 (pin x.2.1) x := by simp [ports,Board.wire,pin,Site]
  have m : (ports w).rel 2 (pin x.1.2) x := by simp [ports,Board.wire,pin,Site]
  have h : (ports w).rel 3 (pin x.2.2) x := by simp [ports,Board.wire,pin,Site]
  simp only [Term.total,make,view,value,Finset.mul_sum]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  have ea (i j) : A (pin x.1.1) i j = A x i j := a i j _ _ l
  have eb (i j) : B (pin x.2.1) i j = B x i j := b i j _ _ r
  have ec (i j) : C (pin x.1.2) i j = C x i j := f i j _ _ m
  have ed (i j) : D (pin x.2.2) i j = D x i j := g i j _ _ h
  rw [ea,eb,ec,ed]
  ring

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

set_option maxHeartbeats 4000000 in
lemma reading {f : Duo w → ℤ} {d : ℕ} {s : ℝ} (a : Has (ports w) f w c)
    (h : ∀ x, |(f x:ℝ)| ≤ box d) (hs : |s| ≤ box b) (hn : m+c+d+b+1 ≤ n) :
    ∃ t : Term w, t.small (n+n+c) ∧ ∀ x : Duo w, Close m (s*(f x:ℝ)) (t.read x) := by
  obtain ⟨u,v,k,l,p,q,A,B,C,D,h₁,h₂,h₃,h₄,a₁,a₂,a₃,a₄,four⟩ := a
  obtain ⟨z,g,r⟩ := cleared_coefficient hs p q hn
  refine ⟨make k A B C D z n,make_bound k a₁ a₂ a₃ a₄ g,fun x => ?_⟩
  rw [Term.read,make_value k h₁ h₂ h₃ h₄,← four,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
  exact r _ (h x)

set_option maxHeartbeats 4000000 in
lemma rate (d : ℕ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w : ℕ in atTop, exp (ε*w) ≤ box (w/d) := by
  have d' : (0:ℝ) < d := by exact_mod_cast hd
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨log 2/(2*d),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*d)] with w h
  rw [← Dyad.expo,Real.exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have j : w ≤ w/d*d + d := by
    have := Nat.mod_add_div w d
    have := Nat.mod_lt w hd
    rw [Nat.mul_comm (w/d) d]
    omega
  have k : (w:ℝ) ≤ 2*((w/d:ℕ):ℝ)*d := by
    exact_mod_cast (show w ≤ 2*(w/d)*d by rw [Nat.mul_assoc]; omega)
  linarith only [mul_le_mul_of_nonneg_left k l.le]

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

set_option maxHeartbeats 4000000 in
theorem crossing (h : ¬ NonTree) : Crossing := by
  intro a d hd
  obtain ⟨ε,hε,le⟩ := rate d hd
  obtain ⟨D,e,b,r⟩ := offered h ε hε (a+1)
  obtain ⟨c,hc⟩ := network e
  obtain ⟨k,hk⟩ := e.output_bound
  let N := a + 3 + c + k + b
  refine ⟨N+N+c,?_⟩
  filter_upwards [r,le,eventually_gt_atTop 0] with w g l hw
  obtain ⟨I,i,u,f,j,m,s,t⟩ := g
  have j' := j.trans l
  have u₀ : (Fintype.card I:ℝ) ≤ box w := j'.trans (Dyad.mono (Nat.div_le_self ..))
  have j₀ : Fintype.card I ≤ 2 ^ (w/d) := by unfold box at j';exact_mod_cast j'
  have bound : a*w+1+w+c*w+k*w+b*w+1 ≤ N*w := by
    unfold N
    simp only [Nat.add_mul]
    omega
  have ex (i : I) : ∃ x : Term w, x.small (N*w+N*w+c*w) ∧
      ∀ z : Duo w, Close (a*w+1+w) (u i*(f i z:ℝ)) (x.read z) :=
    reading (w := w) (f := f i) (hc (s i)) (hk (s i)) (m i).1 bound
  choose T small eT using ex
  refine ⟨I,i,T,j₀,fun i => by rw [Nat.add_mul,Nat.add_mul];exact small i,?_⟩
  intro z
  rw [demand_eq]
  have h₀ := sum_bound (x:=fun i => u i*(f i z:ℝ)) (y:=fun i => (T i).read z) u₀
    (fun i => eT i z)
  have h₁ : a*w+1 ≤ (a+1)*w := by rw [Nat.add_mul,one_mul];omega
  exact merge le_rfl ((t z).mono h₁) h₀

set_option maxHeartbeats 4000000 in
theorem non_tree (h : ¬ Crossing) : NonTree := by
  by_contra g
  exact h (crossing g)

end
end Ledger.Square
end

section
noncomputable section
open Filter

namespace SumProductProof

namespace Crossing

abbrev Label (w : ℕ) := Fin (2 ^ w)

abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ

structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ

def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b

def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))

end Crossing

open Crossing

def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq : ∀ i, B i = 2^(i*T)
  T_pos : 0 < T

namespace Scale
variable (s : Scale)
def ofNat (t : ℕ) (h : 0 < t) : Scale := ⟨t,fun i => 2^(i*t),fun _ => rfl,h⟩
abbrev L := s.B 10000
def N := 2 ^ s.L
abbrev D := s.N ^ 2

set_option maxHeartbeats 4000000 in
lemma B_zero : s.B 0 = 1 := by simp [s.B_eq]
set_option maxHeartbeats 4000000 in
lemma B_one : s.B 1 = 2^s.T := by simp [s.B_eq]
set_option maxHeartbeats 4000000 in
lemma B_pos (i : ℕ) : 0 < s.B i := by rw [s.B_eq]; positivity
set_option maxHeartbeats 4000000 in
lemma B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq,s.B_eq,s.B_eq,add_mul,pow_add]
set_option maxHeartbeats 4000000 in
lemma B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq,s.B_eq,← pow_mul,mul_right_comm]
set_option maxHeartbeats 4000000 in
lemma B_strictMono : StrictMono s.B := by
  intro i j a
  rw [s.B_eq,s.B_eq]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right a s.T_pos)
set_option maxHeartbeats 4000000 in
lemma B_mono : Monotone s.B := s.B_strictMono.monotone
set_option maxHeartbeats 4000000 in
lemma L_pos : 0 < s.L := s.B_pos _
set_option maxHeartbeats 4000000 in
lemma N_pos : 0 < s.N := Nat.pow_pos (by decide)
set_option maxHeartbeats 4000000 in
lemma T_lt : s.T < s.B 1 := by rw [s.B_one]; exact Nat.lt_two_pow_self
set_option maxHeartbeats 4000000 in
lemma B_le_N {i : ℕ} (a : i ≤ s.T) : s.B i < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  have h := (Nat.mul_le_mul_right s.T a).trans_lt (Nat.mul_self_lt_mul_self s.T_lt)
  rw [← s.B_add] at h
  exact h.trans_le (s.B_mono (by decide))
set_option maxHeartbeats 4000000 in
lemma T_lt_L : s.T < s.L := s.T_lt.trans_le (s.B_mono (by decide))

open Filter
abbrev large : Filter Scale := comap Scale.T atTop
set_option maxHeartbeats 4000000 in
lemma large_T (i : ℕ) : ∀ᶠ s in large, i ≤ s.T :=
  eventually_comap.mpr ((eventually_ge_atTop i).mono fun _ h _ e => e.symm ▸ h)
set_option maxHeartbeats 4000000 in
lemma large_B (i : ℕ) : ∀ᶠ s in large, i ≤ s.B 1 :=
  (large_T i).mono fun s a => a.trans s.T_lt.le
set_option maxHeartbeats 4000000 in
lemma threshold {P : Scale → Prop} (h : ∀ᶠ s in large, P s) :
    ∃ t, ∀ s : Scale, t ≤ s.T → P s := by
  obtain ⟨t,a⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨t,fun s u => a _ u s rfl⟩
set_option maxHeartbeats 4000000 in
lemma by_nat {P : Scale → Prop} (h : ∀ᶠ s in large, P s) :
    ∀ᶠ t : ℕ in atTop, ∃ s : Scale, s.T = t ∧ P s := by
  obtain ⟨u,g⟩ := threshold h
  filter_upwards [eventually_ge_atTop u,eventually_gt_atTop 0] with t a b
  exact ⟨ofNat t b,rfl,g _ a⟩
end Scale

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

def peak : ℕ := 10000 * 10^10
def gap : ℕ := 10000 * 10^6

namespace Scale

variable (s : Scale)
abbrev n := s.B peak
abbrev pid := Fin s.L → Bool
abbrev Input := s.pid → Bool
abbrev Pin := Fin (s.D + 1)
abbrev Cables := Fin s.L → Fin s.n → Bool
abbrev Header := s.pid × Bool × s.Pin
abbrev Invoc := s.Header × s.Cables

def neighbor (p : s.pid) (a : Fin s.L) : s.pid :=
  fun j => if j = a then !(p a) else p j

set_option maxHeartbeats 4000000 in
lemma neighbor_neighbor (p : s.pid) (a : Fin s.L) :
    s.neighbor (s.neighbor p a) a = p := by
  funext j
  by_cases h : j = a <;> simp [neighbor,h]

def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p a j, c p a j = c (s.neighbor p a) a j.rev

abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}

set_option maxHeartbeats 4000000 in
lemma pid_card : Fintype.card s.pid = s.N := by simp [pid,N]

end Scale

abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host
variable {s : Scale} (F : Host s)

def run (u : s.Invoc) : ℤ := F u.1.1 u.1.2.1 u.1.2.2 u.2

def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)

def val (x : s.Input) : ℝ := ∑ i : s.Pin, (2 : ℝ)^(-(i.val : ℤ)) * F.pinCounts x i

end Host

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace Multiset

open Function
variable {I J X Y : Type*}

def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

set_option maxHeartbeats 4000000 in
lemma tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  unfold tab
  congr!

set_option maxHeartbeats 4000000 in
lemma tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def,Finset.sum_eq_multiset_sum,← sum_map_singleton (Finset.univ.val.map f),map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl
set_option maxHeartbeats 4000000 in
lemma sum_tab [Fintype I] [AddCommMonoid X] (f : I → X) : (tab f).sum = ∑ i, f i := by
  rw [tab_def]; rfl
set_option maxHeartbeats 4000000 in
lemma bind_tab [Fintype I] (f : I → X) (u : X → Multiset Y) :
    (tab f).bind u = ∑ i, u (f i) := by rw [tab_def,bind_map]; rfl

variable [Finite I] [Finite J]

@[simp] lemma map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..
@[simp] lemma mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by simp [tab]
@[simp] lemma card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let _ := Fintype.ofFinite I
  simp [tab_def,Nat.card_eq_fintype_card]
set_option maxHeartbeats 4000000 in
lemma nodup_tab {f : I → X} : Nodup (tab f) ↔ Injective f := by
  let _ := Fintype.ofFinite I
  simp [tab_def,nodup_map_iff_inj_on Finset.univ.nodup,Injective]

set_option maxHeartbeats 4000000 in
lemma count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let _ := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a:=x)]
  rfl
set_option maxHeartbeats 4000000 in
lemma filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let _ := Fintype.ofFinite I
  rw [tab_def,tab_def,filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

end Multiset

end
end

section
noncomputable section
open Classical
namespace Multiset

open Function
variable {I J X Y : Type*}

variable [Finite I] [Finite J]
set_option maxHeartbeats 4000000 in
lemma tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  rw [tab_eq_sum,tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

set_option maxHeartbeats 4000000 in
lemma tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    have card (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} :=
      (count_tab f x).symm.trans ((congrArg (count x) h).trans (count_tab g x))
    let e x := Classical.choice (Finite.card_eq.mp (card x))
    exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  rintro ⟨e,he⟩
  rw [funext he]
  exact tab_reindex e g

universe u
set_option maxHeartbeats 4000000 in
lemma exists_tab {A : Type u} (m : Multiset A) :
    ∃ (J : Type u) (_ : Fintype J) (f : J → A), tab f = m :=
  ⟨m,inferInstance,(fun a => ↑a),by rw [tab_def]; exact m.map_univ_coe⟩

set_option maxHeartbeats 4000000 in
lemma exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J,_,g,rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨g ∘ e,tab_reindex e g,fun i => (he i).symm⟩

set_option maxHeartbeats 4000000 in
lemma tab_ext {f : I → X} (inj : Injective f) {p : Y → X} {g h : I → Y}
    (a : ∀ i, p (g i) = f i) (b : ∀ i, p (h i) = f i) (e : tab g = tab h) : g = h := by
  obtain ⟨q,hq⟩ := tab_eq_iff.mp e
  funext i
  have fixed : q i = i := inj (by rw [← b,← hq,a])
  rw [hq,fixed]

set_option maxHeartbeats 4000000 in
lemma tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let _ := Fintype.ofFinite I
  let _ : ∀ i, Fintype (K i) := fun _ => Fintype.ofFinite _
  rw [tab_eq_sum,sum_tab,Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

set_option maxHeartbeats 4000000 in
lemma tab_prod (f : I × J → X) : tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  rw [tab_eq_sum,sum_tab,Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

end Multiset

end
end

section
noncomputable section
open Classical
namespace Multiset

open Function
variable {I J X Y : Type*}

set_option maxHeartbeats 4000000 in
lemma tab_involutive [Finite I] {s : X → X} (hs : Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  let fiber x := {i // f i = x}
  have equal (x) : Nat.card (fiber x) = Nat.card (fiber (s x)) := by
    change Nat.card {i // f i = x} = Nat.card {i // f i = s x}
    rw [← count_tab f (s x),h,count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => hs.injective.eq_iff.symm)
  let idx := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin (fiber x))
  let rev (z : Σ x, Fin (Nat.card (fiber x))) : Σ x, Fin (Nat.card (fiber x)) :=
    ⟨s z.1,Fin.cast (equal z.1) z.2⟩
  have inv : Involutive rev := by
    rintro ⟨x,j⟩
    refine Sigma.ext (hs x) ?_
    exact (Fin.heq_ext_iff (congrArg (fun a => Nat.card (fiber a)) (hs x))).mpr rfl
  let g i := idx.symm (rev (idx i))
  have cancel (i) : idx (g i) = rev (idx i) := idx.apply_symm_apply _
  refine ⟨g,fun i => idx.injective ?_,fun i => ?_⟩
  · rw [cancel,cancel,inv]
  exact congrArg Sigma.fst (cancel i)

end Multiset

end
end

section
noncomputable section
open Classical
namespace SumProductProof

abbrev Port := Fin 4
abbrev Dart (V : Type) := V × Port
variable {V W I : Type}

abbrev onDart (f : V → W) (x : Dart V) : Dart W := (f x.1,x.2)

structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip

set_option maxHeartbeats 4000000 in
lemma Map.ext {V : Type} {a b : Map V} (h0 : a.flip = b.flip) : a = b := by
  cases a; cases b; simp_all

namespace Map

variable {G : Map V} {u v z : V}

@[simp] theorem flip_flip (G : Map V) (d : Dart V) : G.flip (G.flip d) = d :=
  G.involutive _

def Adj (G : Map V) (x y : V) : Prop := ∃ i, (G.flip (x,i)).1 = y
def Reach (G : Map V) := Relation.ReflTransGen G.Adj
def Preconn (G : Map V) : Prop := ∀ x y, G.Reach x y

set_option maxHeartbeats 4000000 in
theorem adj_flip (G : Map V) (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2,rfl⟩

set_option maxHeartbeats 4000000 in
theorem Adj.symm (h : G.Adj u v) : G.Adj v u := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨(G.flip (u,i)).2,congrArg Prod.fst (G.involutive (u,i))⟩

set_option maxHeartbeats 4000000 in
theorem Reach.refl (v : V) : G.Reach v v := Relation.ReflTransGen.refl
@[simp] theorem reach_refl (G : Map V) (v : V) : G.Reach v v := .refl v

set_option maxHeartbeats 4000000 in
theorem Adj.reach (h : G.Adj u v) : G.Reach u v := Relation.ReflTransGen.single h
set_option maxHeartbeats 4000000 in
theorem reach_flip (G : Map V) (x : Dart V) : G.Reach x.1 (G.flip x).1 := (G.adj_flip x).reach

set_option maxHeartbeats 4000000 in
theorem Reach.trans (h : G.Reach u v) (k : G.Reach v z) : G.Reach u z :=
  Relation.ReflTransGen.trans h k

set_option maxHeartbeats 4000000 in
theorem Reach.induct (h : G.Reach u v) {P : V → Prop} (hu : P u)
    (step : ∀ y i, P y → P (G.flip (y,i)).1) : P v := by
  induction h with
  | refl => exact hu
  | tail _ e ih => obtain ⟨i,rfl⟩ := e; exact step _ i ih

set_option maxHeartbeats 4000000 in
theorem Reach.symm (h : G.Reach u v) : G.Reach v u := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact e.symm.reach.trans ih

set_option maxHeartbeats 4000000 in
theorem Reach.map (h : G.Reach u v) {H : Map W} (f : V → W)
    (hf : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) : H.Reach (f u) (f v) := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => obtain ⟨i,rfl⟩ := e; exact ih.trans (hf (_,i))

def rename (G : Map V) (e : V ≃ W) : Map W :=
  ⟨fun d => onDart e (G.flip (onDart e.symm d)),fun d => by simp [onDart]⟩

set_option maxHeartbeats 4000000 in
theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (onDart e.symm d)) := rfl

set_option maxHeartbeats 4000000 in
theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1,d.2) = onDart e (G.flip d) := by
  simp [rename_flip,onDart]

set_option maxHeartbeats 4000000 in
theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  have t := (h (e.symm x) (e.symm y)).map (H:=G.rename e) e (by
    intro d
    have a := (G.rename e).reach_flip (e d.1,d.2)
    rw [rename_flip_apply G e d] at a
    exact a)
  simpa using t

end Map

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {V W α β : Type}

structure Env (α : Type) where
  self : α
  nbr : Port → α × Port

set_option maxHeartbeats 4000000 in
lemma Env.ext {α : Type} {a b : Env α} (h0 : a.self = b.self) (h1 : a.nbr = b.nbr) : a = b := by
  cases a; cases b; simp_all

namespace Env

def map (f : α → β) (e : Env α) : Env β := ⟨f e.self,onDart f ∘ e.nbr⟩

@[simp] lemma self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl
@[simp] lemma nbr_map (f : α → β) (e : Env α) (i) :
    (e.map f).nbr i = (f (e.nbr i).1,(e.nbr i).2) := rfl

def equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self,e.nbr)
  invFun e := ⟨e.1,e.2⟩

instance [Finite α] : Finite (Env α) := Finite.of_equiv _ equiv.symm

set_option maxHeartbeats 4000000 in
lemma card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv,Nat.card_prod,Nat.card_fun,Nat.card_prod,Nat.card_fin]

end Env

namespace Map

variable (G : Map V) (l : V → α) (v : V)

def env : Env α := ⟨l v,fun i => onDart l (G.flip (v,i))⟩

@[simp] lemma env_self : (G.env l v).self = l v := rfl
@[simp] lemma env_nbr (i) : (G.env l v).nbr i =
    (l (G.flip (v,i)).1,(G.flip (v,i)).2) := rfl
set_option maxHeartbeats 4000000 in
lemma env_map (f : α → β) (x : V) :
    (G.env l x).map f = G.env (fun v => f (l v)) x := rfl

set_option maxHeartbeats 4000000 in
lemma rename_env (e : V ≃ W) (L : W → α) (x : V) :
    (G.rename e).env L (e x) = G.env (L ∘ e) x := by
  refine Env.ext ?_ ?_
  · rfl
  · funext i; simp [rename_flip,onDart]

set_option maxHeartbeats 4000000 in
lemma Reach.const {G : Map V} {x y} (a : G.Reach x y)
    (f : V → α) (e : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  a.induct (P := fun z => f x = f z) rfl fun v i h => h.trans (e (v,i))

end Map

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

abbrev Socket (K : Type*) := K × K
variable {K K' X : Type*} {V W : Type}

def InBal (u : Multiset (Socket K)) := u.map Prod.swap = u
def sockets (sock : X → Port → Socket K) (m : Multiset X) :=
  m.bind fun a => Multiset.tab (sock a)
def Bal (sock : X → Port → Socket K) (m : Multiset X) := InBal (sockets sock m)
abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V) := sock (f d.1) d.2
def Map.Match (G : Map V) (s : Dart V → Socket K) := ∀ d, s (G.flip d) = (s d).swap

@[simp] lemma inBal_zero : InBal (0 : Multiset (Socket K)) := rfl
set_option maxHeartbeats 4000000 in
lemma InBal.add {u v : Multiset (Socket K)} (h : InBal u) (a : InBal v) : InBal (u+v) := by
  rw [InBal,Multiset.map_add,h,a]

set_option maxHeartbeats 4000000 in
lemma inBal_count [DecidableEq K] {u : Multiset (Socket K)} :
    InBal u ↔ ∀ k, u.count k.swap = u.count k := by
  rw [InBal,Multiset.ext]
  have e (k : Socket K) : (u.map Prod.swap).count k = u.count k.swap := by
    simpa using Multiset.count_map_eq_count' Prod.swap u Prod.swap_injective k.swap
  simp only [e]

set_option maxHeartbeats 4000000 in
lemma inBal_map {u : Multiset (Socket K)} (f : Socket K → Socket K')
    (h : ∀ k, f k.swap = (f k).swap) (inj : Function.Injective f) :
    InBal (u.map f) ↔ InBal u := by
  have e : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (h k).symm
  rw [InBal,Multiset.map_map,e,← Multiset.map_map]
  exact (Multiset.map_injective inj).eq_iff
set_option maxHeartbeats 4000000 in
lemma InBal.map {u : Multiset (Socket K)} (a : InBal u) (f : Socket K → Socket K')
    (h : ∀ k, f k.swap = (f k).swap) : InBal (u.map f) := by
  rw [InBal,Multiset.map_map,show Prod.swap ∘ f = f ∘ Prod.swap from funext fun k =>
    (h k).symm,← Multiset.map_map,a]

set_option maxHeartbeats 4000000 in
lemma InBal.filter {u : Multiset (Socket K)} (a : InBal u)
    (p : Socket K → Prop) [DecidablePred p] (h : ∀ k, p k.swap ↔ p k) :
    InBal (u.filter p) := by
  rw [InBal]
  conv_rhs => rw [← show u.map Prod.swap = u from a,Multiset.filter_map]
  exact congrArg _ (Multiset.filter_congr (p:=p) (q:=p ∘ Prod.swap) fun k _ => (h k).symm)

set_option maxHeartbeats 4000000 in
lemma inBal_tab {I : Type*} [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ f : I → I, Function.Involutive f ∧ ∀ i, p (f i) = (p i).swap := by
  rw [InBal,Multiset.map_tab]
  refine ⟨fun h => Multiset.tab_involutive Prod.swap_swap h.symm,?_⟩
  rintro ⟨f,h,e⟩
  exact Multiset.tab_eq_iff.mpr ⟨h.toPerm,fun i => (e i).symm⟩

set_option maxHeartbeats 4000000 in
lemma sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets,Multiset.bind,Multiset.map_tab,Multiset.tab_prod (onPorts sock f)]
  rfl

set_option maxHeartbeats 4000000 in
lemma bal_tab [Finite V] {sock : X → Port → Socket K} {f : V → X} :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match (onPorts sock f) := by
  rw [Bal,sockets_tab,inBal_tab]
  exact ⟨fun ⟨g,h,e⟩ => ⟨⟨g,h⟩,e⟩,fun ⟨G,e⟩ => ⟨_,G.involutive,e⟩⟩

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V I : Type} (G : Map V)

def induce (p : V → Prop) : Map (Subtype p) where
  flip d := if h : p (G.flip (d.1,d.2)).1 then
      (⟨(G.flip (d.1,d.2)).1,h⟩,(G.flip (d.1,d.2)).2)
    else d
  involutive := by
    rintro ⟨⟨x,hx⟩,i⟩
    by_cases h : p (G.flip (x,i)).1 <;> simp [h,hx]

set_option maxHeartbeats 4000000 in
lemma induce_flip_of_pos (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1,d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1,d.2)).1,h⟩,(G.flip (d.1,d.2)).2) := by
  simp [induce,h]

set_option maxHeartbeats 4000000 in
lemma induce_flip_of_neg (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1,d.2)).1) : (G.induce p).flip d = d := by simp [induce,h]

def Part (p : V → I) := ∀ i, (G.induce (p · = i)).Preconn

set_option maxHeartbeats 4000000 in
lemma flood {G : Map V} {p q : V → Prop} (a : (G.induce p).Preconn)
    (h : ∀ v, p v → q v) {x y : Subtype q} (hx : p x) (hy : p y) :
    (G.induce q).Reach x y := by
  let f : Subtype p → Subtype q := fun x => ⟨x,h _ x.property⟩
  refine (a ⟨x,hx⟩ ⟨y,hy⟩).map f ?_
  intro d
  by_cases e : p (G.flip (d.1,d.2)).1
  · rw [G.induce_flip_of_pos p d e]
    have edge := (G.induce q).reach_flip (f d.1,d.2)
    rw [G.induce_flip_of_pos q _ (h _ e)] at edge
    exact edge
  rw [G.induce_flip_of_neg p d e]; exact Relation.ReflTransGen.refl

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V I : Type} (G : Map V) (p : V → I)

def arcs (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2

@[simp] lemma mem_arcs (s : Finset I) (z : I × I) : z ∈ G.arcs p s ↔
    z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs,and_assoc]

set_option maxHeartbeats 4000000 in
lemma arc_swap {s : Finset I} {i j} (h : (i,j) ∈ G.arcs p s) : (j,i) ∈ G.arcs p s := by
  obtain ⟨a,b,n,d,e,f⟩ := (G.mem_arcs p ..).mp h
  exact (G.mem_arcs p ..).mpr ⟨b,a,n.symm,G.flip d,f,by rw [flip_flip,e]⟩

def Sparse (k : ℕ) := ∀ {J : Type} [Finite J] (r : V → J), G.Part r →
    ∀ s, (G.arcs r s).card ≤ 6*s.card + 12*k

def cross : ℕ := Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}

set_option maxHeartbeats 4000000 in
lemma cross_le [Finite V] : G.cross p ≤ 4*Nat.card V := by
  have a : G.cross p ≤ Nat.card (Dart V) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rwa [Nat.card_prod,Nat.card_fin,mul_comm] at a

set_option maxHeartbeats 4000000 in
lemma card_range_le_cross_add_one [Finite V] (h : G.Preconn) (key : V → I) :
    Nat.card (Set.range key) ≤ G.cross key + 1 := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    apply (Nat.card_le_card_of_surjective (Set.rangeFactorization key)
      Set.rangeFactorization_surjective).trans
    simp
  | inr ne =>
    let v : V := Classical.choice ne
    let D := {d : Dart V // key d.1 ≠ key (G.flip d).1}
    let f (u : Option D) := Set.rangeFactorization key (u.elim v fun d => d.val.1)
    have onto : Function.Surjective f := by
      rintro ⟨_,y,rfl⟩
      refine (h v y).induct (P:=fun z => ∃ i, f i = Set.rangeFactorization key z) ⟨none,rfl⟩ ?_
      rintro z i ⟨a,ha⟩
      by_cases e : key z = key (G.flip (z,i)).1
      · exact ⟨a,ha.trans (Subtype.ext e)⟩
      exact ⟨some ⟨G.flip (z,i),by simpa using Ne.symm e⟩,rfl⟩
    simpa [D,cross] using Nat.card_le_card_of_surjective f onto

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

open Finset
variable {V I : Type} {s : Finset I} (G : Map V) (p : V → I)

set_option maxHeartbeats 4000000 in
lemma arc_erase [DecidableEq I] {i j} (h : ∀ a, (i,a) ∈ G.arcs p s → a = j) :
    (G.arcs p s).card ≤ (G.arcs p (s.erase i)).card + 2 := by
  let pair : Finset (I × I) := {(i,j),(j,i)}
  have sub : G.arcs p s ⊆ G.arcs p (s.erase i) ∪ pair := by
    rintro ⟨a,b⟩ e
    by_cases hi : a = i
    · subst a
      exact mem_union_right _ (by simp [pair,h b e])
    by_cases hj : b = i
    · subst b
      exact mem_union_right _ (by simp [pair,h a (G.arc_swap p e)])
    obtain ⟨x,y,z⟩ := (G.mem_arcs p ..).mp e
    exact mem_union_left _ ((G.mem_arcs p ..).mpr
      ⟨mem_erase.mpr ⟨hi,x⟩,mem_erase.mpr ⟨hj,y⟩,z⟩)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  exact (card_insert_le (i,j) {(j,i)}).trans (by simp)

set_option maxHeartbeats 4000000 in
lemma little_neighbor {i : I} (l : List I) (h : (∀ j, j ∈ l ↔ (i,j) ∈ G.arcs p s))
    (b : ¬2 ≤ l.length) : ∃ j, ∀ a, (i,a) ∈ G.arcs p s → a = j := by
  cases l with
  | nil => exact ⟨i,fun a t => by simpa using (h a).mpr t⟩
  | cons j l =>
    have e : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at b;omega)
    exact ⟨j,fun a t => by simpa [e] using (h a).mpr t⟩

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} [Fintype I] (G : Map V) (p : V → I) (s : Finset I)

set_option maxHeartbeats 4000000 in
lemma representatives :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1,p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i,j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  let E := G.arcs p s
  have pick (z : E) : ∃ d, p d.1 = z.val.1 ∧ p (G.flip d).1 = z.val.2 :=
    ((G.mem_arcs p s z.val).mp z.property).2.2.2
  choose w a b using pick
  let rev (z : E) : E := ⟨z.val.swap,G.arc_swap p z.property⟩
  let ord := Fintype.equivFin I
  let r (z : E) := if ord z.val.1 < ord z.val.2 then w z else G.flip (w (rev z))
  have src (z) : p (r z).1 = z.val.1 := by
    unfold r
    split
    · exact a _
    exact b (rev z)
  have sym (z) : G.flip (r z) = r (rev z) := by
    have ne := ord.injective.ne (((G.mem_arcs p s z.val).mp z.property).2.2.1)
    have rr : rev (rev z) = z := rfl
    unfold r
    rcases lt_or_gt_of_ne ne with h|h
    · rw [ite_eq_left h,ite_eq_right (show ¬ord (rev z).val.1 < ord (rev z).val.2
        from h.not_gt),rr]
    rw [ite_eq_right h.not_gt,G.flip_flip,ite_eq_left (show
      ord (rev z).val.1 < ord (rev z).val.2 from h)]
  have tgt (z) : p (G.flip (r z)).1 = z.val.2 := by rw [sym,src];rfl
  refine ⟨fun d => d ∈ Set.range r,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [tgt,src]
    exact z.property
  · rintro _ ⟨z,rfl⟩
    exact ⟨rev z,(sym z).symm⟩
  intro i j h
  let z : E := ⟨(i,j),h⟩
  refine ⟨r z,⟨⟨z,rfl⟩,src z,tgt z⟩,?_⟩
  rintro _ ⟨⟨u,rfl⟩,hu,ku⟩
  rw [src] at hu
  rw [tgt] at ku
  exact congrArg r (Subtype.ext (Prod.ext hu ku))

end SumProductProof.Map.Minor

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V W : Type}

abbrev Plane := ℚ × ℚ

def wedge (a b : Plane) := a.1*b.2 - a.2*b.1

noncomputable def area : List Plane → ℚ
  | [] => 0
  | a :: t => area t + wedge a t.sum

def vertexArea (u : Dart V → Plane) (x : V) :=
  area [u (x,0),u (x,1),u (x,2),u (x,3)]

def totalArea (u : Dart V → Plane) := ∑ᶠ v, vertexArea u v

structure Flow {B : Type} [AddCommGroup B] (G : Map V) (l : List (Dart V))
    (u : Dart V → B) : Prop where
  sum : ∀ v, ∑ i, u (v,i) = 0
  neg : ∀ d, d ∉ l → u (G.flip d) = -u d

def Disk (G : Map V) (l : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow l u → totalArea u = area (l.map u)

set_option maxHeartbeats 4000000 in
theorem wedge_add (a b c : Plane) : wedge a (b+c) = wedge a b + wedge a c := by
  simp [wedge]; ring

set_option maxHeartbeats 4000000 in
theorem add_wedge (a b c : Plane) : wedge (a+b) c = wedge a c + wedge b c := by
  simp [wedge]; ring

set_option maxHeartbeats 4000000 in
theorem wedge_flip (a b : Plane) : wedge a b = -wedge b a := by
  unfold wedge; ring

@[simp] theorem area_cons (p : Plane) (l : List Plane) :
    area (p::l) = area l + wedge p l.sum := rfl

set_option maxHeartbeats 4000000 in
theorem area_append (l r : List Plane) :
    area (l++r) = area l + area r + wedge l.sum r.sum := by
  induction l with
  | nil => simp [area,wedge]
  | cons x l h =>
    rw [List.cons_append,area_cons,area_cons,h,List.sum_cons,List.sum_append,wedge_add,add_wedge]
    abel

set_option maxHeartbeats 4000000 in
theorem area_cons_closed (p : Plane) (t : List Plane) (h : p+t.sum = 0) :
    area (p::t) = area t := by
  rw [area_cons,eq_neg_of_add_eq_zero_right h]
  simp [wedge,mul_comm]

set_option maxHeartbeats 4000000 in
theorem area_insert (a b c : List Plane) {p q : Plane} (h : p = -q)
    (hc : (q::c).sum = 0) :
    area (a++p::b) + area (q::c) = area (a++c++b) := by
  have d : c.sum = p := (eq_neg_of_add_eq_zero_right hc).trans h.symm
  rw [area_cons_closed q c hc,area_append,area_cons,List.sum_cons,List.append_assoc,
    area_append,area_append,List.sum_append,d]
  abel

set_option maxHeartbeats 4000000 in
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v := finsum_eq_sum_of_fintype _

set_option maxHeartbeats 4000000 in
theorem Flow.boundary_sum [Finite V] {G : Map V} {l : List (Dart V)} {u : Dart V → Plane}
    (h : G.Flow l u) (hl : l.Nodup) (hs : ∀ d ∈ l, G.flip d = d) : (l.map u).sum = 0 := by
  let _ := Fintype.ofFinite V
  let e := G.involutive.toPerm
  have a : (∑ d : Dart V, u d) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [h.sum]
  have b : (∑ d, u (G.flip d)) = 0 := (Equiv.sum_comp e u).trans a
  have eq : (∑ d ∈ l.toFinset, (u d + u d)) = 0 := by
    have k : (∑ d, (u d + u (G.flip d))) = 0 := by rw [Finset.sum_add_distrib,a,b,add_zero]
    rw [← k]
    refine (Finset.sum_congr rfl (g:=fun d => u d + u (G.flip d)) ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) ?_)
    · intro d hd
      rw [hs d (List.mem_toFinset.mp hd)]
    intro d _ hd
    rw [h.neg d (mt List.mem_toFinset.mpr hd),add_neg_cancel]
  rw [Finset.sum_add_distrib] at eq
  rw [← List.sum_toFinset _ hl]
  exact Prod.ext (add_self_eq_zero.mp (congrArg Prod.fst eq))
    (add_self_eq_zero.mp (congrArg Prod.snd eq))

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V : Type} {G : Map V}

def OpenLift (G : Map V) (l : List (Dart V)) := ∀ u : List Plane, u.length = l.length →
  u.sum = 0 → ∃ f, G.Flow l f ∧ l.map f = u ∧ totalArea f = area u

def Limited (G : Map V) (k : ℕ) :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

abbrev pair {A : Type} (x y : A → ℚ) (d : A) : Plane := (x d,y d)

set_option maxHeartbeats 4000000 in
lemma Flow.pair {l : List (Dart V)} {x y : Dart V → ℚ} (a : G.Flow l x)
    (b : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair,Prod.fst_sum,Prod.snd_sum,a.sum,b.sum]
  intro d hd
  exact Prod.ext (a.neg d hd) (b.neg d hd)

set_option maxHeartbeats 4000000 in
lemma list_sum_pair {A : Type} (l : List A) (x y : A → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum,(l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.map_cons,List.sum_cons,ih]; rfl

set_option maxHeartbeats 4000000 in
lemma area_append_closed (l r : List Plane) (h : l.sum+r.sum = 0) :
    area (l++r) = area l + area r := by
  rw [area_append,eq_neg_of_add_eq_zero_left h]
  simp [wedge,mul_comm]

set_option maxHeartbeats 4000000 in
lemma area_cycle (l r : List Plane) (h : l.sum+r.sum = 0) :
    area (l++r) = area (r++l) := by
  rw [area_append_closed l r h,area_append_closed r l ((add_comm ..).trans h),add_comm]

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree : ∀ x d, d ∈ l → route x d = x d
  flow : ∀ x, (l.map x).sum = 0 → G.Flow l (route x)
  areas : ∀ x y, (l.map x).sum = 0 → (l.map y).sum = 0 →
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)

structure Region (G : Map V) (s : Finset V) (l : List (Dart V)) (A : Endo V) : Prop where
  nodup : l.Nodup
  inside : ∀ d ∈ l, d.1 ∈ s
  used : ∀ d : Dart V, d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree : ∀ x (d : Dart V), d.1 ∉ s ∨ d ∈ l → A x d = x d
  skew : ∀ x d, x (G.flip d) = -x d → A x (G.flip d) = -A x d
  balance : ∀ x, (l.map x).sum = 0 → ∀ v ∈ s, ∑ i, A x (v,i) = 0
  formula : ∀ x y, (l.map x).sum = 0 → (l.map y).sum = 0 →
    ∑ v ∈ s, vertexArea (pair (A x) (A y)) v = area (l.map (pair x y))

set_option maxHeartbeats 4000000 in
lemma empty (G : Map V) : Region G ∅ [] .id :=
  ⟨by simp,by simp,by simp,fun _ _ _ => rfl,fun _ _ h => h,by simp,by simp [area]⟩

set_option maxHeartbeats 4000000 in
lemma start (G : Map V) (v : V) : Region G {v} (List.ofFn fun i => (v,i)) .id := by
  refine ⟨List.nodup_ofFn.mpr (fun _ _ => congrArg Prod.snd),?_,?_,
    fun _ _ _ => rfl,fun _ _ h => h,?_,?_⟩
  · intro d h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact Finset.mem_singleton_self _
  · rintro ⟨x,i⟩ hx ne
    have : x = v := Finset.mem_singleton.mp hx
    exact (ne (List.mem_ofFn.mpr ⟨i,by rw [this]⟩)).elim
  · intro x h u hu
    rw [List.map_ofFn,List.sum_ofFn] at h
    rw [Finset.mem_singleton.mp hu]
    exact h
  intro x y _ _
  rw [Finset.sum_singleton]
  rfl

variable {s : Finset V} {l r : List (Dart V)} {A : Endo V}

set_option maxHeartbeats 4000000 in
lemma Region.rotate (a : Region G s (l++r) A) : Region G s (r++l) A := by
  have p : (l++r).Perm (r++l) := List.perm_append_comm
  have eq (x : Dart V → ℚ) := (p.map x).sum_eq
  refine ⟨p.nodup a.nodup,fun d h => a.inside d (p.mem_iff.mpr h),
    fun d h q => a.used d h (mt p.mem_iff.mp q),
    fun x d h => a.agree x d (h.imp_right p.mem_iff.mpr),a.skew,
    fun x h => a.balance x ((eq x).trans h),?_⟩
  intro x y hx hy
  rw [a.formula x y ((eq x).trans hx) ((eq y).trans hy),List.map_append,List.map_append]
  symm
  apply area_cycle
  rw [← List.sum_append,← List.map_append,list_sum_pair,hx,hy]
  rfl

set_option maxHeartbeats 4000000 in
lemma Region.first (a : Region G s l A) (d : Dart V) (u : d.1 ∈ s)
    (w : (G.flip d).1 ∉ s) : ∃ t, Region G s (d::t) A := by
  obtain ⟨i,j,rfl⟩ := List.append_of_mem (show d ∈ l from by
    by_contra h
    exact w (a.used _ u h).1)
  exact ⟨_,a.rotate⟩

end SumProductProof.Map.Route

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

variable {d e : Dart V} {l : List (Dart V)}

def wire (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a := if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply,h]
    split_ifs <;> abel
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply,h,RingHom.id_apply]
    split_ifs <;> simp

set_option maxHeartbeats 4000000 in
lemma wire_skip {a : Dart V} (h : a ≠ d) (k : a ≠ e) (x : Dart V → ℚ) :
    wire d e l x a = x a := by simp [wire,h,k]

set_option maxHeartbeats 4000000 in
lemma wire_skew (h : G.flip d = e) (n : e ≠ d) (x : Dart V → ℚ)
    (a) (hx : x (G.flip a) = -x a) :
    wire d e l x (G.flip a) = -wire d e l x a := by
  have hd : G.flip e = d := by rw [← h,G.flip_flip]
  by_cases ad : a = d
  · simp [ad,wire,h,n]
  by_cases ae : a = e
  · simp [ae,wire,hd,n]
  have nd : G.flip a ≠ d := fun k => ae (G.involutive.injective (k.trans hd.symm))
  have ne : G.flip a ≠ e := fun k => ad (G.involutive.injective (k.trans h.symm))
  rw [wire_skip nd ne,wire_skip ad ae,hx]

set_option maxHeartbeats 4000000 in
lemma area_tail {x y X Y : Dart V → ℚ}
    (a : ((d::l).map X).sum = 0) (b : ((d::l).map Y).sum = 0)
    (g : ∀ i ∈ l, X i = x i) (k : ∀ i ∈ l, Y i = y i) :
    area ((d::l).map (pair X Y)) = area (l.map (pair x y)) := by
  have h : ((d::l).map (pair X Y)).sum = 0 := by rw [list_sum_pair,a,b];rfl
  rw [List.map_cons,List.sum_cons] at h
  rw [List.map_cons,area_cons_closed _ _ h]
  exact congrArg area (List.map_congr_left (fun i hi => Prod.ext (g i hi) (k i hi)))

end SumProductProof.Map.Route

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

variable {s : Finset V} {A : Endo V} {d e : Dart V} {l k : List (Dart V)}

set_option maxHeartbeats 4000000 in
lemma Region.grow (h : Region G s (d::l) A) (u : Region G {e.1} (e::k) .id)
    (edge : G.flip d = e) (out : e.1 ∉ s) :
    Region G (insert e.1 s) (l++k) (A.comp (wire d e l)) := by
  have inside := h.inside d (by simp)
  have ne : e ≠ d := by rintro rfl;contradiction
  have back : G.flip e = d := by rw [← edge,flip_flip]
  obtain ⟨dl,nl⟩ := List.nodup_cons.mp h.nodup
  obtain ⟨ek,nk⟩ := List.nodup_cons.mp u.nodup
  have left a (ha : a ∈ l) := h.inside a (List.mem_cons_of_mem _ ha)
  have right a (ha : a ∈ k) : a.1 = e.1 :=
    Finset.mem_singleton.mp (u.inside a (List.mem_cons_of_mem _ ha))
  have off a (ha : a ∈ k) : a.1 ∉ s := by rwa [right a ha]
  let B := wire d e l
  let C := A.comp B
  have bl x a (ha : a ∈ l) : B x a = x a :=
    wire_skip (by rintro rfl;contradiction) (by rintro rfl;exact out (left _ ha)) x
  have ck x a (ha : a ∈ k) : C x a = x a := by
    refine (h.agree (B x) a (.inl (off _ ha))).trans (wire_skip ?_ ?_ x)
    · rintro rfl;exact off _ ha inside
    rintro rfl;contradiction
  have sb x : ((d::l).map (B x)).sum = 0 := by
    rw [List.map_cons,List.sum_cons,List.map_congr_left (bl x)]
    simp [B,wire]
  have sc x (hx : ((l++k).map x).sum = 0) : ((e::k).map (C x)).sum = 0 := by
    have head : C x e = (l.map x).sum :=
      (h.agree (B x) e (.inl out)).trans (by simp [B,wire,ne])
    rw [List.map_cons,List.sum_cons,head,List.map_congr_left (ck x)]
    rwa [List.map_append,List.sum_append] at hx
  constructor
  · exact List.nodup_append.mpr ⟨nl,nk,fun a ha b hb eq => off a (eq ▸ hb) (left a ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with hl|hr
    · exact Finset.mem_insert_of_mem (left a hl)
    exact Finset.mem_insert.mpr (.inl (right a hr))
  · intro a ha miss
    by_cases ad : a = d
    · rw [ad,edge];exact ⟨Finset.mem_insert_self ..,ne⟩
    by_cases ae : a = e
    · rw [ae,back];exact ⟨Finset.mem_insert_of_mem inside,ne.symm⟩
    simp only [List.mem_append,not_or] at miss
    rcases Finset.mem_insert.mp ha with z|z
    · obtain ⟨i,j⟩ := u.used a (Finset.mem_singleton.mpr z) (by simp [ae,miss.2])
      exact ⟨Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp i)),j⟩
    obtain ⟨i,j⟩ := h.used a z (by simp [ad,miss.1])
    exact ⟨Finset.mem_insert_of_mem i,j⟩
  · rintro x a (ha|ha)
    · simp only [Finset.mem_insert,not_or] at ha
      exact (h.agree (B x) a (.inl ha.2)).trans
        (wire_skip (by rintro rfl;exact ha.2 inside) (by rintro rfl;exact ha.1 rfl) x)
    rcases List.mem_append.mp ha with hl|hr
    · exact (h.agree (B x) a (.inr (by simp [hl]))).trans (bl x a hl)
    exact ck _ _ hr
  · exact fun x a gx => h.skew (B x) a (wire_skew edge ne x a gx)
  · intro x hx v hv
    rcases Finset.mem_insert.mp hv with rfl|z
    · exact u.balance _ (sc x hx) _ (Finset.mem_singleton_self _)
    exact h.balance _ (sb x) v z
  intro x y hx hy
  have g := h.formula _ _ (sb x) (sb y)
  have j := u.formula _ _ (sc x hx) (sc y hy)
  rw [area_tail (sb x) (sb y) (bl x) (bl y)] at g
  rw [Finset.sum_singleton,area_tail (sc x hx) (sc y hy) (ck x) (ck y)] at j
  rw [Finset.sum_insert out,add_comm,List.map_append,area_append_closed]
  · exact congrArg₂ _ g j
  rw [← List.sum_append,← List.map_append,list_sum_pair,hx,hy]
  rfl

end SumProductProof.Map.Route

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

open Finset

set_option maxHeartbeats 4000000 in
lemma whole [Fintype V] (conn : G.Preconn) : ∃ l A, Region G univ l A := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    rw [univ_eq_empty]
    exact ⟨_,_,empty G⟩
  | inr e =>
    let v := Classical.choice e
    let avail := univ.filter fun s => v ∈ s ∧ ∃ l A, Region G s l A
    have some : avail.Nonempty := ⟨{v},mem_filter.mpr
      ⟨mem_univ _,mem_singleton_self _,_,_,start G v⟩⟩
    obtain ⟨s,hs,maximal⟩ := avail.exists_max_image Finset.card some
    obtain ⟨vs,l,A,ok⟩ := (mem_filter.mp hs).2
    have full : s = univ := by
      apply eq_univ_of_forall
      intro w
      refine (conn v w).induct (P := (· ∈ s)) vs ?_
      intro x i a
      let d := (x,i)
      let b := G.flip d
      by_contra out
      obtain ⟨r,hr⟩ := ok.first d a out
      have other : (G.flip b).1 ∉ ({b.1} : Finset V) := by
        rw [show G.flip b = d from G.involutive d,mem_singleton]
        intro eq
        exact out (eq ▸ (show d.1 ∈ s from a))
      obtain ⟨t,ht⟩ := (start G b.1).first b (mem_singleton_self _) other
      have h := maximal (insert b.1 s) (mem_filter.mpr
        ⟨mem_univ _,mem_insert_of_mem vs,_,_,hr.grow ht rfl out⟩)
      rw [card_insert_of_notMem out] at h
      omega
    exact ⟨l,A,full ▸ ok⟩

end SumProductProof.Map.Route

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V : Type} {G : Map V}

variable {T : Type}

set_option maxHeartbeats 4000000 in
lemma assign {l : List T} (nod : l.Nodup) (u : List Plane)
    (hu : u.length = l.length) : ∃ f, l.map f = u := by
  induction l generalizing u with
  | nil => cases u <;> simp_all
  | cons a l ih =>
    obtain ⟨e,t⟩ := List.nodup_cons.mp nod
    cases u with
    | nil => simp at hu
    | cons x u =>
      obtain ⟨f,rfl⟩ := ih t u (by simpa using hu)
      refine ⟨fun b => if b = a then x else f b,?_⟩
      rw [List.map_cons,ite_eq_left rfl]
      exact congrArg _ (List.map_congr_left fun b hb => ite_eq_right (by rintro rfl;contradiction))

set_option maxHeartbeats 4000000 in
lemma Routing.lift {l : List (Dart V)} (a : G.Routing l) (hl : l.Nodup) : G.OpenLift l := by
  intro u len bal
  obtain ⟨z,rfl⟩ := assign hl u len
  let x d := (z d).1
  let y d := (z d).2
  change (l.map (pair x y)).sum = 0 at bal
  rw [list_sum_pair] at bal
  have X : (l.map x).sum = 0 := congrArg Prod.fst bal
  have Y : (l.map y).sum = 0 := congrArg Prod.snd bal
  refine ⟨_,(a.flow x X).pair (a.flow y Y),?_,a.areas _ _ X Y⟩
  exact List.map_congr_left fun d hd => Prod.ext (a.agree _ _ hd) (a.agree _ _ hd)

set_option maxHeartbeats 4000000 in
lemma sum_map_ite_filter {M : Type} [AddMonoid M]
    (p : T → Prop) [DecidablePred p] (l : List T) (f : T → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h,ih]

set_option maxHeartbeats 4000000 in
lemma area_map_ite_filter (p : T → Prop) [DecidablePred p] (l : List T) (f : T → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,area_cons,ih,sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons,wedge]

end SumProductProof.Map

end
end
