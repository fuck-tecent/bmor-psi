import Mathlib
import Conjectures.Erdos.P52.Part004
import Conjectures.Erdos.P52.Part008
import Conjectures.Erdos.P52.Part009

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}

set_option maxHeartbeats 4000000 in
lemma parts {z : E ⊕ Grid} (h : z ∈ l.panel j c) :
    (∃ y ∈ l.labels c, Sum.inl y = z) ∨ (∃ y, l.anchor j y = c ∧ Sum.inr y = z) := by
  rcases Finset.mem_union.mp h with f|f
  · exact Or.inl (Finset.mem_image.mp f)
  obtain ⟨y,hy,k⟩ := Finset.mem_image.mp f
  exact Or.inr ⟨y,(Finset.mem_filter.mp hy).2,k⟩

set_option maxHeartbeats 4000000 in
lemma collapse_tether (q : Tariff E) (j : ℕ) :
    (q.pull (Sum.elim id (fun _ : Grid => 0))).tile (l.tether j) ≤ q.tile l.loose := by
  rw [tether,loose,Tariff.tile_prod,Tariff.tile_prod]
  apply Finset.sum_le_sum
  intro c _
  rw [Tariff.flag_fee,Tariff.flag_fee,Tariff.pull_width _ _ _ (l.occupied _ _)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply q.width_mono ((l.occupied j c).image _)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  rcases l.parts hy with ⟨a,ha,rfl⟩|⟨a,_,rfl⟩
  · exact Finset.mem_insert_of_mem ha
  exact Finset.mem_insert_self ..

set_option maxHeartbeats 4000000 in
lemma sampled_tether (hm : 0 < m) (i : E → S)
    {v : Tariff (l.Slots m → S)} (h : Bary w (l.Slots m) v) :
    (v.pull (Sum.elim (fixed _ ∘ i) (l.assignment i m))).tile (l.tether (l.a*m)) ≤
      (w.pull i).tile l.reserve := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero l.r := ⟨l.wide.1.ne'⟩
  rw [tether,reserve,Tariff.tile_prod,Tariff.tile_prod]
  apply Finset.sum_le_sum
  intro c _
  rw [Tariff.flag_fee,Tariff.flag_fee,w.pull_width _ _ (l.live c)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply h.width _ _ (l.occupied _ _)
  intro x hx t
  rcases l.parts hx with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
  · exact Finset.mem_image_of_mem _ ha
  rw [← ha]
  exact Finset.mem_image_of_mem _ (l.pick_in hm a t)

end
end Ledger.Smooth.Layout
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}

abbrev Origins (j : ℕ) := Box (l.H*j)
def stamp (x : Grid) (z : E) : E ⊕ Grid := Sum.inr (x+l.d.v z)

structure Cheap (j : ℕ) (u : Tariff (E ⊕ Grid)) : Prop where
  panels : u.tile (l.tether j) ≤ (u.pull Sum.inl).tile l.reserve
  cost : ∀ x : l.Origins j, ∀ W ∈ l.d.tests,
    j * (u.pull (l.stamp (atGrid x))).cost W ≤ p.cost W + 1

set_option maxHeartbeats 4000000 in
theorem extend (hp : Least p) (hm : 0 < m) (h : l.Ready (w.pull i)) :
    ∃ z : Tariff (S ⊕ Grid), z.pull Sum.inl = w ∧ l.Cheap (l.a*m) (z.pull (Sum.map i id)) := by
  let : Nonempty S := ⟨i 0⟩
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero l.r := ⟨l.wide.1.ne'⟩
  obtain ⟨v,hv⟩ := w.means (l.Slots m)
  let f : (S ⊕ Grid) → (l.Slots m → S) := Sum.elim (fixed _) (l.assignment i m)
  let z := v.pull f
  have k : z.pull Sum.inl = w := by
    unfold z
    rw [Tariff.pull_twice]
    exact hv.keep
  refine ⟨z,k,?_,?_⟩
  · have a : (z.pull (Sum.map i (id : Grid → Grid))).pull Sum.inl = w.pull i := by
      rw [Tariff.pull_twice,show Sum.map i (id : Grid → Grid) ∘ Sum.inl =
        Sum.inl ∘ i from rfl,← Tariff.pull_twice,k]
    rw [a]
    have g : f ∘ Sum.map i (id : Grid → Grid) = Sum.elim (fixed _ ∘ i) (l.assignment i m) :=
      funext fun x => by cases x <;> rfl
    unfold z
    rw [Tariff.pull_twice,g]
    exact l.sampled_tether hm i hv
  intro x W hW
  unfold z
  rw [Tariff.pull_twice,Tariff.pull_twice]
  exact l.upper hp hm h hv (size_index x) W hW

end
end Ledger.Smooth.Layout
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
open scoped Pointwise
variable {S : Type} {p q : Tariff S} {C D U X Y : Menu S} {c t δ : ℝ} {V : Tariff S → Prop}

set_option maxHeartbeats 4000000 in
lemma penalty_one (hu : 0 < p U) (ht : 0 < δ) (c : ℝ) (X : Menu S) :
    ∃ M N : Menu S, p M = p N ∧ (∀ q : Tariff S, q N ≤ q M) ∧
      ∀ q : Tariff S, q U = p U → q M ≤ q N + c → |q X - p X| ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((p U + c) / δ))
  have a : (0:ℝ) < n := (le_max_left ..).trans_lt hn
  have b := (div_lt_iff₀ ht).mp ((le_max_right ..).trans_lt hn)
  let z := (n:ℝ)*p X/p U
  let k := ⌊z⌋₊
  have z0 : 0 ≤ z := div_nonneg (mul_nonneg a.le (p.positive _)) hu.le
  have lo : (k:ℝ)*p U ≤ n*p X := (le_div_iff₀ hu).mp (Nat.floor_le z0)
  have hi : (n:ℝ)*p X < (k+1:ℝ)*p U := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one z)
  let B := X^n * U^(k+1)
  let L := X^n * X^n
  let R := U^k * U^(k+1)
  refine ⟨alt B (alt L R),B,?_,fun q => by rw [q.either];exact le_max_left ..,?_⟩
  · rw [p.either,p.either,max_eq_left]
    apply max_le
    · simp only [L,B,p.times,p.power,Nat.cast_add,Nat.cast_one]
      linarith only [hi]
    simp only [R,B,p.times,p.power]
    linarith only [lo]
  intro q hq h
  rw [q.either,q.either,max_le_iff,max_le_iff] at h
  simp only [L,B,R,q.times,q.power,hq,Nat.cast_add,Nat.cast_one] at h
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ a).mp
    linarith only [b,h.2.2,hi]
  apply (mul_le_mul_iff_right₀ a).mp
  linarith only [b,h.2.1,lo]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
open scoped Pointwise
variable {S : Type} {p q : Tariff S} {C D U X Y : Menu S} {c t δ : ℝ} {V : Tariff S → Prop}

set_option maxHeartbeats 4000000 in
lemma total_menu {I : Type*} (p : Tariff S) (K : Finset I) (f : I → Menu S) :
    p (∏ i ∈ K, f i) = ∑ i ∈ K, p (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,p.times,k]

set_option maxHeartbeats 4000000 in
lemma penalty (hu : 0 < p U) (h : ∀ᶠ q in around p, V q) (c : ℝ) :
    ∃ M N : Menu S, p M = p N ∧ (∀ q : Tariff S, q N ≤ q M) ∧
      ∀ q : Tariff S, q U = p U → q M ≤ q N + c → V q := by
  obtain ⟨D,δ,hd,hD⟩ := finite_window h
  choose M N e b f using penalty_one hu hd c
  refine ⟨∏ X ∈ D, M X,∏ X ∈ D, N X,?_,?_,?_⟩
  · simp only [total_menu p,e]
  · intro q
    rw [total_menu q,total_menu q]
    exact Finset.sum_le_sum fun _ _ => b _ _
  intro q u k
  rw [total_menu q,total_menu q] at k
  apply hD
  intro X hx
  apply f X q u
  have t := Finset.single_le_sum (s:=D) (f:=fun Y => q (M Y)-q (N Y))
    (fun y _ => sub_nonneg.mpr (b y q)) hx
  rw [Finset.sum_sub_distrib] at t
  linarith only [k,t]

set_option maxHeartbeats 4000000 in
lemma choose_rates {s : ℝ} (hs : 0 < s) (ht : 1 ≤ t) :
    ∃ k n : ℕ, 0 < k ∧ (n+1:ℝ)*s ≤ k*t ∧ k*(t-2) ≤ n*s := by
  obtain ⟨k,hk⟩ := exists_nat_gt s
  let z := (k:ℝ)*(t-1)/s
  have b : 0 ≤ z := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) hs.le
  have u := (le_div_iff₀ hs).mp (Nat.floor_le b)
  have l := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one z)
  refine ⟨k,⌊z⌋₊,by exact_mod_cast (hs.trans hk),?_,?_⟩
  · linarith only [u,hk]
  linarith only [l,hk]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
open scoped Pointwise
variable {S : Type} {p q : Tariff S} {C D U X Y : Menu S} {c t δ : ℝ} {V : Tariff S → Prop}
variable {R L : Menu S}

structure Gate (p : Tariff S) (R L : Menu S) (t : ℝ) (V : Tariff S → Prop) where
  C : Menu S
  D : Menu S
  Y : Menu S
  k : ℕ
  pos : 0 < k
  separate : p Y < p D
  included : ∀ q : Tariff S, q C ≤ q Y
  bounds : ∀ q : Tariff S, (q D ≤ q C ∧ q C + k*q L ≤ q Y) ∨
    ∃ (s : ℝ) (hs : 0 < s), V (q.scale s hs.le) ∧
        s * q D ≤ s * q C + k*(s*q R + t) ∧ s * q C + k*(s*q R + t - 2) ≤ s * q Y

set_option maxHeartbeats 4000000 in
lemma make_gate (h : ∀ᶠ q in around p, V q) (hu : 0 < p U) (ht : 1 ≤ t)
    (r : ∀ q : Tariff S, q R ≤ q U) (l : ∀ q : Tariff S, q L ≤ q U) :
    Nonempty (Gate p R L t V) := by
  obtain ⟨k,n,hk,d,y⟩ := choose_rates hu ht
  let c := ((k:ℝ) + (n+1))*p U
  obtain ⟨M,N,e,b,f⟩ := penalty hu h c
  let C := M*N
  let D := R^k * U^(n+1) * N^2
  let Y := R^k * U^n * M^2
  have eq (q : Tariff S) :
      q C = q M + q N ∧ q D = k*q R + (n+1:ℝ)*q U + 2*q N ∧
        q Y = k*q R + n*q U + 2*q M := by
    simp only [C,D,Y,q.times,q.power,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,and_self]
  have a (q : Tariff S) : q C ≤ q Y := by
    linarith only [(eq q).1,(eq q).2.2,b q,
      mul_nonneg (Nat.cast_nonneg k) (q.positive R),mul_nonneg (Nat.cast_nonneg n) (q.positive U)]
  have g (q : Tariff S) (z : q N + ((k:ℝ)+(n+1))*q U ≤ q M) :
      q D ≤ q C ∧ q C + k*q L ≤ q Y := by
    obtain ⟨eC,eD,eY⟩ := eq q
    constructor
    · linarith only [eC,eD,z,mul_le_mul_of_nonneg_left (r q) (Nat.cast_nonneg k)]
    linarith only [eC,eY,z,mul_le_mul_of_nonneg_left (l q) (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg n) (q.positive U),q.positive U,
      mul_nonneg (Nat.cast_nonneg k) (q.positive R)]
  refine ⟨⟨C,D,Y,k,hk,?_,a,?_⟩⟩
  · linarith only [(eq p).2.1,(eq p).2.2,e,hu]
  intro q
  rcases (q.positive U).eq_or_lt with e₀|h₀
  · exact Or.inl (g q (by simpa only [← e₀,mul_zero,add_zero] using b q))
  let s := p U/q U
  have hs : 0 < s := div_pos hu h₀
  let w := q.scale s hs.le
  have v : w U = p U := div_mul_cancel₀ _ h₀.ne'
  rcases le_total (w N + c) (w M) with big|small
  · left
    apply g
    apply (mul_le_mul_iff_right₀ hs).mp
    have w₁ : s*q U = p U := v
    change s*q N + ((k:ℝ)+(n+1))*p U ≤ s*q M at big
    rw [← w₁] at big
    linarith only [big]
  refine Or.inr ⟨s,hs,f _ v small,?_,?_⟩
  · change w D ≤ w C + k*(w R + t)
    rw [(eq w).2.1,(eq w).1,v]
    linarith only [d,b w]
  change w C + k*(w R + t - 2) ≤ w Y
  rw [(eq w).2.2,(eq w).1,v]
  linarith only [y,b w]

end
end Ledger
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}
open Menu
open scoped Pointwise
variable {A : ℕ}

def Rate := (l.H:ℝ)^2 * (p.cost T - 2)

abbrev Choice (A : ℕ) := Gate p (just l.reserve ^ A) (just l.loose ^ A) l.Rate l.Ready

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma size_rate (h : 3 ≤ p.cost T) : 1 ≤ l.Rate := by
  have b : (1:ℝ) ≤ l.H := by exact_mod_cast l.side.1
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ b) (by linarith)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
theorem choose_gate (h : 3 ≤ p.cost T) (A : ℕ) : Nonempty (l.Choice A) := by
  let R := just l.reserve ^ A
  let L := just l.loose ^ A
  let U := R*L*just (Tile.make T)
  have pu : 0 < p U := by
    unfold U
    rw [p.times]
    exact add_pos_of_nonneg_of_pos (p.positive _) (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) h)
  apply make_gate l.nearby pu (l.size_rate h)
  · intro q
    unfold U R L
    rw [q.times,q.times]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (q.positive _)) (q.positive _)
  intro q
  unfold U R L
  rw [q.times,q.times]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (q.positive _)) (q.positive _)

def cells (j : ℕ) : Tile (E ⊕ Grid) :=
  ∏ x : l.Origins j, Tile.send (l.stamp (atGrid x)) (Tile.make T)
def fieldTile (A j : ℕ) := l.cells j * l.tether j ^ (A*j)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma cells_cost (u : Tariff (E ⊕ Grid)) (j : ℕ) :
    u.tile (l.cells j) = Work (u.pull Sum.inr) l.d.v (l.H*j) T := by
  rw [cells,u.tile_prod]
  unfold Work
  apply Finset.sum_congr rfl
  intro x _
  unfold localize
  rw [Tariff.pull_twice,Tariff.cost,Tariff.pull_tile]
  rfl

end
end Ledger.Smooth.Layout
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise

set_option maxHeartbeats 4000000 in
theorem Menu.all_tariffs {S : Type} {A B : Menu S} (h : ∀ p : Tariff S, p A ≤ p B) :
    Compare A B := by
  intro R _ _ f C D
  have k : Compare (send f A) (send f B) := compare_of_prices fun _ hp =>
    h ((Tariff.fromPrice hp).pull f)
  simpa only [send_id] using k id C D

namespace Smooth.Layout
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}
variable {A : ℕ}

set_option maxHeartbeats 4000000 in
lemma field_lower (hp : Least p) (hj : 0 < j) (h : l.Ready (u.pull Sum.inl))
    (ha : l.Rate ≤ A*l.margin) :
    (j:ℝ)*((u.pull Sum.inl) (just l.reserve ^ A) + l.Rate) ≤ u.tile (l.fieldTile A j) := by
  have a := l.total hp hj h ha
  rw [Tariff.power,fieldTile,u.tile_mul,u.tile_pow,cells_cost,Nat.cast_mul]
  change (j:ℝ)*(A * (u.pull Sum.inl).tile l.reserve + l.Rate) ≤ _
  unfold Rate
  linarith only [a]

def supply (b : l.Choice A) (j : ℕ) : Menu (E ⊕ Grid) :=
  just (l.fieldTile A j)^b.k * send Sum.inl (b.C^j)

set_option maxHeartbeats 4000000 in
lemma comparison (hp : Least p) (ha : l.Rate ≤ A*l.margin)
    (b : l.Choice A) (hj : 0 < j) :
    Compare (send Sum.inl (b.D^j)) (l.supply b j) := by
  apply Menu.all_tariffs
  intro u
  unfold supply
  rw [u.times,u.power,← u.pull_at,← u.pull_at,Tariff.power,Tariff.power]
  change (j:ℝ)*(u.pull Sum.inl) b.D ≤ b.k*u.tile (l.fieldTile A j) + j*(u.pull Sum.inl) b.C
  rcases b.bounds (u.pull Sum.inl) with ⟨f,_⟩|⟨s,hs,k,f,_⟩
  · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (u.tile_pos _))
      (mul_le_mul_of_nonneg_left f (by positivity))
  have g : l.Ready ((u.scale s hs.le).pull Sum.inl) := k
  have t := l.field_lower hp hj g ha
  rw [Tariff.scale_tile] at t
  change (j:ℝ)*(s*(u.pull Sum.inl) (just l.reserve ^ A) + l.Rate) ≤ _ at t
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg b.k)]
end Smooth.Layout

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}

set_option maxHeartbeats 4000000 in
lemma weight_one (u : x ≠ 0) : 1 ≤ weight x := by
  let := Fintype.ofFinite X
  obtain ⟨i,h⟩ := Function.ne_iff.mp u
  have l : 1 ≤ |(x i:ℝ)| := by
    have e : 1 ≤ |x i| := Int.one_le_abs (show x i ≠ 0 from h)
    exact_mod_cast e
  rw [weight_eq]
  apply le_trans _ (Finset.single_le_sum (f:=fun j => (x j:ℝ)^2) (s:=Finset.univ)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  simpa only [sq_abs] using one_le_pow₀ l (n:=2)

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma tensor_nonzero (u : x ≠ 0) (n : ℕ) : tpow x n ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp u
  refine Function.ne_iff.mpr ⟨fun _ => i,?_⟩
  simp [tpow,show x i ≠ 0 from h]

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma Arch.rescale (h : Arch x a) (hm : 0 < m) :
    Arch ((m:ℤ) • x) (log m + a) := by
  rw [Arch,weight_scale,mul_add,Real.exp_add,two_mul (log (m:ℝ)),Real.exp_add,Real.exp_log (by positivity),← sq]
  push_cast
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

set_option maxHeartbeats 4000000 in
lemma Arch.twice (h : Arch x a) (g : Arch y a) : Arch (x+y) (a + log 2) := by
  let v : Bool → X → ℤ := fun b => if b then x else y
  have k : ∀ b ∈ (Finset.univ : Finset Bool), Arch (v b) a := by
    rintro (_|_) _
    · exact g
    exact h
  have i : ((Finset.univ : Finset Bool).card:ℝ) ≤ exp (log 2) := by
    rw [Real.exp_log (by norm_num)]
    simp
  simpa only [Fintype.sum_bool, v, ite_true, Bool.false_eq_true,ite_false] using Arch.sum k i

set_option maxHeartbeats 4000000 in
lemma small_nonzero (hx : x ≠ 0) (hm : 0 < m) (ha : Arch y (log m - c)) (hc : 0 < c)
    (h : (m:ℤ) • x = y + z) : z ≠ 0 := by
  intro e
  rw [e,add_zero] at h
  rw [← h,Arch,weight_scale,mul_sub,Real.exp_sub,two_mul (log (m:ℝ)),Real.exp_add,Real.exp_log (by positivity),← sq] at ha
  push_cast at ha
  exact (not_lt_of_ge ha) (lt_of_lt_of_le
    (div_lt_self (by positivity) (Real.one_lt_exp_iff.mpr (by positivity)))
    (le_mul_of_one_le_right (sq_nonneg _) (weight_one hx)))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}
variable {D : Finset S}

structure Split (p : Tariff S) (D : Finset S) (n : ℕ) (r : ℝ) where
  U : Pack S
  covered : U.B.supp ⊆ D
  large : (n:ℝ) ≤ p.cost U
  m : ℕ
  pos : 0 < m
  E : U.X → ℤ
  Z : U.X → ℤ
  error : E ≠ 0
  main : Z ≠ 0
  split : (m:ℤ) • U.x = E + Z
  feeE : p.val U.B E ≤ ↑(p.cost U + p.tile (flag D))
  feeZ : p.val U.B Z ≤ ↑(p.cost U - n)
  normE : Arch E (log m - n)
  normZ : Arch Z (log m + n*r + log 2)

set_option maxHeartbeats 4000000 in
lemma create_split (ht : x ≠ 0) (hd : D.Nonempty) (hs : P.supp ⊆ D)
    (hn : 0 < n) (hm : 0 < m) (ha : 0 ≤ a) (u : Arch x (n*a))
    (h : (m:ℤ) • x = y+z) (k : Arch y (log m - n))
    (hc : p.book.val P z ≤ ↑(p.book.real P x - n)) : Nonempty (Split p D n a) := by
  have n0 : (0:ℝ) < n := by positivity
  have t := small_nonzero ht hm k n0 h
  let U := Pack.letter P ht
  have b : p.book.real P x = p.cost U := p.book_real U
  rw [b] at hc
  have e : (m:ℤ) ≠ 0 := by positivity
  have c : p.book.val P ((m:ℤ) • x) = ↑(p.cost U) := by
    rw [p.book.scale P _ e,p.book.val_eq_real _ ht,b]
  have l : (n:ℝ) ≤ p.cost U := by
    have a := (p.book.live P t).trans hc
    rw [← WithBot.coe_zero,WithBot.coe_le_coe] at a
    linarith only [a]
  have w : y ≠ 0 := by
    intro z0
    rw [z0,zero_add] at h
    rw [← h,c,WithBot.coe_le_coe] at hc
    linarith only [n0,hc]
  refine ⟨⟨U,hs,l,m,hm,y,z,w,t,h,?_,hc,k,?_⟩⟩
  · have t₁ : p.book.val P (-z) ≤ ↑(p.cost U) := by
      rw [p.book.neg]
      exact hc.trans (WithBot.coe_le_coe.mpr (sub_le_self _ n0.le))
    have f := p.book.add hd hs c.le t₁
    rw [h,add_neg_cancel_right] at f
    rw [p.flag_fee]
    exact f
  have g := (u.rescale hm).twice (k.neg.mono (by linarith only [n0,mul_nonneg n0.le ha] :
    log m - n ≤ log m + n*a))
  rw [h,add_comm y z,add_neg_cancel_right] at g
  exact g

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}
variable {D : Finset S} {T : Pack S}

structure Fork (p : Tariff S) (T : Pack S) where
  D : Finset S
  active : D.Nonempty
  covered : T.B.supp ⊆ D
  large : 3 ≤ p.cost T
  even : ∀ i, 2 ∣ T.x i
  m : ℕ
  pos : 0 < m
  E : T.X → ℤ
  Z : T.X → ℤ
  error : E ≠ 0
  main : Z ≠ 0
  split : (m:ℤ) • T.x = E + Z
  b : ℕ
  beta : ℝ
  gamma : ℝ
  paid : 0 ≤ beta
  damp : 0 ≤ gamma
  feeE : p.val T.B E ≤ ↑(p.cost T - 10 - p.tile (flag D) + beta)
  feeZ : p.val T.B Z ≤ ↑(p.cost T - 10 - p.tile (flag D) - beta*(b-1:ℝ))
  normE : Arch E (log m - 100 - gamma)
  normZ : Arch Z (log m - 100 + gamma*(b-1:ℝ))

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma twice_live (hx : x ≠ 0) : (2:ℤ) • x ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i,mul_ne_zero (by norm_num) (show x i ≠ 0 from h)⟩

set_option maxHeartbeats 4000000 in
lemma Split.fork (u : Split p D n a) (hd : D.Nonempty)
    (hn : 3 ≤ (n:ℝ))
    (hc : 0 ≤ c) (hl : 10 + 2*p.tile (flag D) ≤ c) (hr : 10+p.tile (flag D)+c*(k-1:ℝ) ≤ n)
    (e : log 2 - n ≤ -100 - (n:ℝ)/2)
    (v : 2*log 2 + n*a ≤ -100 + (n:ℝ)/2*(k-1:ℝ)) :
    ∃ T : Pack S, Nonempty (Fork p T) := by
  let T := Pack.letter u.U.B (twice_live u.U.live)
  have b : p.cost T = p.cost u.U := by
    apply WithBot.coe_eq_coe.mp
    rw [← p.known T,← p.known u.U]
    exact p.scalar u.U.B u.U.x (by norm_num : (2:ℤ) ≠ 0)
  refine ⟨T,⟨⟨D,hd,u.covered,hn.trans (u.large.trans_eq b.symm),
    fun i => ⟨u.U.x i,rfl⟩,u.m,u.pos,(2:ℤ) • u.E,(2:ℤ) • u.Z,twice_live u.error,
    twice_live u.main,?_,k,c,(n:ℝ)/2,hc,by positivity,?_,?_,?_,?_⟩⟩⟩
  · change (u.m:ℤ) • ((2:ℤ) • u.U.x) = (2:ℤ) • u.E + (2:ℤ) • u.Z
    rw [smul_comm,u.split,smul_add]
  · change p.val u.U.B ((2:ℤ) • u.E) ≤ _
    rw [p.scalar _ _ (by norm_num : (2:ℤ) ≠ 0),b]
    exact u.feeE.trans (WithBot.coe_le_coe.mpr (by linarith only [hl]))
  · change p.val u.U.B ((2:ℤ) • u.Z) ≤ _
    rw [p.scalar _ _ (by norm_num : (2:ℤ) ≠ 0),b]
    exact u.feeZ.trans (WithBot.coe_le_coe.mpr (by linarith only [hr]))
  · have w := u.normE.rescale (by decide : 0 < (2:ℕ))
    push_cast at w
    exact w.mono (by linarith only [e])
  have w := u.normZ.rescale (by decide : 0 < (2:ℕ))
  push_cast at w
  exact w.mono (by linarith only [v])

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}

set_option maxHeartbeats 4000000 in
lemma Book.real_power (H : Book S) (P : Board S X) (hx : x ≠ 0) (n : ℕ) :
    H.real (P.pow n) (tpow x n) = n * H.real P x := by
  apply WithBot.coe_eq_coe.mp
  rw [← H.val_eq_real _ (tensor_nonzero hx n),H.power,H.val_eq_real _ hx,
    ← WithBot.coe_nsmul,nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
lemma many_splits [Nonempty S] (u : ¬ Tested p.book) :
    ∃ (D : Finset S) (a : ℝ), D.Nonempty ∧ 0 ≤ a ∧ ∀ n, 0 < n → Nonempty (Split p D n a) := by
  unfold Tested at u
  push Not at u
  obtain ⟨X,_,B,T,ht,m,hm,h⟩ := u
  obtain ⟨a,ha,l⟩ := Arch.exists_rate T
  let D := insert (Classical.arbitrary S) B.finite_supp.toFinset
  have hd : D.Nonempty := Finset.insert_nonempty ..
  have hs : B.supp ⊆ D := fun x hx => Finset.mem_insert_of_mem
    (B.finite_supp.mem_toFinset.mpr hx)
  refine ⟨D,a,hd,ha,?_⟩
  intro n hn
  obtain ⟨E,Z,e,k,c⟩ := h n
  rw [← Nat.cast_pow] at e
  refine create_split (tensor_nonzero ht n) hd ((B.supp_pow n).trans hs) hn
    (pow_pos hm n) ha (l.tpow n) e ?_ ?_
  · rw [Nat.cast_pow,Real.log_pow,← mul_sub_one]
    exact k
  rw [p.book.real_power _ ht,← mul_sub_one]
  exact c

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}

set_option maxHeartbeats 4000000 in
theorem failed_test [Nonempty S] (h : ¬ Tested p.book) :
    ∃ T : Pack S, Nonempty (Fork p T) := by
  obtain ⟨D,a,hd,_,e⟩ := many_splits h
  obtain ⟨k,hk⟩ := exists_nat_gt (2*a+3)
  let c := 10 + 2*p.tile (flag D)
  have hc : 0 ≤ c := by have := p.tile_pos (flag D);unfold c; positivity
  obtain ⟨n,b⟩ := exists_nat_gt (max 3 (max (10+p.tile (flag D)+c*(k-1:ℝ)) (200+2*log 2)))
  have hn := (le_max_left _ _).trans b.le
  have z := (le_max_right ..).trans b.le
  have f := (le_max_right ..).trans z
  have g : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hn)
  obtain ⟨u⟩ := e _ g
  apply u.fork hd hn hc le_rfl ((le_max_left ..).trans z)
  · linarith only [f]
  linarith only [mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg n),f]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

structure Layer (w : I → Tariff S) (μ : I → ℝ) (γ : ℝ)
    (U : Pack S) (c : I → ℝ) (a : ℝ) (k n : ℕ) where
  J : Type
  [finite : Fintype J]
  small : Fintype.card J ≤ (n+1)^k
  d : ℕ
  pos : 0 < d
  term : J → (Fin n → U.X) → ℤ
  grade : J → ℤ
  total : (d:ℤ) • tpow U.x n = ∑ j, term j
  cost : ∀ j i, (w i).val (U.B.pow n) (term j) ≤ ↑(n*c i - μ i*grade j)
  size : ∀ j, Arch (term j) (log d + n*a + γ*grade j)

instance instP52Layerfinite : (fun {α : Sort _} (_ : α) => α) (@Layer.finite) := @Layer.finite

def Shred (w : I → Tariff S) (μ : I → ℝ) (γ : ℝ)
    (x : Tile S) (c : I → ℝ) (a : ℝ) (l : ℕ) : Prop :=
  ∃ U : Pack S, Tile.make U = x ∧ (∀ i, (2:ℤ)^l ∣ U.x i) ∧
    ∃ k : ℕ, ∀ n : ℕ, Nonempty (Layer w μ γ U c a k n)

set_option maxHeartbeats 4000000 in
lemma Layer.weaken (u : Layer w μ γ U c a k n)
    (h : ∀ i, c i ≤ e i) (g : a ≤ b) : Nonempty (Layer w μ γ U e b k n) :=
  ⟨{ u with
    cost := fun j i => (u.cost j i).trans (WithBot.coe_le_coe.mpr
      (by gcongr; exact h i))
    size := fun j => (u.size j).mono (by gcongr) }⟩

set_option maxHeartbeats 4000000 in
lemma Shred.mono (u : Shred w μ γ x c a n)
    (h : ∀ i, c i ≤ e i) (g : a ≤ b) (r : m ≤ n) : Shred w μ γ x e b m := by
  obtain ⟨U,s,v,k,t⟩ := u
  exact ⟨U,s,fun i => (pow_dvd_pow 2 r).trans (v i),k,fun d => (t d).some.weaken h g⟩

set_option maxHeartbeats 4000000 in
lemma Shred.plain (h : ∀ i, (w i).cost U ≤ c i) (hu : Arch U.x a) :
    Shred w μ γ (Tile.make U) c a 0 := by
  refine ⟨U,rfl,by simp,0,fun n => ⟨⟨Unit,by simp,1,by decide,
    fun _ => tpow U.x n,fun _ => 0,by simp,?_,?_⟩⟩⟩
  · intro _ i
    simp only [Int.cast_zero,mul_zero,sub_zero]
    apply (w i).book.power_le
    rw [Tariff.to_book,Tariff.known]
    exact WithBot.coe_le_coe.mpr (h i)
  intro _
  simpa using hu.tpow n

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

def unzipPower {X Y : Type} (n : ℕ) :
    (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
  ⟨fun f => (Prod.fst ∘ f, Prod.snd ∘ f),fun t i => (t.1 i,t.2 i),fun _ => rfl,fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
lemma unzip_rel (s : S) (x y : Fin n → U.X × V.X) :
    ((U.B.prod V.B).pow n).rel s x y ↔
    ((U.B.pow n).prod (V.B.pow n)).rel s (unzipPower n x) (unzipPower n y) :=
  ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
    fun h i => ⟨h.1 i,h.2 i⟩⟩

set_option maxHeartbeats 4000000 in
lemma Arch.rename {X Y : Type} [Finite X] [Finite Y] {f : X → ℤ}
    (h : Arch f a) (t : Y ≃ X) : Arch (f ∘ t) a := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [Arch,weight_eq] at h ⊢
  exact (Equiv.sum_comp t (fun x => (f x:ℝ)^2)).le.trans h

set_option maxHeartbeats 4000000 in
lemma Layer.pair (u : Layer w μ γ U c a k n) (v : Layer w μ γ V e b m n) :
    Nonempty (Layer w μ γ (U.pair V) (c+e) (a+b) (k+m) n) := by
  let f (ij : u.J × v.J) := tmul (u.term ij.1) (v.term ij.2) ∘ unzipPower n
  refine ⟨⟨u.J × v.J,?_,u.d*v.d,mul_pos u.pos v.pos,f,
    fun ij => u.grade ij.1 + v.grade ij.2,?_,?_,?_⟩⟩
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul u.small v.small
  · funext z
    change Fin n → U.X × V.X at z
    have p := congrFun u.total (unzipPower n z).1
    have q := congrFun v.total (unzipPower n z).2
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at p q
    change ((↑(u.d*v.d):ℤ) * ∏ i, U.x (z i).1 * V.x (z i).2) = (∑ ij, f ij) z
    rw [Nat.cast_mul,Finset.prod_mul_distrib,mul_mul_mul_comm,Finset.sum_apply,
      Fintype.sum_prod_type]
    have r := congrArg₂ (· * ·) p q
    rw [Finset.sum_mul_sum] at r
    exact r
  · rintro ⟨j,h⟩ i
    apply le_trans ((w i).book.val_eq (e:=unzipPower n) (unzip_rel (U:=U) (V:=V))
      (x:=tmul (u.term j) (v.term h)) (fun _ => rfl)).le
    apply le_trans ((w i).book.product (u.cost j i) (v.cost h i))
    exact WithBot.coe_le_coe.mpr (by simp only [Pi.add_apply,Int.cast_add]; linarith)
  rintro ⟨i,j⟩
  apply (((u.size i).tmul (v.size j)).rename (unzipPower n)).mono
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast u.pos.ne') (by exact_mod_cast v.pos.ne'),
    Int.cast_add]
  linarith

end
end Ledger
end

section
namespace Ledger.Shred
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

set_option maxHeartbeats 4000000 in
lemma mul (h : Shred w μ γ x c a n) (g : Shred w μ γ y e b m) :
    Shred w μ γ (x*y) (c+e) (a+b) (n+m) := by
  obtain ⟨U,rfl,u,k,t⟩ := h
  obtain ⟨V,rfl,v,l,s⟩ := g
  refine ⟨U.pair V,rfl,fun i => ?_,k+l,fun d => (t d).some.pair (s d).some⟩
  rw [pow_add]
  exact mul_dvd_mul (u i.1) (v i.2)

set_option maxHeartbeats 4000000 in
lemma one : Shred w μ γ 1 0 0 0 := by
  apply plain (U:=Pack.idle S)
  · intro i
    simp [Tariff.cost]
  change Arch (1 : Unit → ℤ) 0
  simp [Arch,weight_eq]

set_option maxHeartbeats 4000000 in
lemma power (h : Shred w μ γ x c a n) (k : ℕ) :
    Shred w μ γ (x^k) (fun i => k*c i) (k*a) (k*n) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact one
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    simp_rw [add_mul,one_mul]
    exact ih.mul h

set_option maxHeartbeats 4000000 in
lemma prod {J : Type} {f : J → Tile S} (u : Finset J)
    (h : ∀ j ∈ u, Shred w μ γ (f j) c a n) :
    Shred w μ γ (∏ j ∈ u, f j) (fun i => u.card*c i) (u.card*a) (u.card*n) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact one
  | @insert j u hj ih =>
    have e := (h j (Finset.mem_insert_self ..)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,Nat.succ_mul,Nat.cast_succ,
      Nat.add_comm (_*n) n,add_mul,one_mul,add_comm (_*a) a]
    simp_rw [add_mul,one_mul,add_comm (_ * c _) (c _)]
    exact e

end
end Ledger.Shred
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

set_option maxHeartbeats 4000000 in
lemma Board.send_power {X : Type} (P : Board S X) (u : S → R) (n : ℕ) :
    (P.map u).pow n = (P.pow n).map u := by
  apply Ledger.Board.ext; intro s x y
  exact ⟨fun h t ht i => h i t ht,fun h i t ht => h t ht i⟩

set_option maxHeartbeats 4000000 in
lemma Tariff.val_pull {X : Type} [Finite X] (q : Tariff R) (u : S → R)
    (P : Board S X) (x : X → ℤ) : (q.pull u).val P x = q.val (P.map u) x := by
  by_cases h : x = 0
  · simp [h]
  rw [Tariff.live _ _ h,Tariff.live _ _ h,Tariff.pull_cost]
  rfl

set_option maxHeartbeats 4000000 in
lemma Shred.send {v : I → Tariff R} (f : S → R)
    (h : Shred (fun i => (v i).pull f) μ γ x c a n) :
    Shred v μ γ (Tile.send f x) c a n := by
  obtain ⟨U,rfl,u,k,t⟩ := h
  refine ⟨U.send f,rfl,u,k,fun d => ?_⟩
  obtain ⟨r⟩ := t d
  refine ⟨⟨r.J,r.small,r.d,r.pos,r.term,r.grade,r.total,?_,r.size⟩⟩
  intro j i
  change (v i).val ((U.B.map f).pow d) (r.term j) ≤ _
  rw [Board.send_power,← Tariff.val_pull]
  exact r.cost j i

set_option maxHeartbeats 4000000 in
lemma Tariff.at_one_site (q : Tariff R) (r : R) (U : Pack S) :
    (q.pull (fun _ : S => r)).cost U = 0 := by
  rw [Tariff.pull_cost]
  apply q.one_site (s:=r)
  rintro z ⟨x,y,h⟩
  exact Classical.byContradiction fun k => h (fun _ e => (k e.symm).elim)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

set_option maxHeartbeats 4000000 in
lemma Arch.bit {J : Type} [Finite J] [Nonempty J] :
    Arch (shared J (Fin 2) ℤ) 1 := by
  let _ := Fintype.ofFinite J
  have h (u : J → Fin 2) : ((shared J (Fin 2) ℤ u:ℤ):ℝ)^2 =
      shared J (Fin 2) ℝ u * 1 := by simp [shared,ite_pow]
  rw [Arch,weight_eq]
  simp_rw [h]
  rw [Board.shared_sum (fun _ => (1:ℝ))]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one]
  linarith only [Real.add_one_le_exp 2]

set_option maxHeartbeats 4000000 in
lemma Shred.flagged (D : Finset S) (hd : D.Nonempty) :
    Shred w μ γ (flag D) (fun i => (w i).tile (flag D)) 1 0 := by
  let _ : Nonempty ↥D := hd.to_subtype
  apply plain (U:=Pack.diag (Subtype.val : ↥D → S) (Fin 2)) (fun _ => le_rfl)
  exact Arch.bit

def Menu.Limited (B : Menu S) (a : ℝ) := ∀ x ∈ B.val, Arch (Tile.read x).x a

set_option maxHeartbeats 4000000 in
lemma Menu.limit_exists (B : Menu S) : ∃ a, 0 ≤ a ∧ B.Limited a := by
  refine ⟨∑ x ∈ B.val, weight (Tile.read x).x,Finset.sum_nonneg
    (fun _ _ => weight_nn _),fun x hx => ?_⟩
  have h := Finset.single_le_sum (f:=fun y => weight (Tile.read y).x)
    (fun _ _ => weight_nn _) hx
  apply Arch.mono (a:=weight (Tile.read x).x) _ h
  exact (by linarith [weight_nn (Tile.read x).x] :
    weight (Tile.read x).x ≤ 2*weight (Tile.read x).x + 1).trans (Real.add_one_le_exp _)

end
end Ledger
end

section
namespace Ledger.Shred
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}
open Menu
open scoped Pointwise

set_option maxHeartbeats 4000000 in
lemma flags {J : Type} (d : J → Finset S) (u : Finset J)
    (h : ∀ j ∈ u, (d j).Nonempty) :
    Shred w μ γ (∏ j ∈ u, flag (d j)) (fun i => (w i).tile (∏ j ∈ u, flag (d j))) u.card 0 := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,Tariff.tile_one]
    exact one
  | @insert j u hj ih =>
    have v := (flagged (w:=w) (μ:=μ) (γ:=γ) (d j) (h j (Finset.mem_insert_self ..))).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one, add_comm _ (1:ℝ)]
    simp_rw [Tariff.tile_mul]
    exact v

set_option maxHeartbeats 4000000 in
lemma of_power {B : Menu S} (h : B.Limited a) (u : x ∈ (B^n).val) :
    Shred w μ γ x (fun i => n*(w i) B) (n*a) 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at u
    simp only [u,Nat.cast_zero,zero_mul]
    exact one
  | succ n ih =>
    rw [pow_succ] at u
    obtain ⟨y,g,z,l,rfl⟩ := mem_mul.mp u
    have f : Shred w μ γ z (fun i => w i B) a 0 := by
      have r : ∀ i, (w i).cost z.read ≤ w i B := by
        intro i
        rw [Tariff.cost,Tile.make_read]
        exact (w i).given (Gives.of_mem l)
      simpa only [Tile.make_read] using (plain (γ:=γ) (μ:=μ) r (h z l))
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (ih g).mul f

set_option maxHeartbeats 4000000 in
lemma sent {B : Menu R} (v : R → S) (h : B.Limited a) (u : x ∈ (Menu.send v (B^n)).val) :
    Shred w μ γ x (fun i => n*(w i).pull v B) (n*a) 0 := by
  obtain ⟨y,g,rfl⟩ := Finset.mem_image.mp u
  apply Shred.send
  exact of_power h g

end
end Ledger.Shred
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

structure Stretch {S R : Type} (i : S → R) where
  z : Tariff S → Tariff R
  s : Tariff S → ℝ
  pos : ∀ q, 0 < s q
  scale : ∀ q, (z q).pull i = q.scale (s q) (pos q).le
  μ : Tariff S → ℝ
  nn : ∀ q, 0 ≤ μ q
  γ : ℝ
  damp : 0 ≤ γ

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

def Backed (g : Stretch i) (A : Menu R) (C : Menu S) (a : ℝ) (n : ℕ) :=
  ∀ x ∈ A.val, Shred g.z g.μ g.γ x (fun q => g.s q * q C) a n

namespace Backed

set_option maxHeartbeats 4000000 in
lemma weaken (h : Backed g A C a n) (u : ∀ q : Tariff S, q C ≤ q D)
    (e : a ≤ b) (k : m ≤ n) : Backed g A D b m := fun x hx =>
  (h x hx).mono (fun q => mul_le_mul_of_nonneg_left (u q) (g.pos q).le) e k

set_option maxHeartbeats 4000000 in
lemma mul (h : Backed g A C a n) (v : Backed g B D b m) :
    Backed g (A*B) (C*D) (a+b) (n+m) := by
  intro x hx
  obtain ⟨y,e,z,f,rfl⟩ := mem_mul.mp hx
  refine ((h _ e).mul (v _ f)).mono ?_ le_rfl le_rfl
  intro q
  simp only [Pi.add_apply,q.times,mul_add,le_refl]

set_option maxHeartbeats 4000000 in
lemma alt (h : Backed g A C a n) (v : Backed g B D b m) :
    Backed g (Menu.alt A B) (Menu.alt C D) (max a b) (min n m) := by
  intro x hx
  rcases Finset.mem_union.mp hx with t|t
  · exact h.weaken (fun q => by rw [q.either]; exact le_max_left ..)
      (le_max_left ..) (min_le_left ..) x t
  exact v.weaken (fun q => by rw [q.either]; exact le_max_right ..)
    (le_max_right ..) (min_le_right ..) x t

set_option maxHeartbeats 4000000 in
lemma one : Backed g 1 1 0 0 := by
  intro x hx
  simp only [mem_one.mp hx,Tariff.neutral,mul_zero]
  exact Shred.one

set_option maxHeartbeats 4000000 in
lemma power (h : Backed g A C a n) (k : ℕ) :
    Backed g (A^k) (C^k) (k*a) (k*n) := by
  induction k with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using (one (g:=g))
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,Nat.succ_mul,add_mul,one_mul]
    exact ih.mul h

set_option maxHeartbeats 4000000 in
lemma sent (g : Stretch i) (h : C.Limited a) (k : ℕ) :
    Backed g (Menu.send i (C^k)) (C^k) (k*a) 0 := by
  intro x hx
  refine (Shred.sent (w:=g.z) (μ:=g.μ) (γ:=g.γ) i h hx).mono ?_ le_rfl le_rfl
  intro q
  rw [g.scale,Tariff.scale_at,q.power,mul_left_comm]

end Backed

end Ledger

end
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

open Filter

set_option maxHeartbeats 4000000 in
lemma enclose [Nonempty S] (D : Finset (ℕ × Tile S)) (B : Menu S) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (f : S → R) (g : R → S),
      Function.LeftInverse f g ∧ (∀ d ∈ D, Tile.Inside g d.2) ∧
      Menu.send g (Menu.send f B) = B := by
  let U := D.image Prod.snd ∪ B.val
  let s := Classical.arbitrary S
  let K : Finset S := insert s (U.biUnion fun x => x.read.rangeSet)
  let a : ↥K := ⟨s,Finset.mem_insert_self ..⟩
  let f : S → ↥K := fun x => if h : x ∈ K then ⟨x,h⟩ else a
  let g : ↥K → S := Subtype.val
  have h : Function.LeftInverse f g := by intro x; simp [g,f]
  have k (x : Tile S) (hx : x ∈ U) : Tile.Inside g x := by
    intro t ht
    have e : t ∈ K := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨x,hx,(x.read.mem_rangeSet t).mpr ht⟩)
    exact ⟨⟨t,e⟩,rfl⟩
  refine ⟨↥K,inferInstance,⟨a⟩,f,g,h,fun d hd => k d.2 (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ hd)),?_⟩
  apply Subtype.ext
  rw [send_val,send_val,Finset.image_image]
  have e : ∀ t ∈ B.val, (Tile.send g ∘ Tile.send f) t = id t :=
    fun t ht => (k t (Finset.mem_union_right _ ht)).restore h
  exact (Finset.image_congr e).trans Finset.image_id

set_option maxHeartbeats 4000000 in
lemma Word.enclosed (k : ∀ d ∈ D, Tile.Inside g d.2)
    (a : Function.LeftInverse f g) (h : Word D n x) : Tile.Inside g x := by
  have u : Tile.send g (Tile.send f x) = x := by
    induction h with
    | nil => simp
    | step h e ih => rw [map_mul,map_mul,ih,(k _ e).restore a]
  exact Eq.mp (congrArg (Tile.Inside g) u) (Tile.inside g (Tile.send f x))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

open Filter

set_option maxHeartbeats 4000000 in
lemma Approx.restricted {U : Pack S} {a b : ℕ} {r : ℝ}
    (h : Approx E n (U.send f).B (U.send f).x a b r)
    (k : Tile.Inside g (Tile.make U)) (e : Function.LeftInverse f g) :
    Approx (sent g E) n U.B U.x a b r := by
  obtain ⟨I,F,p,v,hi,hu,hv,hz⟩ := h
  refine ⟨I,F,p,v,hi,hu,?_,hz⟩
  intro i h
  let W : Pack S := ⟨U.X,U.B,v i,h⟩
  have a : Word E n (Tile.send f (Tile.make W)) := hv i h
  have b : Tile.Inside g (Tile.make W) := Tile.inside_make.mpr ((Tile.inside_make (U:=U)).mp k)
  have t := a.send g
  rw [b.restore e] at t
  exact t

set_option maxHeartbeats 4000000 in
theorem Menu.Compare.everywhere [Nonempty S] (h : Compare A B) : Sim A B := by
  intro D hd ε he a
  obtain ⟨R,_,_,f,g,b,k,l⟩ := enclose D B
  have q : Sim (Menu.send f A) (Menu.send f B) := Compare.sim (Compare.send h f)
  obtain ⟨E,hE,m,u⟩ := q _ (hd.send f) _ he a
  have d := hE.send g
  rw [l] at d
  refine ⟨_,d,m,?_⟩
  filter_upwards [u] with n hn
  refine run_of_packs (Real.one_le_exp (by positivity)) fun U hU => ?_
  have j : Outputs (sent f D) n (U.send f).B (U.send f).x := outputs_pack.mpr (hU.send f)
  exact Approx.restricted (U:=U) (f:=f) (hn _ _ _ j) (hU.enclosed k b) b

end
end Ledger
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

def contextPower (A U V : Menu S) (m : ℕ) := alt (A^m * U^m) (V^m)

set_option maxHeartbeats 4000000 in
lemma group_raise (A U V : Menu S) (m : ℕ) :
    Raises (alt (A*U) V) (contextPower A U V m) m :=
  ((Raises.basic A m).mul (Raises.basic U m)).alt (Raises.basic V m)

def extra (i : S → R) (B : Menu R) (U V : Menu S) (k m : ℕ) :=
  alt (B^k * send i (U^m)) (send i (V^m)) * B

set_option maxHeartbeats 4000000 in
lemma extra_compare {L U V : Menu S} {k : ℕ}
    (h : Compare (send i (L^n)) B) :
    Compare (send i (contextPower L U V (n*k))) (extra i B U V k (n*k)) := by
  apply all_tariffs
  intro p
  have e := p.order h
  unfold contextPower extra
  rw [send_alt,map_mul,p.times,p.either,p.either,p.times,p.times,
    pow_mul,map_pow,p.power,p.power]
  exact le_add_of_le_of_nonneg (max_le_max
    (add_le_add_left (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)) _) le_rfl) (p.positive _)

set_option maxHeartbeats 4000000 in
lemma Backed.extra_run {U V L : Menu S} {k : ℕ} (aU : U.Limited b) (aV : V.Limited b)
    (h : Backed g B (L^n) a m) (ha : a ≤ 0) :
    Backed g (extra i B U V k (n*k)) (contextPower L U V (n*k) * L^n)
      ((n*k:ℕ)*b+a) m := by
  have e := ((h.power k).mul (sent g aU (n*k))).alt (sent g aV (n*k))
  rw [← pow_mul] at e
  refine (e.mul h).weaken (fun _ => le_rfl) ?_ (by omega)
  apply add_le_add_left
  exact max_le (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ha)) le_rfl

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

open Dyad

def dim (x : Tile S) := Nat.card x.read.X

set_option maxHeartbeats 4000000 in
lemma dim_make (U : Pack S) : dim (Tile.make U) = Nat.card U.X := by
  obtain ⟨e,_,_⟩ := Tile.make_eq.mp (Tile.make_read (Tile.make U))
  exact Nat.card_congr e

set_option maxHeartbeats 4000000 in
lemma dim_mul (x y : Tile S) : dim (x*y) = dim x * dim y := by
  rw [← Tile.make_read x,← Tile.make_read y,← Tile.make_pair,dim_make,dim_make,dim_make]
  exact Nat.card_prod _ _

set_option maxHeartbeats 4000000 in
lemma dim_one : dim (1 : Tile S) = 1 := by
  rw [← Tile.make_idle,dim_make]
  exact show Nat.card Unit = 1 by simp

set_option maxHeartbeats 4000000 in
lemma dim_pow (x : Tile S) (k : ℕ) : dim (x^k) = dim x ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,dim_one]
  | succ k ih => rw [pow_succ,pow_succ,dim_mul,ih]

def FitsWord (D : Finset (ℕ × Tile S)) (k : ℕ) :=
  ∀ d ∈ D, (dim d.2 : ℝ) ≤ box (k*d.1)

variable {J : Finset (ℕ × Tile S)} {k : ℕ}

set_option maxHeartbeats 4000000 in
lemma Valid.dim_bound (h : Valid J C) : ∃ k, FitsWord J k := by
  let cost : ℕ × Tile S → ℕ := fun d => dim d.2
  obtain ⟨r,hr⟩ := Dyad.unbounded ((J.sup cost : ℕ):ℝ)
  refine ⟨r,?_⟩
  intro d hd
  have H : cost d ≤ J.sup cost := Finset.le_sup hd
  have K : 0 < d.1 := (h d hd).1
  have P : (cost d:ℝ) ≤ box r := (Nat.cast_le.mpr H).trans hr
  exact P.trans (Dyad.mono (Nat.le_mul_of_pos_right r K))

set_option maxHeartbeats 4000000 in
lemma FitsWord.raise (h : FitsWord J k) (m : ℕ) : FitsWord (raised J m) (k*m) := by
  rintro _ hd
  obtain ⟨⟨a,x⟩,hx,rfl⟩ := Finset.mem_image.mp hd
  change (dim (x^m):ℝ) ≤ box (k*m*a)
  rw [dim_pow,Nat.cast_pow,Nat.mul_right_comm,Dyad.mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h _ hx) _

set_option maxHeartbeats 4000000 in
lemma FitsWord.word (h : FitsWord J k) {x : Tile S} (v : Word J n x) :
    (dim x:ℝ) ≤ box (k*n) := by
  induction v with
  | nil => simp [dim_one]
  | @step m j x y _ l ih =>
    rw [dim_mul,Nat.cast_mul,Nat.mul_add,Dyad.add]
    have p : (dim y:ℝ) ≤ box (k*j) := h (j,y) l
    exact mul_le_mul ih p (Nat.cast_nonneg (dim y)) (Dyad.pos (k*m)).le

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

open Dyad

set_option maxHeartbeats 4000000 in
lemma extra_cost (L U V : Menu S) {δ : ℝ} (h : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, Pieces (contextPower L U V (n*k) * L^n)
      ((alt (L*U) V)^(n*k)) (exp (δ*↑(n*k))) := by
  obtain ⟨r,e⟩ := Pieces.coordinates L 1
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (log 2*r/δ))
  have key := (div_lt_iff₀ h).mp ((le_max_right ..).trans_lt hk)
  refine ⟨k,by exact_mod_cast ((le_max_left ..).trans_lt hk),fun j => ?_⟩
  have a : Pieces (contextPower L U V (j*k)) ((alt (L*U) V)^(j*k)) 1 := by
    simpa only [send_id,contextPower] using (Pieces.id (L^(j*k))).context le_rfl id U V
  have b := a.mul (e.power j)
  rw [one_pow,mul_one,one_mul,← Dyad.mul,← Dyad.expo] at b
  refine b.bigger (Real.exp_le_exp.mpr ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left key.le (Nat.cast_nonneg j)]

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

open Filter Dyad
variable {J : Finset (ℕ × Tile S)} {ε : ℝ} {L : Menu S}

def Prepared (J : Finset (ℕ × Tile S)) (B : Menu S) (ε : ℝ) (a : ℕ) :=
  ∃ E, Valid E B ∧ ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, Run J E n (a*n) (b*n) (exp (ε*n))

set_option maxHeartbeats 4000000 in
lemma Prepared.finish {p : ℕ} (q : Prepared (raised J m) L (ε/2*m) (p*m+1))
    (hm : 0 < m) (h : Pieces L (C^m) (exp (ε/2*m))) :
    Batches J C ε p := by
  obtain ⟨E,hE,b,hb⟩ := q
  obtain ⟨F,hF,hg⟩ := Combo.given hE h hm (Real.exp_pos _).le
  obtain ⟨l,hl⟩ := hF.output_bound
  obtain ⟨K,hK⟩ := rate_bound ε
  refine ⟨m,hm,F,hF,p*m+K*m+l*m+b+2,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with j hj hp x hx U hu
  have hw : Word (raised J m) j (Tile.make U) := hu.symm ▸ hx.raised m
  have e := hj _ U.B U.x (outputs_pack.mpr hw)
  have z : p*(m*j)+1 ≤ (p*m+1)*j := by rw [Nat.succ_mul,← Nat.mul_assoc]; omega
  have t := hK (m*j)
  rw [← rate_split] at t
  have v := Approx.convert_cost (U:=U) (e.weaken (Finset.Subset.refl E) z le_rfl le_rfl)
    (by positivity) t (fun _ g => hg g) (l:=l*(m*j)) (fun {_ _ _ _} => hl)
  rw [rate_split] at v
  refine v.weaken (Finset.Subset.refl F) le_rfl ?_ le_rfl
  simp only [Nat.add_mul,← Nat.mul_assoc]
  omega

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

 
def TraceTransfer : Prop :=
  ∀ {S R : Type} {i : S → R} {r : R → S} (_ : Function.LeftInverse r i)
    (g : Stretch i) {A C : Menu S} {B : Menu R}
    {D : Finset (ℕ × Tile S)} {p d w : ℕ} {ε : ℝ},
    Sim (Menu.send i A) B → Backed g B C (-32 * w) w →
      Valid D A → FitsWord D d → 32 * (p+d+1) ≤ w →
      0 < ε → Prepared D C ε p

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {r : R → S} {A C L Y : Menu S} {B : Menu R}
  {D : Finset (ℕ × Tile S)} {p d w m : ℕ} {ε : ℝ}

set_option maxHeartbeats 4000000 in
lemma TraceTransfer.batch (h : TraceTransfer) (g : Stretch i) (hr : Function.LeftInverse r i)
    (hd : Valid D A) (hf : FitsWord D d)
    (hA : Raises A C m) (j : Sim (send i C) B)
    (k : Backed g B L (-32 * w) w)
    (t : Pieces L (Y^m) (exp (ε/2*m))) (hm : 0 < m) (he : 0 < ε)
    (hw : 32*(p+d+2)*m ≤ w) :
    Batches D Y ε p := by
  have e : 32 * (p*m+1+d*m+1) ≤ w := by
    simp only [Nat.mul_assoc, Nat.add_mul] at hw
    omega
  exact (h hr g j k (hd.raised hA) (hf.raise m) e (by positivity : 0 < ε/2*m)).finish hm t

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}

def packOptions (v : Finset (Tile S)) : Menu S := ⟨insert 1 v, Finset.insert_nonempty ..⟩

def Affordable (D : Finset (ℕ × Tile S)) (C : Menu S) :=
  ∀ d ∈ D, 0 < d.1 ∧ ∀ q : Tariff S, q.tile d.2 ≤ d.1*q C

set_option maxHeartbeats 4000000 in
lemma sim_of_prices (h : ∀ q : Tariff S, q A ≤ q B) : Sim A B := by
  rcases isEmpty_or_nonempty S with z|z
  · refine Sim.basic (fun x _ => ?_)
    rw [← Tile.make_read x]
    exact Built.pack.mp (Built.pure B (fun s => isEmptyElim s))
  exact Compare.everywhere (all_tariffs h)

set_option maxHeartbeats 4000000 in
lemma give_sized (e : Gives A x) (h : 0 < n) : Gives (A^n) x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [pow_succ]
  simpa using (Gives.minimum (A^j)).mul e

set_option maxHeartbeats 4000000 in
lemma Affordable.funded (h : Affordable D C) : ∃ U, Valid D U := by
  refine ⟨packOptions (D.image Prod.snd),fun d hd =>
    ⟨(h d hd).1,give_sized (.of_mem ?_) (h d hd).1⟩⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd)

set_option maxHeartbeats 4000000 in
lemma Affordable.level (h : Affordable D C) :
    ∃ m : ℕ, 0 < m ∧ ∃ U, Valid (raised D m) U ∧ Sim U (C^m) := by
  let m := ∏ d ∈ D, d.1
  have hm : 0 < m := Finset.prod_pos fun d hd => (h d hd).1
  have divides (d) (hd : d ∈ D) : m / d.1 * d.1 = m :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem Prod.fst hd)
  let f (d : ℕ × Tile S) := d.2^(m/d.1)
  let U := packOptions (D.image f)
  refine ⟨m,hm,U,?_,sim_of_prices ?_⟩
  · rintro _ hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have a : Gives U (f d) :=
      .of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))
    refine ⟨(h d hd).1,?_⟩
    have b := a.pow d.1
    dsimp only [f] at b
    rw [← pow_mul,divides d hd] at b
    exact b
  intro q
  refine q.upper (fun x hx => ?_)
  rcases Finset.mem_insert.mp hx with rfl|e
  · rw [Tariff.tile_one]
    exact q.positive _
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp e
  dsimp only [f]
  rw [q.tile_pow,q.power]
  refine (mul_le_mul_of_nonneg_left ((h _ hd).2 q) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← Nat.cast_mul,divides _ hd]

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}

abbrev Graded (S : Type) := Finset (ℕ × ℤ × Tile S)

variable {H K : Graded S} {i j : ℤ} {u : Tariff S → ℝ}

def Rated (H : Graded S) (C : Menu S) (u : Tariff S → ℝ) : Prop :=
  ∀ t ∈ H, 0 < t.1 ∧ ∀ q : Tariff S, q.tile t.2.2 ≤ t.1*q C - u q * t.2.1

inductive GWord (H : Graded S) : ℕ → ℤ → Tile S → Prop
  | nil : GWord H 0 0 1
  | atom {n : ℕ} {j : ℤ} {x : Tile S} : (n,j,x) ∈ H → GWord H n j x
  | join {m n : ℕ} {i j : ℤ} {x y : Tile S} :
      GWord H m i x → GWord H n j y → GWord H (m+n) (i+j) (x*y)

set_option maxHeartbeats 4000000 in
lemma GWord.mono (h : GWord H n i x) (l : H ⊆ K) : GWord K n i x := by
  induction h with
  | nil => exact .nil
  | atom a => exact .atom (l a)
  | join _ _ a b => exact .join a b

namespace Counts

def len (v : ↥H → ℕ) := ∑ a, v a * a.val.1
def grade (v : ↥H → ℕ) : ℤ := ∑ a, (v a : ℤ) * a.val.2.1
def out (v : ↥H → ℕ) : Tile S := ∏ a, a.val.2.2 ^ v a

set_option maxHeartbeats 4000000 in
lemma len_add (v w : ↥H → ℕ) : len (v+w) = len v + len w := by
  simp only [len,Pi.add_apply,add_mul,Finset.sum_add_distrib]

set_option maxHeartbeats 4000000 in
lemma grade_add (v w : ↥H → ℕ) : grade (v+w) = grade v + grade w := by
  simp only [grade,Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]

set_option maxHeartbeats 4000000 in
lemma out_add (v w : ↥H → ℕ) : out (v+w) = out v * out w := by
  simp only [out,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

set_option maxHeartbeats 4000000 in
lemma vector (h : GWord H n i x) : ∃ v : ↥H → ℕ, len v = n ∧ grade v = i ∧ out v = x := by
  induction h with
  | nil => exact ⟨0,by simp [len],by simp [grade],by simp [out]⟩
  | @atom n j x a =>
    let t : ↥H := ⟨(n,j,x),a⟩
    refine ⟨Pi.single t 1,?_,?_,?_⟩
    · simp [len, Pi.single_apply, ite_mul,t]
    · simp [grade, Pi.single_apply, apply_ite, ite_mul,t]
    · simp [out, Pi.single_apply, apply_ite,t]
  | join _ _ a b =>
    obtain ⟨v,rfl,rfl,rfl⟩ := a
    obtain ⟨w,rfl,rfl,rfl⟩ := b
    exact ⟨v+w,len_add ..,grade_add ..,out_add ..⟩

end Counts

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}
variable {H K : Graded S} {i j : ℤ} {u : Tariff S → ℝ}

namespace Counts

def kept (v : (↥H → ℕ) × ℕ) := 0 < len v.1 ∧ grade v.1 = ↑v.2

set_option maxHeartbeats 4000000 in
lemma large_prod {I : Type 1} (q : Tariff S) (K : Finset I) (f : I → Tile S) :
    q.tile (∏ i ∈ K, f i) = ∑ i ∈ K, q.tile (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,q.tile_mul,k]

set_option maxHeartbeats 4000000 in
lemma price (h : Rated H C u) (v : ↥H → ℕ) (q : Tariff S) :
    q.tile (out v) ≤ len v * q C - u q * grade v := by
  rw [out,large_prod,len,grade,Nat.cast_sum,Int.cast_sum,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [q.tile_pow]
  refine (mul_le_mul_of_nonneg_left ((h a.val a.property).2 q) (Nat.cast_nonneg _)).trans ?_
  push_cast
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma empty (h : Rated H C u) {v : ↥H → ℕ} (e : len v = 0) : out v = 1 := by
  refine Finset.prod_eq_one (fun a ha => ?_)
  have k := Finset.single_le_sum (f:=fun b : ↥H => v b * b.val.1)
    (fun _ _ => Nat.zero_le _) ha
  have t := (Nat.eq_zero_of_le_zero (le_trans k e.le))
  rw [(mul_eq_zero.mp t).resolve_right (h a.val a.property).1.ne',pow_zero]

end Counts

end Ledger

end
end
