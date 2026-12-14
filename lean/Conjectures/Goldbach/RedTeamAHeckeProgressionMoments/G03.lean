import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G02

-- Elevate
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable {T S : Op K I}
variable {d : I → ℕ} {x y : Box K I} {z : K}
theorem Hidden.add {n : ℕ} (a : Hidden d x n) (b : Hidden d y n) :
    Hidden d (x+y) n := by
  intro i e
  change x i+y i=0
  rw [a _ e,b _ e,add_zero]
variable [CompleteSpace K]
theorem Pushes.solve (h : Pushes T d) (g : Tight T) (b : Hidden d x 0) :
    ∃ u : Box K I, Hidden d u 0 ∧ x+T u=u := by
  have e := h.summable g b
  refine ⟨∑' n : ℕ, (T^n) x,?_,?_⟩
  · intro i hi
    change atRow i _ = 0
    rw [ContinuousLinearMap.map_tsum _ e]
    have k (n : ℕ) : atRow i ((T^n) x)=0 := h.power b n i (hi.trans (Nat.zero_le _))
    simp only [k,tsum_zero]
  rw [ContinuousLinearMap.map_tsum _ e]
  have y := e.sum_add_tsum_nat_add 1
  simp only [sum_range_one,pow_zero,one_apply_eq_self,pow_succ',mul_apply_eq_comp] at y
  exact y
theorem Pushes.lift (h : Pushes T d) (g : Tight T) (hz : z ≠ 0)
    (b : Hidden d (T x-z • x) 0) :
    ∃ u : Box K I, Hidden d u 0 ∧ T (x+u)=z • (x+u) := by
  obtain ⟨u,t,e⟩ := (h.smul z⁻¹).solve (g.smul _) (b.smul z⁻¹)
  refine ⟨u,t,?_⟩
  have y := congrArg (z • ·) e
  change z • (z⁻¹ • (T x-z • x)+z⁻¹ • T u)=_ at y
  rw [smul_add,smul_inv_smul₀ hz,smul_inv_smul₀ hz,sub_add_eq_add_sub,sub_eq_iff_eq_add] at y
  rw [map_add,y,smul_add,add_comm]
omit [CompleteSpace K] in
theorem Pushes.closed {D : Box K I →ₗ[K] Box K J} {B : Op K J} {c : J → ℕ}
    (h : Pushes B c) (hz : z ≠ 0)
    (link : ∀ w, D (T w) = B (D w)) (p : ∀ w, Hidden d w 0 → Hidden c (D w) 0)
    (a : Hidden c (D x) 0) (b : Hidden d y 0) (e : T (x+y) = z • (x+y)) :
    D (x+y)=0 := by
  apply h.kill _ hz
  · rw [← link,e,map_smul]
  rw [map_add]
  exact a.add (p _ b)
end R44
end
end

-- Cascade
section
noncomputable section
namespace R44
open Finset Filter Topology R42
variable {K I J : Type} [NontriviallyNormedField K]
variable [Fintype J]
variable {p : ℕ}
namespace Transport
variable (D : Transport K I J p)
variable [IsUltrametricDist K] [CompleteSpace K] {d : I → ℕ}
theorem pushes (h : ∀ a i j n, (D.flow.rule 1 a).hit i j → d i ≤ n+1 → d j ≤ n) :
    Pushes D.total d := by
  intro n x b i hi
  have e := D.read_sum x i
  have k (a : J → ℕ) : (D.flow.rule 1 a).row i (D.S.U.get x) = 0 := by
    apply Slot.zero_if
    intro j hj
    rw [Weight.get,b j (h _ _ _ n hj hi),mul_zero]
  simp only [k,mul_zero] at e
  have w := e.unique hasSum_zero
  rw [Weight.get] at w
  exact (mul_eq_zero.mp w).resolve_left (D.S.U.nz i)
variable {L : Op K I} {c : I → K}
theorem masked_pushes (h : ∀ a i j n, (D.flow.rule 1 a).hit i j → d i ≤ n+1 → d j ≤ n)
    (l : Pull L (Equiv.refl _) c) : Pushes (L*D.total) d := by
  intro n x b i hi
  rw [mul_apply_eq_comp,l,Equiv.refl_apply,D.pushes h n x b i hi,mul_zero]
theorem evolve (h : ∀ a i j n, (D.flow.rule 1 a).hit i j → d i ≤ n+1 → d j ≤ n)
    (l : Pull L (Equiv.refl _) c) (lc : ∀ i, ‖c i‖ ≤ 1)
    {x : Box K I} {z : K} (hz : z ≠ 0) (b : Hidden d ((L*D.total) x-z • x) 0) :
    ∃ u : Box K I, Hidden d u 0 ∧ (L*D.total) (x+u)=z • (x+u) :=
  (D.masked_pushes h l).lift (l.tight lc D.tight) hz b
end Transport
end R44
end
end

-- Lattice
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
abbrev Region (V : Type) := (V → Bool) → (V → ℤ) → Prop
structure Key (E : Region V) where
  face : V → Bool
  pos : V → ℤ
  valid : E face pos
theorem Key.ext {E : Region V} {x y : Key E} (h : x.face=y.face) (e : x.pos=y.pos) :
    x=y := by
  cases x
  cases y
  congr
def move (ν : J → V → ℕ) (k : J → ℕ) (i : V) : ℕ := ∑ j, ν j i*k j
theorem move_zero (ν : J → V → ℕ) (i : V) : move ν 0 i=0 := by simp [move]
theorem move_add (ν : J → V → ℕ) (a b : J → ℕ) (i : V) :
    move ν (fun j => a j+p*b j) i = move ν a i+p*move ν b i := by
  simp only [move,mul_add,sum_add_distrib,Finset.mul_sum,mul_left_comm p]
def Step (ν : J → V → ℕ) (q : ℕ) (k : J → ℕ) (u v : V → ℤ) :=
  ∀ i, u i+(move ν k i:ℤ) = (q:ℤ)*v i
def Stays (E : Region V) (ν : J → V → ℕ) (p : ℕ) :=
  ∀ {f u v k}, E f u → Step ν p k u v → E f v
variable (E : Region V) (ν : J → V → ℕ)
def jump (hq : 0 < q) (k : J → ℕ) : Slot (Key E) (Key E) where
  hit x y := x.face=y.face ∧ Step ν q k x.pos y.pos
  unique := by
    rintro x y z ⟨a,b⟩ ⟨c,e⟩
    apply Key.ext (a.symm.trans c)
    funext i
    exact mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity) ((b i).symm.trans (e i))
theorem jump_initial (h : 0 < p) (x y : Key E) :
    (jump E ν (pow_pos h 0) 0).hit x y ↔ x=y := by
  change x.face=y.face ∧ Step ν (p^0) 0 x.pos y.pos ↔ x=y
  simp only [Step,move_zero,pow_zero,Nat.cast_zero,add_zero,Nat.cast_one,one_mul]
  exact ⟨fun e => Key.ext e.1 (funext e.2),by rintro rfl;exact ⟨rfl,fun _ => rfl⟩⟩
end R45
end
end

-- ProjectKeys
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
theorem select_of_inj {I B K : Type} [Fintype B] [NontriviallyNormedField K]
    (R : Slot I I) (σ : I ≃ I) (f : I → B) (w : B → K) (g : B → K)
    (h : ∀ i j, R.hit (σ i) i → R.hit (σ j) j → f i=f j → i=j)
    (on : ∀ i, R.hit (σ i) i → g (f i)=w (f i))
    (off : ∀ b, (¬∃ i, f i=b ∧ R.hit (σ i) i) → g b=0) :
    Selected R σ (fun i => w (f i)) (∑ b, g b) := by
  classical
  let U := {i | R.hit (σ i) i}
  have e : Function.Injective (fun i : U => f i.val) :=
    fun i j t => Subtype.ext (h _ _ i.property j.property t)
  have : Finite U := Finite.of_injective _ e
  have u : U.Finite := Set.finite_coe_iff.mp this
  let s := u.toFinset
  have b : ∀ i, i ∈ s ↔ R.hit (σ i) i := fun i => u.mem_toFinset
  refine ⟨s,b,?_⟩
  rw [← sum_subset (subset_univ (s.image f)) (f:=g) (by
    intro v _ hv
    exact off v fun ⟨i,a,t⟩ => hv (mem_image.mpr ⟨i,(b _).mpr t,a⟩))]
  rw [sum_image (show Set.InjOn f (s : Set I) from
    fun x hx y hy => h _ _ ((b _).mp hx) ((b _).mp hy))]
  exact sum_congr rfl fun i hi => (on i ((b _).mp hi)).symm
theorem step_fix {u : V → ℤ} {k : J → ℕ} {ν : J → V → ℕ} :
    Step ν q k u u ↔ ∀ i, (move ν k i : ℤ) = ((q:ℤ)-1)*u i := by
  unfold Step
  simp only [sub_mul,one_mul]
  exact forall_congr' (fun _ => by omega)
theorem fixed_eq {E : Region V} {x y : Key E} {k : J → ℕ} {ν : J → V → ℕ}
    (hq : 1 < q) (a : Step ν q k x.pos x.pos) (b : Step ν q k y.pos y.pos)
    (e : x.face=y.face) : x=y := by
  apply Key.ext e
  funext i
  exact mul_left_cancel₀ (show (q:ℤ)-1 ≠ 0 by omega)
    (((step_fix.mp a) i).symm.trans (step_fix.mp b i))
end R45
end
end

-- Paths
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
theorem join_steps (e : Stays E ν p) (a b : J → ℕ) (x y : Key E) :
    x.face=y.face ∧ Step ν (p*q) (fun j => a j+p*b j) x.pos y.pos ↔
      ∃ z : Key E, (x.face=z.face ∧ Step ν p a x.pos z.pos) ∧
        (z.face=y.face ∧ Step ν q b z.pos y.pos) := by
  constructor
  · rintro ⟨l,g⟩
    let w (i : V) := (q:ℤ)*y.pos i-move ν b i
    have v : Step ν p a x.pos w := by
      intro i
      have t := g i
      rw [move_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← add_assoc,mul_assoc] at t
      unfold w
      rw [mul_sub,eq_sub_iff_add_eq]
      exact t
    exact ⟨⟨x.face,w,e x.valid v⟩,⟨rfl,v⟩,l,fun i => sub_add_cancel _ _⟩
  rintro ⟨z,⟨f,g⟩,t,u⟩
  refine ⟨f.trans t,fun i => ?_⟩
  rw [move_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← add_assoc,g i,
    ← mul_add,u i,mul_assoc]
def paths (e : Stays E ν p) (h : 0 < p) : Flow (Key E) J p where
  rule m := jump E ν (pow_pos h m)
  initial := jump_initial E ν h
  join m a b x y := by
    simp only [jump,pow_one,pow_succ' p m]
    exact join_steps (E:=E) (q:=p^m) e a b x y
theorem path_one (e : Stays E ν p) (h : 0 < p) (k : J → ℕ) (x y : Key E) :
    ((paths (E:=E) e h).rule 1 k).hit x y ↔ x.face=y.face ∧ Step ν p k x.pos y.pos := by
  simp only [paths,jump,pow_one]
def allowable (tor : V → Bool) : Region V := fun f u =>
  ∀ i, tor i = true ∨ (if f i then 1 else 0 : ℤ) ≤ u i
theorem allowed (tor : V → Bool) (ν : J → V → ℕ) (h : 0 < p) :
    Stays (allowable tor) ν p := by
  intro f u v k x y i
  rcases x i with e|e
  · exact Or.inl e
  have eq := y i
  have hp : 0 < (p:ℤ) := by positivity
  right
  cases ha : f i <;> simp only [ha,Bool.false_eq_true,ite_false,ite_true] at e ⊢
  rotate_left
  · have g : 0 < (p:ℤ)*v i := by rw [← eq];omega
    have := pos_of_mul_pos_right g hp.le
    omega
  have g : 0 ≤ (p:ℤ)*v i := by rw [← eq];omega
  exact nonneg_of_mul_nonneg_right g hp
end R45
end
end

-- Axis
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
def faceVal (K : Type) [Field K] (q : ℕ) (b : Bool) : K := if b then -1 else q
def fits (tor b : Bool) (q n : ℕ) := q-1 ∣ n ∧ (tor=true ∨ b=false ∨ n ≠ 0)
open Classical in
def term (K : Type) [Field K] (tor b : Bool) (q n : ℕ) : K :=
  if fits tor b q n then faceVal K q b else 0
theorem fits_of (hq : 1 < q) {n : ℕ} {z : ℤ} {t b : Bool}
    (e : (n:ℤ) = ((q:ℤ)-1)*z) (a : t=true ∨ (if b then 1 else 0 : ℤ) ≤ z) :
    fits t b q n := by
  have h : (0:ℤ) < (q:ℤ)-1 := by omega
  have y : 0 ≤ z := nonneg_of_mul_nonneg_right (e ▸ (Nat.cast_nonneg n)) h
  constructor
  · have s : (n:ℤ) = ((q-1:ℕ):ℤ)*(z.toNat:ℤ) := by
      rw [Int.toNat_of_nonneg y,Nat.cast_sub (by omega),Nat.cast_one,e]
    exact ⟨z.toNat,by exact_mod_cast s⟩
  rcases a with a|a
  · exact Or.inl a
  right
  cases b with
  | false => exact Or.inl rfl
  | true =>
    have v : 0 < z := by simp only [ite_true] at a;omega
    have x : 0 < (n:ℤ) := by rw [e];exact mul_pos h v
    exact Or.inr (by omega)
theorem fits_witness (hq : 1 < q) {n : ℕ} {t b : Bool} (h : fits t b q n) :
    ∃ z : ℤ, (n:ℤ) = ((q:ℤ)-1)*z ∧ (t=true ∨ (if b then 1 else 0 : ℤ) ≤ z) := by
  obtain ⟨⟨m,e⟩,s⟩ := h
  refine ⟨(m:ℤ),?_,?_⟩
  · rw [e,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  rcases s with a|a|a
  · exact Or.inl a
  · rw [a]
    exact Or.inr (Int.natCast_nonneg m)
  have v : m ≠ 0 := by intro j;rw [j,mul_zero] at e;exact a e
  right
  split <;> omega
theorem face_sum (K : Type) [Field K] (tor : Bool) (q n : ℕ) :
    (∑ b : Bool, term K tor b q n) =
      if tor=false ∧ n=0 then (q:K) else if q-1 ∣ n then (q:K)-1 else 0 := by
  classical
  rw [Fintype.sum_bool]
  by_cases h : n=0
  · cases tor <;> simp [term,fits,h,faceVal,sub_eq_add_neg,add_comm]
  by_cases y : q-1 ∣ n <;> simp [term,fits,h,y,faceVal,sub_eq_add_neg,add_comm]
end R45
end
end

-- OrdinaryCell
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable [Fintype V] (tor : V → Bool) (ν : J → V → ℕ)
def count (K : Type) [Field K] (q : ℕ) (k : J → ℕ) :=
  ∏ i, ∑ b : Bool, term K (tor i) b q (move ν k i)
def grade (K : Type) [Field K] (q : ℕ) (f : V → Bool) := ∏ i, faceVal K q (f i)
theorem selected (K : Type) [NontriviallyNormedField K] (pos : 0 < q) (hq : 1 < q)
    (k : J → ℕ) :
    Selected (jump (allowable tor) ν pos k) (Equiv.refl _)
      (fun x => grade K q x.face) (count tor ν K q k) := by
  classical
  rw [count,Fintype.prod_sum]
  apply select_of_inj _ _ Key.face (grade K q)
  · intro x y a b h
    exact fixed_eq (x:=x) (y:=y) hq a.2 b.2 h
  · intro x a
    apply prod_congr rfl
    intro i _
    have g := fits_of hq (step_fix.mp a.2 i) (x.valid i)
    rw [term,ite_eq_left g]
  intro f b
  by_cases e : ∀ i, fits (tor i) (f i) q (move ν k i)
  · choose u r w using fun i => fits_witness hq (e i)
    exact False.elim (b ⟨⟨f,u,w⟩,rfl,rfl,step_fix.mpr r⟩)
  obtain ⟨i,hi⟩ := not_forall.mp e
  apply prod_eq_zero (mem_univ i)
  rw [term,ite_eq_right hi]
open R41
variable [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
def keep (K : Type) [Field K] (t : Bool) (x : F) : K :=
  if t=true ∧ x=0 then 0 else 1
theorem value_axis (t : Bool) (n : ℕ) :
    (∑ b : Bool, term ℂ_[p] t b (Fintype.card F) n) =
      ∑ x : F, keep ℂ_[p] t x * L.rep x^n := by
  rw [face_sum]
  cases t with
  | false =>
    simp only [keep,Bool.false_eq_true,false_and,ite_false,one_mul,true_and,L.orthogonal,Lift.weight]
  | true =>
    by_cases h : n=0
    · rw [h]
      have u (x : F) : keep ℂ_[p] true x = 1 - (if x=0 then 1 else 0) := by
        by_cases y : x=0 <;> simp [keep,y]
      simp [u,sum_sub_distrib]
    simp only [keep,true_and,ite_mul,zero_mul,one_mul,Bool.true_eq_false,false_and,ite_false]
    have e (x : F) : (if x=0 then 0 else L.rep x^n) = L.rep x^n := by
      by_cases y : x=0 <;> simp [y,h]
    simp only [e,L.orthogonal,Lift.weight,ite_eq_right h]
end R45
end
end

-- SizeKey
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
def level (r : V → ℕ) (u : V → ℤ) := ∑ i, r i*(u i).natAbs
def degree (r : V → ℕ) (x : Key E) := level r x.pos
theorem level_ge (h : ∀ i, 0 < r i) (u : V → ℤ) (i : V) : (u i).natAbs ≤ level r u :=
  (Nat.le_mul_of_pos_left _ (h i)).trans (single_le_sum
    (f:=fun j => r j*(u j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
theorem degree_proper (E : Region V) (h : ∀ i, 0 < r i) :
    Proper (degree (E:=E) r) := by
  classical
  intro n
  let X := {x : Key E | degree r x ≤ n}
  have b (x : X) (i : V) : x.val.pos i ∈ Icc (-(n:ℤ)) (n:ℤ) := by
    have v := (level_ge h x.val.pos i).trans x.property
    rw [mem_Icc]
    omega
  let a : X → (V → Bool) × (V → ↥(Icc (-(n:ℤ)) (n:ℤ))) :=
    fun x => (x.val.face,fun i => ⟨_,b x i⟩)
  have k : Function.Injective a := by
    intro x y e
    apply Subtype.ext
    apply Key.ext (congrArg Prod.fst e)
    funext i
    exact congrArg Subtype.val (congrFun (congrArg Prod.snd e) i)
  have : Finite X := Finite.of_injective a k
  have s : X.Finite := Set.finite_coe_iff.mp this
  exact ⟨s.toFinset,fun i hi => s.mem_toFinset.mpr hi⟩
def load (r : V → ℕ) (v : V → ℕ) := ∑ i, r i*v i
theorem load_move (k : J → ℕ) (r : V → ℕ) (ν : J → V → ℕ) :
    load r (move ν k) = ∑ j, load r (ν j)*k j := by
  simp only [load,move,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
theorem low_load (e : ∀ j, load r (ν j) ≤ p) (k : J → ℕ) :
    load r (move ν k) ≤ p*order k := by
  rw [load_move,order,Finset.mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (e i)
end R45
end
end

-- Ledger
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
theorem Step.level_bound {u v : V → ℤ} {a : J → ℕ} (e : Step ν p a u v) (r : V → ℕ) :
    p*level r v ≤ level r u+load r (move ν a) := by
  rw [level,level,load,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,← mul_add]
  apply Nat.mul_le_mul_left
  have t := Int.natAbs_add_le (u i) (move ν a i)
  rw [e i,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at t
  exact t
theorem numeric {p i j n : ℕ} (h : 2 ≤ p) (e : p*j ≤ i+p*n) : 2*j ≤ i+2*n := by
  rcases le_or_gt j n with l|l
  · omega
  have y := Nat.mul_le_mul_right (j-n) h
  rw [Nat.mul_sub,Nat.mul_sub] at y
  omega
structure Chart (p : ℕ) (E : Region V) (ν : J → V → ℕ) where
  r : V → ℕ
  positive : ∀ i, 0 < r i
  step : Stays E ν p
  price : ∀ j, load r (ν j) ≤ p
  large : 5 ≤ p
namespace Chart
variable (C : Chart p E ν)
def table : Layout p (Key E) J where
  flow := paths (E:=E) C.step (by have := C.large;omega)
  w := degree C.r
  finite := degree_proper E C.positive
  cost := by
    intro a x y h
    have t := C.large
    rw [path_one] at h
    exact numeric (p:=p) (by omega) ((h.2.level_bound C.r).trans
      (Nat.add_le_add_left (low_load C.price a) _))
variable [hp : Fact p.Prime] (D : R40.PAdic.Scale p)
def packet := layout D C.table C.large
def space := (C.packet D).S.U
theorem space_val (x : Key E) : (C.space D).val x = eighth D ^ degree C.r x := rfl
theorem norm_space (x : Key E) : ‖(C.space D).val x‖ = base D ^ degree C.r x :=
  (C.packet D).S.norm x
theorem first (k : J → ℕ) (x y : Key E) :
    ((C.packet D).flow.rule 1 k).hit x y ↔ x.face=y.face ∧ Step ν p k x.pos y.pos :=
  path_one (E:=E) C.step hp.out.pos k x y
end Chart
end R45
end
end

-- Characters
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable [Fintype V] (tor : V → Bool) (ν : J → V → ℕ)
open R40.PAdic R41
variable [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
variable {m d : ℕ}
def monomial (v : V → ℕ) (x : V → F) := ∏ i, x i ^ v i
def phase (x : V → F) := ∑ j, monomial (ν j) x
def allowedValue (K : Type) [Field K] (x : V → F) := ∏ i, keep K (tor i) (x i)
omit [Fintype F] [DecidableEq F] in
theorem mono_product (k : Fin m × J → Fin d) (x : V → F) :
    Scale.mono L k (fun j => monomial (ν j) x) =
      ∏ i, L.rep (x i) ^ move ν (collect p (Function.curry k)) i := by
  have e (i : V) : move ν (collect p (Function.curry k)) i =
      Scale.exponent (p:=p) k (fun j => ν j i) := mass_word k _
  simp only [e,Scale.mono,monomial,map_prod,map_pow,← Finset.prod_pow,Scale.exponent,← pow_mul]
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]
variable [DecidableEq V]
theorem eval_count (k : Fin m × J → Fin d) :
    count tor ν ℂ_[p] (Fintype.card F) (collect p (Function.curry k)) =
      ∑ x : V → F, allowedValue tor ℂ_[p] x *
        Scale.mono L k (fun j => monomial (ν j) x) := by
  simp only [count,value_axis L,Fintype.prod_sum,prod_mul_distrib,allowedValue,mono_product]
variable (D : Scale p)
theorem pool_eq [DecidableEq J] {I : Type} (G : Layout p I J) (large : 5 ≤ p)
    (h : Fintype.card F=p^m) (d : ℕ) :
    (layout D G large).pool (count tor ν ℂ_[p] (p^m)) m d =
      ∑ x : V → F, allowedValue tor ℂ_[p] x *
        D.box L m d (fun j => monomial (ν j) x) := by
  rw [convert_pool,← h]
  simp only [eval_count tor ν L,D.box_expand,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm]
end R45
end
end

-- Atoms
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {V W F : Type} [Field F]
def atom [DecidableEq V] (i : V) (n : ℕ) : V → ℕ := fun j => if j=i then n else 0
theorem atom_apply [DecidableEq V] (i : V) (n : ℕ) : atom i n i=n := by simp [atom]
theorem monomial_add [Fintype V] (a b : V → ℕ) (x : V → F) :
    monomial (a+b) x = monomial a x * monomial b x := by
  simp only [monomial,Pi.add_apply,pow_add,prod_mul_distrib]
theorem monomial_atom [Fintype V] [DecidableEq V] (i : V) (n : ℕ) (x : V → F) :
    monomial (atom i n) x=x i^n := by
  unfold monomial
  rw [prod_eq_single i,atom_apply]
  · intro j _ h
    rw [atom,ite_eq_right h,pow_zero]
  simp
theorem load_add [Fintype V] (r a b : V → ℕ) :
    load r (a+b) = load r a+load r b := by
  simp only [load,Pi.add_apply,mul_add,sum_add_distrib]
theorem load_atom [Fintype V] [DecidableEq V] (r : V → ℕ) (i : V) (n : ℕ) :
    load r (atom i n) = r i*n := by
  unfold load
  rw [sum_eq_single i,atom_apply]
  · intro j _ h
    rw [atom,ite_eq_right h,mul_zero]
  simp
def spread [Fintype V] [DecidableEq W] (f : V → W) (v : V → ℕ) : W → ℕ :=
  ∑ i, atom (f i) (v i)
theorem spread_at [Fintype V] [DecidableEq W] {f : V → W} (e : Function.Injective f)
    (v : V → ℕ) (i : V) : spread f v (f i)=v i := by
  classical
  simp [spread,Finset.sum_apply,atom,e.eq_iff]
theorem spread_off [Fintype V] [DecidableEq W] (f : V → W)
    (v : V → ℕ) {j : W} (e : ∀ i, j ≠ f i) : spread f v j = 0 := by
  simp [spread,Finset.sum_apply,atom,e]
theorem spread_load [Fintype V] [Fintype W] [DecidableEq W] (f : V → W)
    (v : V → ℕ) (r : W → ℕ) : load r (spread f v) = load (r ∘ f) v := by
  simp only [spread,load,Finset.sum_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => load_atom r (f i) (v i))
theorem spread_mono [Fintype V] [Fintype W] [DecidableEq W] (f : V → W)
    (v : V → ℕ) (x : W → F) : monomial (spread f v) x=monomial v (x ∘ f) := by
  simp only [spread,monomial,Finset.sum_apply,← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  exact prod_congr rfl (fun i _ => monomial_atom (f i) (v i) x)
end R45
end
end

-- Fibres
section
noncomputable section
namespace R40.PAdic.Scale
open R41 Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 5 ≤ p)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {m d : ℕ}
open Classical
def slot (q i j : ℕ) : ℂ_[p] :=
  if Proj (q-1) i j then
    (if i=0 then (q:ℂ_[p]) else (q:ℂ_[p])-1)*((q:ℂ_[p])-1) else 0
def axis (q h : ℕ) : ℂ_[p] :=
  if ∃ a : ℕ, 2*h=(q-1)*(2*a+1) then (q:ℂ_[p])-1 else 0
def orbit (p : ℕ) (k : Fin m × I → Fin d) := ∑ v, mass (p:=p) k v
def projected (m d : ℕ) (c : I → F) (a b : I → ℕ) :=
  ∑ k : Fin m × I → Fin d, D.entry k * mono L k c *
    slot (p:=p) (Fintype.card F) (exponent (p:=p) k a) (exponent (p:=p) k b)
def oddCut (m d : ℕ) (c : I → F) :=
  ∑ k : Fin m × I → Fin d, D.entry k * mono L k c *
    axis (p:=p) (Fintype.card F) (orbit p k)
omit [Fintype F] [DecidableEq F] [DecidableEq I] in
theorem mono_mul (k : Fin m × I → Fin d) (c : I → F) (t : F) :
    mono L k (fun i => c i*t) = mono L k c * L.rep t ^ orbit p k := by
  simp only [mono,map_mul,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,orbit]
omit hp [DecidableEq I] in
theorem degrees {a b : I → ℕ} (ha : ∀ i, 2*a i + b i = 6) (k : Fin m × I → Fin d) :
    2*exponent (p:=p) k a + exponent (p:=p) k b = 6*orbit p k := by
  unfold exponent orbit
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← mul_assoc,← add_mul,ha]
theorem projected_eq (two : ringChar F ≠ 2) (c : I → F) {a b : I → ℕ}
    (ha : ∀ i, 2*a i + b i = 6) (m d : ℕ) :
    D.projected L m d c a b =
      ∑ x : F, ∑ t : F, D.box L m d (fun i => c i*x^(a i)*t) *
        (quadraticChar F t : ℂ_[p]) := by
  simp only [box_expand,Finset.sum_mul,mono_mul,mono_one,
    Finset.sum_comm (s:=(univ : Finset F)) (t:=(univ : Finset (Fin m × I → Fin d)))]
  apply Finset.sum_congr rfl
  intro k _
  unfold slot
  rw [← L.block two (degrees ha k),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_assoc]
theorem odd_sum_eq (two : ringChar F ≠ 2) (c : I → F) (m d : ℕ) :
    D.oddCut L m d c = ∑ t : F, D.box L m d (fun i => c i*t) *
      (quadraticChar F t : ℂ_[p]) := by
  simp only [box_expand,Finset.sum_mul,mono_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold axis
  rw [← L.gaussian two,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_assoc]
end R40.PAdic.Scale
end
end

-- Grades
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] (C : Chart p E ν) (D : Scale p)
def sign (K : Type) [Field K] (f : V → Bool) : K :=
  ∏ i, if f i then -1 else 1
def toll (K : Type) [Field K] (p : ℕ) (f : V → Bool) : K :=
  ∏ i, if f i then 1 else p
theorem combine (K : Type) [Field K] (p m : ℕ) (f : V → Bool) :
    sign K f*toll K p f ^ m=grade K (p^m) f := by
  rw [sign,toll,← Finset.prod_pow,← prod_mul_distrib,grade]
  apply prod_congr rfl
  intro i _
  cases f i <;> simp [faceVal]
theorem toll_le (f : V → Bool) : ‖toll ℂ_[p] p f‖ ≤ 1 := by
  rw [toll,norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  split
  · rw [norm_one]
  exact IsUltrametricDist.norm_natCast_le_one _ _
theorem sign_le (K : Type) [NormedField K] (f : V → Bool) : ‖sign K f‖ ≤ 1 := by
  rw [sign,norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  split <;> simp
def adjust (p : ℕ) [Fact p.Prime] (E : Region V) : Op ℂ_[p] (Key E) :=
  (exists_pull (Equiv.refl (Key E)) (c:=fun x => toll ℂ_[p] p x.face)
    (fun _ => toll_le _)).choose
def parity (p : ℕ) [Fact p.Prime] (E : Region V) : Op ℂ_[p] (Key E) :=
  (exists_pull (Equiv.refl (Key E)) (c:=fun x => sign ℂ_[p] x.face)
    (fun _ => sign_le _ _)).choose
theorem adjusted : Pull (adjust p E) (Equiv.refl _) (fun x => toll ℂ_[p] p x.face) :=
  (exists_pull (Equiv.refl (Key E)) (c:=fun x => toll ℂ_[p] p x.face)
    (fun _ => toll_le _)).choose_spec
theorem signed : Pull (parity p E) (Equiv.refl _) (fun x => sign ℂ_[p] x.face) :=
  (exists_pull (Equiv.refl (Key E)) (c:=fun x => sign ℂ_[p] x.face)
    (fun _ => sign_le _ _)).choose_spec
namespace Chart
def frob := adjust p E * (C.packet D).total
theorem tight : Tight (C.frob D) :=
  adjusted.tight (fun _ => toll_le _) (C.packet D).tight
theorem approx : Approx (C.frob D) := (C.tight D).outer.approx
theorem commute : Commute (parity p E) (C.frob D) := by
  have y : Commute (parity p E) (adjust p E) := by
    apply op_ext
    intro x i
    rw [mul_apply_eq_comp,mul_apply_eq_comp,signed,adjusted,adjusted,signed]
    simp only [Equiv.refl_apply]
    rw [mul_left_comm]
  apply y.mul_right
  let f := C.packet D
  have t (a) := ((f.spec a).1.comm signed
    (fun i j h => congrArg (sign ℂ_[p]) (((C.first D a i j).mp h).1)))
  exact Commute.tsum_right (f:=f.part) (parity p E) t
end Chart
end R45
end
end

-- ShortTrace
section
noncomputable section
namespace R51
open Module Module.End Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {X Y Z : Submodule K E} {A B F : End K E}
def Keeps (X : Submodule K E) (A : End K E) := ∀ x∈X, A x∈X
open Classical in
def trOn (X : Submodule K E) (A : End K E) : K :=
  if h : Keeps X A then LinearMap.trace K X (A.restrict h) else 0
theorem tr_eq (e : Keeps X A) : trOn X A = LinearMap.trace K X (A.restrict e) := by
  rw [trOn,dite_eq_left e]
theorem Keeps.neg (e : Keeps X A) : Keeps X (-A) :=
  fun x b => X.neg_mem (e x b)
theorem tr_neg (e : Keeps X A) : trOn X (-A) = -trOn X A := by
  rw [tr_eq e.neg,tr_eq e,← map_neg]
  rfl
theorem tr_scalar (X : Submodule K E) [FiniteDimensional K X] (A : End K E) (c : K)
    (a : ∀ x∈X, A x=c • x) :
    trOn X A=c*finrank K X := by
  have t : Keeps X A := fun x e => by rw [a x e];exact X.smul_mem c e
  have l : A.restrict t=c • (LinearMap.id : End K X) :=
    LinearMap.ext fun x => Subtype.ext (a x.val x.property)
  rw [tr_eq t,l,map_smul,LinearMap.trace_id,smul_eq_mul]
structure Short (X Y Z : Submodule K E) (F : End K E) : Prop where
  into : ∀ x∈X, F x∈Y
  onto : ∀ y∈Y, ∃ x∈X, F x=y
  kernel : ∀ x, x∈Z ↔ x∈X ∧ F x=0
theorem Short.le (d : Short X Y Z F) : Z ≤ X := fun x h => ((d.kernel x).mp h).1
theorem Short.preserve (d : Short X Y Z F) (x : Keeps X A)
    (e : ∀ w∈X, F (A w)=B (F w)) : Keeps Y B ∧ Keeps Z A := by
  constructor
  · intro y b
    obtain ⟨u,h,rfl⟩ := d.onto y b
    rw [← e u h]
    exact d.into _ (x u h)
  intro w l
  obtain ⟨m,n⟩ := (d.kernel w).mp l
  exact (d.kernel _).mpr ⟨x w m,by rw [e _ m,n,map_zero]⟩
end R51
end
end

-- ShortLift
section
noncomputable section
namespace R51
open Module Module.End Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {X Y Z : Submodule K E} {A B F : End K E}
variable (d : Short X Y Z F)
namespace Short
def arrow (d : Short X Y Z F) : X →ₗ[K] Y :=
  (F.comp X.subtype).codRestrict Y fun x => d.into x x.property
theorem arr_surj (d : Short X Y Z F) : Function.Surjective d.arrow := by
  intro y
  obtain ⟨x,b,h⟩ := d.onto _ y.property
  exact ⟨⟨x,b⟩,Subtype.ext h⟩
def sub (d : Short X Y Z F) : Z →ₗ[K] X := Submodule.inclusion d.le
theorem right (d : Short X Y Z F) :
    ∃ s : Y →ₗ[K] X, d.arrow.comp s = LinearMap.id :=
  d.arrow.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr d.arr_surj)
theorem block (d : Short X Y Z F) (s : Y →ₗ[K] X) (e : d.arrow.comp s=LinearMap.id) :
    ∃ r : X →ₗ[K] Z, s.comp d.arrow + d.sub.comp r = LinearMap.id ∧
      r.comp d.sub=LinearMap.id := by
  let M : End K X := LinearMap.id-s.comp d.arrow
  have h (x : X) : (M x).val ∈ Z := by
    apply (d.kernel _).mpr
    refine ⟨(M x).property,?_⟩
    have b : d.arrow (M x)=0 := by
      change d.arrow (x-s (d.arrow x))=0
      rw [map_sub,← LinearMap.comp_apply,e,LinearMap.id_apply,sub_self]
    exact congrArg Subtype.val b
  let r := (X.subtype.comp M).codRestrict Z h
  refine ⟨r,?_,?_⟩
  · change s.comp d.arrow+M=LinearMap.id
    exact add_sub_cancel _ _
  apply LinearMap.ext
  intro x
  have t : d.arrow (d.sub x)=0 := Subtype.ext ((d.kernel _).mp x.property).2
  apply Subtype.ext
  change (d.sub x-s (d.arrow (d.sub x))).val=x.val
  rw [t,map_zero,sub_zero]
  rfl
theorem small [FiniteDimensional K X] (d : Short X Y Z F) :
    FiniteDimensional K Y ∧ FiniteDimensional K Z :=
  ⟨FiniteDimensional.of_surjective d.arrow d.arr_surj,
    FiniteDimensional.of_injective d.sub (Submodule.inclusion_injective d.le)⟩
end Short
end R51
end
end

-- TraceExact
section
noncomputable section
namespace R51
open Module Module.End Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {X Y Z : Submodule K E} {A B F : End K E}
theorem split_trace {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K E] [FiniteDimensional K V] [FiniteDimensional K W]
    (F : E →ₗ[K] V) (L : W →ₗ[K] E) (s : V →ₗ[K] E) (r : E →ₗ[K] W)
    (a : F.comp s=LinearMap.id) (b : s.comp F+L.comp r=LinearMap.id)
    (c : r.comp L=LinearMap.id) (P : End K E) (Q : End K V) (R : End K W)
    (x : F.comp P=Q.comp F) (y : P.comp L=L.comp R) :
    LinearMap.trace K E P=LinearMap.trace K V Q+LinearMap.trace K W R := by
  have m : (P.comp s).comp F+(P.comp L).comp r=P := by
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,← LinearMap.comp_add,b,LinearMap.comp_id]
  conv => lhs;rw [← m,map_add]
  rw [LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' r (P.comp L),
    ← LinearMap.comp_assoc,x,LinearMap.comp_assoc,a,LinearMap.comp_id,
    y,← LinearMap.comp_assoc,c,LinearMap.id_comp]
theorem Short.trace [FiniteDimensional K X] (d : Short X Y Z F)
    (x : Keeps X A) (e : ∀ w∈X, F (A w)=B (F w)) :
    trOn X A=trOn Y B+trOn Z A := by
  obtain ⟨y,z⟩ := d.preserve x e
  obtain ⟨s,a⟩ := d.right
  obtain ⟨r,b,c⟩ := d.block s a
  have := d.small.1
  have := d.small.2
  rw [tr_eq x,tr_eq y,tr_eq z]
  apply split_trace _ _ _ _ a b c
  · exact LinearMap.ext fun w => Subtype.ext (e w w.property)
  rfl
theorem cancel_trace {U : Submodule K E} {P : End K E} [FiniteDimensional K X]
    (s : Short X Y Z P) (d : Short Z Y U F)
    (a : Keeps X A) (e : ∀ w∈X, P (A w)=A (P w)) (g : ∀ w∈Z, F (A w)=-(A (F w))) :
    trOn X A=trOn U A := by
  obtain ⟨b,c⟩ := s.preserve a e
  have := s.small.2
  rw [s.trace a e,d.trace (B:=-A) c g,tr_neg b,add_neg_cancel_left]
end R51
end
end

-- TwoStep
section
noncomputable section
namespace R61
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
structure Slot (K E : Type) [Field K] [AddCommGroup E] [Module K E] where
  lo : End K E
  d : End K E
  proj : ∀ x, lo (lo x)=lo x
  dest : ∀ x, lo (d x)=d x
  kills : ∀ x, d (lo x)=0
variable (L M : Slot K E)
def Slot.hi : End K E := LinearMap.id-L.lo
def Slot.eps : End K E := L.lo-L.hi
theorem Slot.high (x : E) : L.hi x=x-L.lo x := rfl
theorem Slot.color (x : E) : L.eps x=L.lo x-L.hi x := rfl
theorem Slot.only (x : E) : L.lo (L.hi x)=0 := by rw [high,map_sub,proj,sub_self]
theorem Slot.left (x : E) : L.hi (L.lo x)=0 := by rw [high,proj,sub_self]
theorem Slot.act (x : E) : L.d (L.hi x)=L.d x := by rw [high,map_sub,kills,sub_zero]
theorem Slot.empty (x : E) : L.hi (L.d x)=0 := by rw [high,dest,sub_self]
theorem Slot.square (x : E) : L.d (L.d x)=0 := by
  exact (congrArg L.d (L.dest x)).symm.trans (L.kills _)
theorem Slot.invert (x : E) : L.hi (L.hi x)=L.hi x := by rw [high _ (L.hi x),only,sub_zero]
theorem Slot.lc (x : E) : L.lo (L.eps x)=L.lo x := by rw [color,map_sub,proj,only,sub_zero]
theorem Slot.hc (x : E) : L.hi (L.eps x)= -L.hi x := by rw [color,map_sub,left,invert,zero_sub]
theorem Slot.dc (x : E) : L.d (L.eps x)= -L.d x := by rw [color,map_sub,kills,act,zero_sub]
theorem Slot.cd (x : E) : L.eps (L.d x)=L.d x := by rw [color,dest,empty,sub_zero]
theorem Slot.twice (x : E) : L.eps (L.eps x)=x := by
  rw [color _ (L.eps x),lc,hc,high]
  abel
theorem Slot.off {x : E} (e : L.lo x=0) : L.hi x=x := by rw [high,e,sub_zero]
theorem Slot.minus {x : E} (e : L.lo x=0) : L.eps x= -x := by rw [color,off _ e,e,zero_sub]
end R61
end
end

-- CrossPair
section
noncomputable section
namespace R61
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (L M : Slot K E)
structure Cross : Prop where
  ll : ∀ x, L.lo (M.lo x)=M.lo (L.lo x)
  ld : ∀ x, L.lo (M.d x)=M.d (L.lo x)
  dl : ∀ x, L.d (M.lo x)=M.lo (L.d x)
  dd : ∀ x, L.d (M.d x)=M.d (L.d x)
def total : End K E := L.d+L.eps.comp M.d
def capPair : End K E := L.hi.comp M.hi
theorem total_def (x : E) : total L M x=L.d x+L.eps (M.d x) := rfl
theorem cap_def (x : E) : capPair L M x=L.hi (M.hi x) := rfl
variable {L M}
namespace Cross
variable (a : Cross L M)
include a
theorem symm : Cross M L :=
  ⟨fun x => (a.ll x).symm,fun x => (a.dl x).symm,fun x => (a.ld x).symm,fun x => (a.dd x).symm⟩
theorem hl (x : E) : L.hi (M.lo x)=M.lo (L.hi x) := by rw [L.high,L.high,map_sub,a.ll]
theorem hd (x : E) : L.hi (M.d x)=M.d (L.hi x) := by rw [L.high,L.high,map_sub,a.ld]
theorem hh (x : E) : L.hi (M.hi x)=M.hi (L.hi x) := by rw [M.high,M.high,map_sub,a.hl]
theorem he (x : E) : L.hi (M.eps x)=M.eps (L.hi x) := by
  rw [M.color,M.color,map_sub,a.hl,a.hh]
theorem de (x : E) : L.d (M.eps x)=M.eps (L.d x) := by
  rw [M.color,M.color,map_sub,a.dl,← a.symm.hd]
theorem nil (x : E) : total L M (total L M x)=0 := by
  rw [total_def,total_def,map_add,L.square,L.dc,map_add M.d,a.symm.de,
    M.square,map_zero,add_zero,a.symm.dd,L.cd,zero_add,neg_add_cancel]
end Cross
end R61
end
end

-- SlotSwap
section
noncomputable section
namespace R61
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (L M : Slot K E)
structure Moves (A : End K E) : Prop where
  proj : ∀ x, L.lo (A x)=A (M.lo x)
  neg : ∀ x, L.d (A x)= -(M.eps (A (M.d x)))
variable {L M} {A : End K E}
theorem Moves.high (a : Moves L M A) (x : E) : L.hi (A x)=A (M.hi x) := by
  rw [L.high,a.proj,M.high,map_sub]
theorem Moves.col (a : Moves L M A) (x : E) : L.eps (A x)=A (M.eps x) := by
  rw [L.color,a.proj,a.high,M.color,map_sub]
theorem moves_odd (a : Moves L M A) (b : Moves M L A) (x : E) :
    total L M (A x)= -A (total L M x) := by
  rw [total_def,a.neg,b.neg,map_neg,L.twice,b.col,total_def,map_add]
  abel
theorem moves_cap (c : Cross L M) (a : Moves L M A) (b : Moves M L A) (x : E) :
    capPair L M (A x)=A (capPair L M x) := by
  rw [cap_def,b.high,a.high,cap_def,c.hh]
end R61
end
end

-- SlotSpace
section
noncomputable section
namespace R61
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (L M : Slot K E)
variable (W : Submodule K E)
def stable := Keeps W L.lo ∧ Keeps W L.d
def sufficient := ∀ y∈W, L.lo y=y → ∃ x∈W, L.lo x=0 ∧ L.d x=y
def step : Submodule K E := W ⊓ (LinearMap.ker L.lo ⊓ LinearMap.ker L.d)
def cycles : Submodule K E := W ⊓ LinearMap.ker (total L M)
def bounds : Submodule K E := W.map (total L M)
variable {L M W} {x : E}
theorem at_step : x∈step L W ↔ x∈W ∧ L.lo x=0 ∧ L.d x=0 := Iff.rfl
theorem at_cycles : x∈cycles L M W ↔ x∈W ∧ total L M x=0 := Iff.rfl
theorem at_bounds : x∈bounds L M W ↔ ∃ y∈W, total L M y=x := Iff.rfl
theorem stable.high (a : stable L W) (h : x∈W) : L.hi x∈W := W.sub_mem h (a.1 _ h)
theorem stable.col (a : stable L W) (h : x∈W) : L.eps x∈W := W.sub_mem (a.1 _ h) (a.high h)
theorem in_total (a : stable L W) (b : stable M W) (h : x∈W) :
    total L M x∈W := W.add_mem (a.2 _ h) (a.col (b.2 _ h))
theorem first_short (L M : Slot K E) (W : Submodule K E) :
    Short W (bounds L M W) (cycles L M W) (total L M) :=
  ⟨fun x h => ⟨x,h,rfl⟩,fun _ h => h,fun _ => at_cycles⟩
end R61
end
end

-- PairCap
section
noncomputable section
namespace R61
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {L M : Slot K E} (a : Cross L M)
include a
theorem cap_kills (x : E) : capPair L M (total L M x)=0 := by
  rw [cap_def,a.hh,total_def,map_add,L.empty,L.hc,zero_add,map_neg,a.symm.hh,M.empty,map_zero,neg_zero]
theorem cap_left (x : E) : L.d (capPair L M x)=M.hi (total L M x) := by
  rw [cap_def,L.act,total_def,map_add,a.symm.he,M.empty,map_zero,add_zero,a.symm.hd]
theorem cap_right (x : E) : M.d (capPair L M x)= - L.hi (total L M x) := by
  rw [cap_def,a.hh,M.act,total_def,map_add,L.empty,L.hc,zero_add,neg_neg,a.hd]
theorem low_left (x : E) : L.lo (total L M x)=L.d x+M.d (L.lo x) := by
  rw [total_def,map_add,L.dest,L.lc,a.ld]
theorem cap_empty (x : E) (p : L.lo x=0) (q : capPair L M x=0) : M.lo x=x := by
  rw [cap_def,a.hh,L.off p,M.high] at q
  exact (sub_eq_zero.mp q).symm
theorem cap_slot (x : E) : M.lo (capPair L M x)=0 := by
  rw [cap_def,a.hh,M.only]
end R61
end
end

-- SlotExact
section
noncomputable section
namespace R61
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {L M : Slot K E} (a : Cross L M)
variable {W : Submodule K E}
include a
theorem lower_exact (l : stable L W) (r : stable M W)
    (s : sufficient L W) (t : sufficient M (step L W))
    {z : E} (g : z∈W) (v : total L M z=0) (e : capPair L M z=0) :
    z∈bounds L M W := by
  obtain ⟨x,h,f,d⟩ := s _ (l.1 z g) (L.proj z)
  let w := z-total L M x
  have hw : w∈W := W.sub_mem g (in_total l r h)
  have cw : total L M w=0 := by unfold w;rw [map_sub,v,a.nil,sub_zero]
  have lw : L.lo w=0 := by
    unfold w
    rw [map_sub,low_left a,d,f,map_zero,add_zero,sub_self]
  have pw : M.lo w=w := cap_empty a w lw (by
    unfold w
    rw [map_sub,e,cap_kills a,sub_zero])
  have dw : L.d w=0 := by
    have n := low_left a w
    rw [cw,lw,map_zero,map_zero,add_zero] at n
    exact n.symm
  obtain ⟨y,b,_,k⟩ := t w (at_step.mpr ⟨hw,lw,dw⟩) pw
  obtain ⟨u,_,c⟩ := at_step.mp b
  refine ⟨x-y,W.sub_mem h u,?_⟩
  rw [map_sub,total_def _ _ y,c,k,L.minus lw,zero_add,sub_neg_eq_add]
  unfold w
  abel
theorem second_short (l : stable L W) (r : stable M W)
    (s : sufficient L W) (t : sufficient M (step L W)) :
    Short (cycles L M W) (step M (step L W)) (bounds L M W) (capPair L M) := by
  constructor
  · intro x b
    obtain ⟨m,k⟩ := at_cycles.mp b
    exact at_step.mpr ⟨at_step.mpr ⟨l.high (r.high m),L.only _,by
      rw [cap_left a,k,map_zero]⟩,cap_slot a _,by rw [cap_right a,k,map_zero,neg_zero]⟩
  · intro x b
    obtain ⟨u,h,f⟩ := at_step.mp b
    obtain ⟨m,i,j⟩ := at_step.mp u
    exact ⟨x,at_cycles.mpr ⟨m,by rw [total_def,j,f,map_zero,add_zero]⟩,by
      rw [cap_def,M.off h,L.off i]⟩
  intro x
  constructor
  · rintro ⟨y,m,rfl⟩
    exact ⟨at_cycles.mpr ⟨in_total l r m,a.nil _⟩,cap_kills a _⟩
  rintro ⟨b,v⟩
  exact lower_exact a l r s t (at_cycles.mp b).1 (at_cycles.mp b).2 v
end R61
end
end

-- SwapTrace
section
noncomputable section
namespace R61
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
theorem pair_trace {W : Submodule K E} [FiniteDimensional K W]
    {L M : Slot K E} {A : End K E}
    (c : Cross L M) (l : stable L W) (r : stable M W)
    (s : sufficient L W) (t : sufficient M (step L W))
    (k : Keeps W A) (a : Moves L M A) (b : Moves M L A) :
    trOn W A=trOn (step M (step L W)) A := by
  have x := first_short L M W
  have y := second_short c l r s t
  have q : ∀ u∈W, total L M (A u)=(-A) (total L M u) := fun u _ => moves_odd a b u
  have z := (x.preserve k q).2
  have := x.small.2
  have h : ∀ u∈cycles L M W, capPair L M (A u)=A (capPair L M u) :=
    fun u _ => moves_cap c a b u
  have f := (y.preserve z h).2
  rw [x.trace k q,y.trace z h,tr_neg f]
  abel
end R61
end
end

-- PrevRoot
section
noncomputable section
namespace R54
open Module Module.End R51
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {T : End K E} {U : Submodule K E} {x : E} {z : K}
variable (a : Keeps U T)
include a
theorem previous (hz : z≠0) (e : x∈U) (b : x∈T.maxGenEigenspace z) :
    ∃ y∈U, T y=x := by
  rw [mem_maxGenEigenspace] at b
  obtain ⟨n,w⟩ := b
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at w
    exact ⟨0,U.zero_mem,(map_zero T).trans w.symm⟩
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at w
    change ((T-algebraMap K (End K E) z)^n) (T x-z • x) = 0 at w
    obtain ⟨y,f,r⟩ := ih (U.sub_mem (a _ e) (U.smul_mem z e)) w
    exact ⟨z⁻¹ • (x-y),U.smul_mem _ (U.sub_mem e f),by
      rw [map_smul,map_sub,r,sub_sub_cancel,inv_smul_smul₀ hz]⟩
theorem extract (e : x∈U) (u : x≠0) (b : x∈T.maxGenEigenspace z) :
    ∃ y∈U, y≠0 ∧ T y=z • y := by
  rw [mem_maxGenEigenspace] at b
  obtain ⟨n,w⟩ := b
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at w
    exact (u w).elim
  | succ n ih =>
    by_cases t : T x=z • x
    · exact ⟨x,e,u,t⟩
    rw [pow_succ,mul_apply_eq_comp] at w
    exact ih (U.sub_mem (a _ e) (U.smul_mem z e)) (sub_ne_zero.mpr t) w
end R54
end
end

-- Parity
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
theorem sign_sq (K : Type) [Field K] (f : V → Bool) : sign K f*sign K f = 1 := by
  rw [sign,← prod_mul_distrib]
  exact prod_eq_one fun i _ => by split <;> simp
theorem parity_sq [Fact p.Prime] (x : Box ℂ_[p] (Key E)) :
    parity p E (parity p E x)=x := by
  apply box_ext
  intro i
  rw [signed,signed,Equiv.refl_apply,← mul_assoc,sign_sq,one_mul]
  rfl
theorem agree {K : Type} [NormedField K] {f g : ℕ → K} {a b : K → K}
    (h : Expansion f a) (e : ∀ n, 0 < n → f n=g n) (u : ∀ z ≠ 0, a z=b z) :
    Expansion g b := by
  intro B pB
  obtain ⟨s,t⟩ := h B pB
  refine ⟨s,fun r l => ?_⟩
  obtain ⟨C,c,d⟩ := t r l
  refine ⟨C,c,fun n hn => ?_⟩
  have v : powers r a n=powers r b n := by
    apply sum_congr rfl
    intro z _
    by_cases k : z=0
    · rw [k,zero_pow hn.ne',mul_zero,mul_zero]
    rw [u _ k]
  have y := d n hn
  rw [Pi.sub_apply,e n hn,v] at y
  exact y
theorem eig_finite [hp : Fact p.Prime] (C : Chart p E ν) (D : Scale p)
    {z : ℂ_[p]} (hz : z ≠ 0) :
    FiniteDimensional ℂ_[p] ((lin (C.frob D)).maxGenEigenspace z) := by
  have := box_ultra (K:=ℂ_[p]) (I:=Key E)
  exact (C.approx D).local_finite hz
end R45
end
end

-- FiniteSpot
section
noncomputable section
namespace R50
open Finset Filter Topology
open R42 Module Module.End
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    {T : E →L[K] E} {z : K}
theorem finite_spot {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [IsAlgClosed K] (T : End K V) (z : K) :
    ∃ P : End K V, (∀ x, P x∈T.maxGenEigenspace z) ∧
      (∀ x∈T.maxGenEigenspace z, P x=x) ∧ ∀ A : End K V, Commute A T → Commute P A := by
  classical
  let d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top
  let _ := d.chooseDecomposition
  let q : V →ₗ[K] T.maxGenEigenspace z :=
    (DirectSum.component K K _ z).comp (DirectSum.decomposeLinearEquiv T.maxGenEigenspace).toLinearMap
  let P := (T.maxGenEigenspace z).subtype.comp q
  have ok (x : V) (h : x∈T.maxGenEigenspace z) : P x=x :=
    DirectSum.decompose_of_mem_same T.maxGenEigenspace h
  have no {w : K} (g : w≠z) (x : V) (h : x∈T.maxGenEigenspace w) : P x=0 :=
    DirectSum.decompose_of_mem_ne T.maxGenEigenspace h g
  refine ⟨P,fun x => (q x).property,ok,fun A a => ?_⟩
  apply DirectSum.decompose_lhom_ext T.maxGenEigenspace
  intro w
  apply LinearMap.ext
  intro x
  have b := mapsTo_maxGenEigenspace_of_comm a.symm w x.property
  change P (A x.val)=A (P x.val)
  by_cases e : w=z
  · subst w
    rw [ok _ b,ok _ x.property]
  rw [no e _ b,no e _ x.property,map_zero]
abbrev Root (T : E →L[K] E) (z : K) := (lin T).maxGenEigenspace z
structure Spot (T : E →L[K] E) (z : K) where
  P : E →L[K] E
  into : ∀ x, P x ∈ Root T z
  fix : ∀ x ∈ Root T z, P x=x
  comm : ∀ A : E →L[K] E, Commute A T → Commute P A
end R50
end
end

-- EulerDiff
section
noncomputable section
namespace R47
open Finset
variable {p : ℕ}
open PowerSeries R41
variable {K : Type} [NormedField K] [CharZero K]
def logDiff (f : K⟦X⟧) := X * derivative f
theorem log_coeff (f : K⟦X⟧) (n : ℕ) :
    coeff n (logDiff f)=(n:K)*coeff n f := by
  rw [logDiff,← pow_one (X (R:=K)),coeff_X_pow_mul']
  cases n with
  | zero => simp
  | succ n => rw [ite_eq_left (by omega),Nat.succ_sub_one,coeff_derivative,Nat.cast_succ,mul_comm]
theorem log_expand (h : p ≠ 0) (f : K⟦X⟧) :
    logDiff (expand p h f) = C (p:K) * expand p h (logDiff f) := by
  ext n
  rw [log_coeff,coeff_C_mul]
  by_cases e : p ∣ n
  · obtain ⟨m,rfl⟩ := e
    rw [coeff_expand_mul,coeff_expand_mul,log_coeff,Nat.cast_mul,mul_assoc]
  rw [coeff_expand_of_not_dvd p h _ e,coeff_expand_of_not_dvd p h _ e,mul_zero,mul_zero]
omit [CharZero K] in
theorem log_mul (f g : K⟦X⟧) :
    logDiff (f*g)=logDiff f*g+f*logDiff g := by
  simp only [logDiff,Derivation.leibniz,smul_eq_mul]
  ring
theorem ed_deriv (x : K) : derivative (ed x) = C x * ed x := by
  ext n
  rw [coeff_derivative,coeff_C_mul,ed_coeff,ed_coeff,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,pow_succ,div_mul_eq_mul_div]
  have h : (n:K)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  rw [mul_comm (x^n),mul_comm (_+1),mul_div_mul_right _ _ h,mul_div_assoc]
theorem log_theta [hp : Fact p.Prime] (x : K) :
    logDiff (theta p x) = C x * (X^1 * theta p x) - C ((p:K)*x) * (X^p * theta p x) := by
  rw [theta,log_mul,log_expand,logDiff,logDiff,ed_deriv,ed_deriv,map_mul,map_mul,expand_X,
    expand_C,map_neg,map_mul]
  ring
end R47
end
end

-- SweepData
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
variable {I K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] {S : Finset I} {D : I → E →L[K] E} {U : Submodule K E}
    {Y : I → Submodule K E} {q : ℝ}
def Fits (D : I → E →L[K] E) (S : Finset I) (Y : I → Submodule K E) (v : I → E) :=
  (∀ i∈S, v i ∈ Y i) ∧ ∀ i∈S, ∀ j∈S, D j (v i)=D i (v j)
structure Control (D : I → E →L[K] E) (S : Finset I) (U : Submodule K E)
    (Y : I → Submodule K E) (q : ℝ) where
  A : I → E →L[K] E
  nneg : 0 ≤ q
  lt : q < 1
  closed : IsClosed (U : Set E)
  comm : ∀ i∈S, ∀ j∈S, Commute (D i) (D j)
  maps : ∀ i∈S, ∀ w∈U, D i w ∈ Y i
  lifts : ∀ i∈S, ∀ w∈Y i, A i w ∈ U
  norm : ∀ i∈S, ∀ w∈Y i, ‖A i w‖ ≤ ‖w‖
  main : ∀ i∈S, ∀ w∈Y i, ‖w-D i (A i w)‖ ≤ q*‖w‖
  side : ∀ i∈S, ∀ w, ‖w-A i (D i w)‖ ≤ ‖w‖
  cross : ∀ i∈S, ∀ j∈S, j≠i → ∀ w, ‖A i (D j w)-D j (A i w)‖ ≤ q*‖w‖
theorem Fits.reduce {v : I → E} (a : Fits D S Y v) (c : Control D S U Y q)
    {w : E} (e : w∈U) : Fits D S Y (fun j => v j-D j w) := by
  refine ⟨fun j b => (Y j).sub_mem (a.1 j b) (c.maps _ b w e),?_⟩
  intro i hi j hj
  rw [map_sub,map_sub,a.2 i hi j hj,← mul_apply_eq_comp,(c.comm j hj i hi).eq,mul_apply_eq_comp]
def Minor (S : Finset I) (v : I → E) (M : ℝ) := ∀ i∈S, ‖v i‖ ≤ M
end R49
end
end

-- OneSweep
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
variable {I K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] {S : Finset I} {D : I → E →L[K] E} {U : Submodule K E}
    {Y : I → Submodule K E} {q : ℝ}
variable [IsUltrametricDist E] (c : Control D S U Y q) {v : I → E} {M : ℝ}
variable [DecidableEq I]
theorem Control.error (a : Fits D S Y v) (b : Minor S v M)
    (i : I) (hi : i∈S) (j : I) (hj : j∈S) :
    ‖v j-D j (c.A i (v i))‖ ≤ max (if j=i then 0 else ‖v j‖) (q*M) := by
  have l := mul_le_mul_of_nonneg_left (b i hi) c.nneg
  by_cases e : j=i
  · subst j
    exact (c.main i hi _ (a.1 i hi)).trans (l.trans (le_max_right _ _))
  rw [ite_eq_right e]
  have m := c.side i hi (v j)
  rw [a.2 j hj i hi] at m
  have h := (c.cross i hi j hj e (v i)).trans l
  have w := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max m h)
  rwa [sub_add_sub_cancel] at w
include c in
theorem Control.sweep {r : Finset I} (hr : r⊆S) (a : Fits D S Y v)
    (h : 0≤M) (b : Minor S v M) :
    ∃ x ∈ U, ‖x‖ ≤ M ∧ Minor S (fun j => v j-D j x) M ∧
      Minor r (fun j => v j-D j x) (q*M) := by
  classical
  induction r using Finset.induction_on with
  | empty =>
    refine ⟨0,U.zero_mem,by simpa using h,?_,fun _ k => (notMem_empty _ k).elim⟩
    simpa only [map_zero,sub_zero] using b
  | @insert i r _ ih =>
    have k := mem_of_subset hr (mem_insert_self i r)
    obtain ⟨w,d,f,g,l⟩ := ih (subset_trans (subset_insert i r) hr)
    let u (j : I) := v j-D j w
    have t := a.reduce c d
    have p := t.1 _ k
    have z := (c.norm i k (u i) p).trans (g _ k)
    let y := c.A i (u i)
    have o (j) : v j-D j (w+y)=u j-D j y := by rw [map_add,← sub_sub]
    refine ⟨w+y,U.add_mem d (c.lifts i k _ p),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le f z),?_,?_⟩
    · intro j hj
      simp only [o]
      apply (c.error t g i k j hj).trans
      refine max_le ?_ (mul_le_of_le_one_left h c.lt.le)
      split
      · exact h
      exact g j hj
    intro j hj
    simp only [o]
    apply (c.error t g i k j (hr hj)).trans
    refine max_le ?_ le_rfl
    split
    · exact mul_nonneg c.nneg h
    next e => exact l _ ((mem_insert.mp hj).resolve_left e)
end R49
end
end

-- SweepLimit
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
variable {I K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] {S : Finset I} {D : I → E →L[K] E} {U : Submodule K E}
    {Y : I → Submodule K E} {q : ℝ}
theorem path_points (B : ℕ → E → Prop) {q M : ℝ}
    (start : B 0 0) (step : ∀ n x, B n x → ∃ y, B (n+1) y ∧ ‖x-y‖ ≤ M*q^n) :
    ∃ w : ℕ → E, (∀ n, B n (w n)) ∧ ∀ n, ‖w n-w (n+1)‖ ≤ M*q^n := by
  let s (n : ℕ) (x : {x // B n x}) : {y // B (n+1) y} :=
    ⟨(step n x.val x.property).choose,(step n x.val x.property).choose_spec.1⟩
  let t := Nat.rec (motive:=fun n => {x // B n x}) (⟨0,start⟩ : {x // B 0 x}) s
  exact ⟨fun n => (t n).val,fun n => (t n).property,
    fun n => (step n (t n).val (t n).property).choose_spec.2⟩
theorem exact_limit [CompleteSpace E] {M : ℝ} {v : I → E} (hc : IsClosed (U : Set E))
    (h : 0 ≤ q) (l : q < 1) (u : 0 ≤ M) (a : Minor S v M)
    (step : ∀ n x, x∈U → ‖x‖≤M → Minor S (fun j => v j-D j x) (M*q^n) →
      ∃ y ∈ U, ‖y‖ ≤ M ∧ Minor S (fun j => v j-D j y) (M*q^(n+1)) ∧ ‖x-y‖≤M*q^n) :
    ∃ x ∈ U, ‖x‖≤M ∧ ∀ j∈S, D j x=v j := by
  let B (n : ℕ) (x : E) :=
    x∈U ∧ ‖x‖≤M ∧ Minor S (fun j => v j-D j x) (M*q^n)
  have start : B 0 0 :=
    ⟨U.zero_mem,by simpa using u,by simpa only [map_zero,sub_zero,pow_zero,mul_one] using a⟩
  have k (n x) (e : B n x) : ∃ y, B (n+1) y ∧ ‖x-y‖≤M*q^n := by
    obtain ⟨y,t,b,r,z⟩ := step n x e.1 e.2.1 e.2.2
    exact ⟨y,⟨t,b,r⟩,z⟩
  obtain ⟨w,b,r⟩ := path_points B start k
  obtain ⟨x,y⟩ := cauchySeq_tendsto_of_complete
    (SeminormedAddCommGroup.cauchySeq_of_le_geometric l r)
  refine ⟨x,hc.mem_of_tendsto y (Eventually.of_forall fun n => (b n).1),
    le_of_tendsto y.norm (Eventually.of_forall fun n => (b n).2.1),fun j e => ?_⟩
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one h l).const_mul M
  rw [mul_zero] at z
  have m : ‖v j-D j x‖ ≤ 0 := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x:=v j)).sub (((D j).continuous.tendsto x).comp y)).norm z
    (Eventually.of_forall fun n => (b n).2.2 j e)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp m)).symm
end R49
end
end

-- SweepSolve
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
variable {I K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] {S : Finset I} {D : I → E →L[K] E} {U : Submodule K E}
    {Y : I → Submodule K E} {q : ℝ}
variable [IsUltrametricDist E] (c : Control D S U Y q) {v : I → E} {M : ℝ}
include c in
theorem Control.solve [CompleteSpace E] (a : Fits D S Y v) (h : 0≤M) (b : Minor S v M) :
    ∃ x ∈ U, ‖x‖ ≤ M ∧ ∀ j∈S, D j x=v j := by
  classical
  apply exact_limit c.closed c.nneg c.lt h b
  intro n x hx t u
  have k := c.nneg
  obtain ⟨y,m,e,_,r⟩ :=
    c.sweep (r:=S) (Subset.refl _) (a.reduce c hx) (by positivity) u
  have l := e.trans (mul_le_of_le_one_right h (pow_le_one₀ k c.lt.le))
  refine ⟨x+y,U.add_mem hx m,(IsUltrametricDist.norm_add_le_max _ _).trans (max_le t l),
    ?_,by rw [norm_sub_rev,add_sub_cancel_left];exact e⟩
  rw [pow_succ',← mul_assoc,mul_comm M, mul_assoc]
  simpa only [map_add,sub_sub] using r
include c in
theorem Control.correct [CompleteSpace E] {x : E} (e : x∈U)
    (h : 0≤M) (b : ∀ i∈S, ‖D i x‖ ≤ M) :
    ∃ y ∈ U, ‖x-y‖ ≤ M ∧ ∀ j∈S, D j y=0 := by
  have a : Fits D S Y (fun j => D j x) := by
    refine ⟨fun i hi => c.maps i hi _ e,?_⟩
    intro i hi j hj
    exact DFunLike.congr_fun (c.comm j hj i hi).eq x
  obtain ⟨v,l,m,t⟩ := c.solve a h b
  refine ⟨x-v,U.sub_mem e l,by rw [sub_sub_cancel];exact m,fun j hj => ?_⟩
  rw [map_sub,t j hj,sub_self]
end R49
end
end

-- MainShift
section
noncomputable section
namespace R49
open R44 Finset Filter Topology
variable {I K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] {S : Finset I} {D : I → E →L[K] E} {U : Submodule K E}
    {Y : I → Submodule K E} {q : ℝ}
structure Principal (D : I → E →L[K] E) (S : Finset I) (U : Submodule K E)
    (Y : I → Submodule K E) where
  L : I → E →L[K] E
  A : I → E →L[K] E
  a : ℝ
  b : ℝ
  pa : 0≤a
  pb : 0≤b
  one : a≤1
  gap : a*b<1
  closed : IsClosed (U : Set E)
  comm : ∀ i∈S, ∀ j∈S, Commute (D i) (D j)
  maps : ∀ i∈S, ∀ w∈U, D i w ∈ Y i
  lifts : ∀ i∈S, ∀ w∈Y i, A i w ∈ U
  norm : ∀ i∈S, ∀ w, ‖A i w‖ ≤ a*‖w‖
  error : ∀ i∈S, ∀ w, ‖(D i-L i) w‖ ≤ b*‖w‖
  undo : ∀ i∈S, ∀ w∈Y i, L i (A i w)=w
  proj : ∀ i∈S, ∀ w, ‖w-A i (L i w)‖ ≤ ‖w‖
  swap : ∀ i∈S, ∀ j∈S, j≠i → Commute (A i) (L j)
namespace Principal
variable (c : Principal D S U Y) {i j : I}
theorem after (hi : i∈S) (hj : j∈S) (w : E) :
    ‖c.A i ((D j-c.L j) w)‖ ≤ c.a*c.b*‖w‖ := by
  rw [mul_assoc]
  exact (c.norm i hi _).trans (mul_le_mul_of_nonneg_left (c.error _ hj _) c.pa)
theorem before (hi : i∈S) (hj : j∈S) (w : E) :
    ‖(D j-c.L j) (c.A i w)‖ ≤ c.a*c.b*‖w‖ := by
  rw [mul_comm c.a,mul_assoc]
  exact (c.error j hj _).trans (mul_le_mul_of_nonneg_left (c.norm _ hi _) c.pb)
theorem main (hi : i∈S) (w : E) (h : w∈Y i) :
    ‖w-D i (c.A i w)‖ ≤ c.a*c.b*‖w‖ := by
  have e := c.before hi hi w
  rwa [sub_apply,c.undo _ hi _ h,norm_sub_rev] at e
variable [IsUltrametricDist E]
theorem side (hi : i∈S) (w : E) : ‖w-c.A i (D i w)‖ ≤ ‖w‖ := by
  have b := (c.after hi hi w).trans (mul_le_of_le_one_left (norm_nonneg _) c.gap.le)
  rw [sub_apply,map_sub,norm_sub_rev] at b
  have h := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (c.proj _ hi w) b)
  rwa [sub_add_sub_cancel] at h
theorem cross (hi : i∈S) (hj : j∈S) (e : j≠i) (w : E) :
    ‖c.A i (D j w)-D j (c.A i w)‖ ≤ c.a*c.b*‖w‖ := by
  have k := c.after hi hj w
  have b := c.before hi hj w
  rw [sub_apply,map_sub,show c.A i (c.L j w) = c.L j (c.A i w) from DFunLike.congr_fun (c.swap _ hi _ hj e).eq w] at k
  rw [sub_apply,norm_sub_rev] at b
  have h := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le k b)
  rwa [sub_add_sub_cancel] at h
def control : Control D S U Y (c.a*c.b) :=
  ⟨c.A,mul_nonneg c.pa c.pb,c.gap,c.closed,c.comm,c.maps,c.lifts,
    fun i hi w _ => (c.norm i hi w).trans (mul_le_of_le_one_left (norm_nonneg _) c.one),
    fun _ => c.main,fun _ => c.side,fun _ hi _ hj => c.cross hi hj⟩
end Principal
end R49
end
end

-- IndexTrace
section
noncomputable section
namespace R45
open Finset Filter Topology
open R42 Module Module.End
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
def index (P : End K E) : ℤ := 2*(finrank K (LinearMap.range (P+(LinearMap.id : End K E))) : ℤ) - finrank K E
theorem trace_from_range [FiniteDimensional K E] (L : End K E) (c : K)
    (e : ∀ x, L (L x) = c • L x) :
    LinearMap.trace K E L = c*finrank K (LinearMap.range L) := by
  let S := LinearMap.range L
  have h : L.rangeRestrict.comp S.subtype = c • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    exact Subtype.ext (e x)
  have w : L = S.subtype.comp L.rangeRestrict := by rfl
  calc
    _ = LinearMap.trace K S (L.rangeRestrict.comp S.subtype) := by
      conv => lhs;rw [w]
      rw [LinearMap.trace_comp_comm']
    _ = _ := by rw [h,map_smul,LinearMap.trace_id,smul_eq_mul]
theorem index_trace [FiniteDimensional K E] (P : End K E)
    (e : ∀ x, P (P x)=x) : LinearMap.trace K E P = (index P:K) := by
  have j : ∀ x : E, (P+(LinearMap.id : End K E)) ((P+(LinearMap.id : End K E)) x) =
      (2:K) • (P+(LinearMap.id : End K E)) x := by
    intro x
    simp only [LinearMap.add_apply,LinearMap.id_apply,map_add,e,two_smul]
    abel
  have g := trace_from_range _ _ j
  rw [map_add,LinearMap.trace_id] at g
  rw [index,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_natCast]
  exact eq_sub_of_add_eq g
variable {T A : End K E}
theorem wt_index (h : Commute A T) (u : ∀ x, A (A x)=x) (z : K)
    [FiniteDimensional K (T.maxGenEigenspace z)] :
    wt h z=(index (slice h z):K) :=
  index_trace _ fun x => Subtype.ext (u x.val)
end R45
end
end

-- FullBox
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable [Fintype V] (tor : V → Bool) (ν : J → V → ℕ)
open R40.PAdic R41
variable [Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
variable {m d : ℕ}
variable [DecidableEq V] [Algebra (ZMod p) F] (D : Scale p)
def finiteSum {z : ℂ_[p]} (h : IsPrimitiveRoot z p) (F : Type)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] :=
  ∑ x : V → F, allowedValue tor ℂ_[p] x * absolute h F (phase ν x)
include L in
theorem full_limit [DecidableEq J] {I : Type} (G : Layout p I J) (large : 5 ≤ p)
    (h : Fintype.card F=p^m) (e : Module.finrank (ZMod p) F = m) :
    Tendsto ((layout D G large).pool (count tor ν ℂ_[p] (p^m)) m) atTop
      (𝓝 (finiteSum tor ν (D.unity_primitive large) F)) := by
  have a : Nat.card F=p^m := by rw [← Fintype.card_eq_nat_card,h]
  apply Tendsto.congr (fun d => (pool_eq tor ν L D G large h d).symm)
  exact tendsto_finsetSum _ fun x _ =>
    (D.box_lim large L e a (fun j => monomial (ν j) x)).const_mul _
end R45
end
end

-- FullTrace
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable [Fintype V] [DecidableEq V] {tor : V → Bool} {ν : J → V → ℕ}
open R40.PAdic R41 R42
variable [hp : Fact p.Prime] (C : Chart p (allowable tor) ν) (D : Scale p)
namespace Chart
theorem traced (m : ℕ) (hm : 0 < m) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (L : Lift p F)
    (h : Fintype.card F=p^m) (e : Module.finrank (ZMod p) F=m) :
    Traced (parity p (allowable tor) * C.frob D ^ m)
      (finiteSum tor ν (D.unity_primitive C.large) F) := by
  classical
  have a : 1 < p^m := one_lt_pow₀ hp.out.one_lt hm.ne'
  apply (C.packet D).traced hm signed (fun _ => sign_le _ _) (fun _ => rfl)
    adjusted (fun _ => toll_le _) _ _ (full_limit tor ν L D C.table C.large h e)
  · intro k i j y
    rw [((C.first D k i j).mp y).1]
  intro k
  simp only [Equiv.refl_apply,combine]
  exact selected tor ν _ (pow_pos hp.out.pos m) a k
open Classical in
def sumAt (m : ℕ) :=
  letI := Fintype.ofFinite (GaloisField p m)
  finiteSum tor ν (D.unity_primitive C.large) (GaloisField p m)
theorem actual (m : ℕ) (hm : 0 < m) :
    Traced (parity p (allowable tor) * C.frob D ^ m) (C.sumAt D m) := by
  classical
  let := Fintype.ofFinite (GaloisField p m)
  obtain ⟨L⟩ := ordinary_lift p m hm
  apply C.traced D m hm L _ (GaloisField.finrank p hm.ne')
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne']
theorem series :
    Expansion (C.sumAt D) (wt (Green.lift_comm (C.commute D))) := by
  have := box_ultra (K:=ℂ_[p]) (I:=Key (allowable tor))
  exact (C.approx D).series (C.commute D) (C.actual D)
end Chart
end R45
end
end

-- Localization
section
noncomputable section
namespace R40.Cut
abbrev Seq (R : Type) := Nat → R
abbrev Slab (R : Type) := Nat → Nat → Seq R
abbrev Strip (R : Type) := Nat → Seq R
variable {R : Type} [CommRing R]
def delta (x : Seq R) (i : Nat) := 4*x (i+3)+27*x (i+2)
def diff (x y : Seq R) : Seq R := fun i => x i - y i
theorem delta_sub (x y : Seq R) (i : Nat) :
    delta (diff x y) i = delta x i - delta y i := by
  unfold delta diff
  grind
theorem delta_sum (x y : Seq R) (i : Nat) :
    delta (fun l => x l + y l) i = delta x i + delta y i := by
  unfold delta
  grind
def pivot (h : R) (y : Seq R) : Seq R
  | 0 => 0
  | i+1 => h * (y i - 27 * pivot h y i)
def right (h : R) (y : Seq R) : Seq R
  | 0 => 0
  | 1 => 0
  | i+2 => pivot h y i
theorem right_eq {h : R} (unit : 4*h=1) (y : Seq R) :
    delta (right h y) = y := by
  funext i
  rw [delta,right,right,pivot]
  grind
def first (x : Slab R) : Slab R := fun j k => diff (x j k) (delta (x (j+1) k))
def second (x : Slab R) : Slab R := fun j k => diff (x j k) (delta (x j (k+1)))
def sub (x y : Slab R) : Slab R := fun j k => diff (x j k) (y j k)
def allZero : Slab R := fun _ _ _ => 0
def tied (x : Slab R) : Prop := ∀ j k, delta (x (j+1) k) = x j k
def localRow (x : Strip R) : Prop := ∀ j, delta (x (j+1)) = x j
theorem commute (x : Slab R) : first (second x) = second (first x) := by
  funext j k i
  simp only [first,second,delta,diff]
  grind
theorem first_sub (x y : Slab R) : first (sub x y) = sub (first x) (first y) := by
  funext j k i
  simp only [first,sub,diff,delta]
  grind
theorem tie_eq (x : Slab R) : tied x ↔ first x = allZero := by
  constructor
  · intro h
    funext j k i
    rw [first,h,diff,allZero]
    grind
  intro h j k
  funext i
  have e := congrFun (congrFun (congrFun h j) k) i
  unfold first diff allZero at e
  grind
def solveFirst (h : R) (y : Slab R) : Slab R
  | 0 => fun _ _ => 0
  | j+1 => fun k => right h (diff (solveFirst h y j k) (y j k))
theorem first_right {h : R} (hu : 4*h = 1) (y : Slab R) :
    first (solveFirst h y) = y := by
  funext j k i
  simp only [first,solveFirst,right_eq hu]
  unfold diff
  grind
def tail (y : Slab R) : Nat → Strip R
  | 0 => fun _ _ => 0
  | k+1 => fun j => diff (tail y k (j+1)) (y (j+1) k)
def solveSecond (y : Slab R) : Slab R := fun j k => tail y k j
theorem tail_eq {y : Slab R} (e : tied y) (k : Nat) :
    localRow (tail y k) := by
  induction k with
  | zero => intro j;funext i;unfold delta tail;grind
  | succ k ih =>
    intro j
    funext i
    simp only [tail,delta_sub,ih (j+1),e (j+1) k,diff]
theorem second_right {y : Slab R} (e : tied y) :
    first (solveSecond y) = allZero ∧ second (solveSecond y) = y := by
  constructor
  · exact (tie_eq _).mp (fun j k => tail_eq e k j)
  funext j k i
  simp only [second,solveSecond,tail,delta_sub,tail_eq e k j,e j k,diff]
  grind
def combine (h : R) (a b : Slab R) :=
  let x := solveFirst h a
  sub x (solveSecond (sub (second x) b))
theorem two_steps {h : R} (hu : 4*h = 1) (a b : Slab R) (eq : second a = first b) :
    first (combine h a b) = a ∧ second (combine h a b) = b := by
  let x := solveFirst h a
  have c : first x = a := first_right hu a
  have t : tied (sub (second x) b) := by
    rw [tie_eq,first_sub,commute,c,eq]
    funext j k i
    unfold sub diff allZero
    grind
  obtain ⟨v,w⟩ := second_right t
  change first (sub x _) = _ ∧ second (sub x _) = _
  constructor
  · rw [first_sub,v,c]
    funext j k i
    unfold sub diff allZero
    grind
  have e (f g : Slab R) : second (sub f g) = sub (second f) (second g) := by
    funext j k i
    simp only [second,sub,diff,delta]
    grind
  rw [e,w]
  funext j k i
  unfold sub diff
  grind
def lifted (f : Strip R) : Slab R := fun j k => f (j+k)
theorem local_equiv (x : Slab R) :
    first x = allZero ∧ second x = allZero ↔
      ∃ f : Strip R, localRow f ∧ x = lifted f := by
  constructor
  · rintro ⟨a,b⟩
    have e := (tie_eq x).mpr a
    refine ⟨fun j => x j 0,fun j => e j 0,?_⟩
    funext j k i
    change x j k i = x (j+k) 0 i
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      have q := congrFun (congrFun (congrFun b (j+1)) k) i
      rw [second,diff,e j (k+1),allZero,ih (j+1)] at q
      rw [show j+(k+1)=j+1+k by omega]
      grind
  rintro ⟨f,h,rfl⟩
  constructor
  · apply (tie_eq _).mp
    intro j k
    unfold lifted
    rw [show j+1+k=j+k+1 by omega,h]
  funext j k i
  simp only [second,lifted,Nat.add_succ,h (j+k),diff,allZero]
  grind
end R40.Cut
end
end

-- Raw
section
noncomputable section
namespace R40.PAdic.Scale
open R40.Cut
variable {p : ℕ} [Fact p.Prime] (D : Scale p)
def rawX (x : Slab ℂ_[p]) : Slab ℂ_[p] :=
  fun j k i => (2*(j:ℂ_[p])+1)*x j k i + 2*D.pi*delta (x (j+1) k) i
def rawY (x : Slab ℂ_[p]) : Slab ℂ_[p] :=
  fun j k i => (2*(k:ℂ_[p])+1)*x j k i + 2*D.pi*delta (x j (k+1)) i
def factor (u : Bool) (j : ℕ) := if u then D.odd j else D.gauss j
def pack (u v : Bool) (x : Slab ℂ_[p]) : Slab ℂ_[p] :=
  fun j k i => D.factor u j * D.factor v k * x j k i
def unpack (u v : Bool) (x : Slab ℂ_[p]) : Slab ℂ_[p] :=
  fun j k i => (D.factor u j)⁻¹ * (D.factor v k)⁻¹ * x j k i
theorem factor_ne (u : Bool) (j : ℕ) : D.factor u j ≠ 0 := by
  cases u
  · exact D.gauss_ne j
  exact D.odd_ne j
theorem recover (u v : Bool) (x : Slab ℂ_[p]) : D.pack u v (D.unpack u v x) = x := by
  funext j k i
  rw [pack,unpack,← mul_inv,← mul_assoc,mul_inv_cancel₀
    (mul_ne_zero (D.factor_ne u j) (D.factor_ne v k)),one_mul]
theorem inject (u v : Bool) : Function.Injective (D.pack u v) := by
  intro x y eq
  funext j k i
  exact mul_left_cancel₀ (mul_ne_zero (D.factor_ne u j) (D.factor_ne v k))
    (congrFun (congrFun (congrFun eq j) k) i)
theorem odd_shift (j : ℕ) : D.pi*D.gauss (j+1)*2 = -D.odd j := by
  unfold odd
  ring
theorem first_pack (v : Bool) (x : Slab ℂ_[p]) :
    D.rawX (D.pack false v x) = D.pack true v (first x) := by
  funext j k i
  change (2*(j:ℂ_[p])+1)*(D.gauss j*D.factor v k*x j k i) + 2*D.pi*
    (4*(D.gauss (j+1)*D.factor v k*x (j+1) k (i+3))+
    27*(D.gauss (j+1)*D.factor v k*x (j+1) k (i+2))) =
    D.odd j*D.factor v k*(x j k i-(4*x (j+1) k (i+3)+27*x (j+1) k (i+2)))
  rw [← mul_assoc,← mul_assoc,← D.odd_eq]
  unfold odd
  ring
theorem second_pack (u : Bool) (x : Slab ℂ_[p]) :
    D.rawY (D.pack u false x) = D.pack u true (second x) := by
  funext j k i
  change (2*(k:ℂ_[p])+1)*(D.factor u j*D.gauss k*x j k i) + 2*D.pi*
    (4*(D.factor u j*D.gauss (k+1)*x j (k+1) (i+3))+
    27*(D.factor u j*D.gauss (k+1)*x j (k+1) (i+2))) =
    D.factor u j*D.odd k*(x j k i-(4*x j (k+1) (i+3)+27*x j (k+1) (i+2)))
  rw [mul_comm (D.factor u j) (D.gauss k),← mul_assoc,← mul_assoc,← D.odd_eq]
  unfold odd
  ring
def quarter (p : ℕ) [Fact p.Prime] := (4:ℂ_[p])⁻¹
theorem q_unit (p : ℕ) [Fact p.Prime] : 4*quarter p = 1 := mul_inv_cancel₀ (by norm_num)
def hOne (x y : Slab ℂ_[p]) := D.pack false false
  (combine (quarter p) (D.unpack true false x) (D.unpack false true y))
def hTwo (z : Slab ℂ_[p]) :=
  D.pack false true (solveFirst (quarter p) (D.unpack true true z))
theorem raw_bottom (z : Slab ℂ_[p]) : D.rawX (D.hTwo z) = z := by
  rw [hTwo,D.first_pack,first_right (q_unit p),D.recover]
theorem raw_middle (x y : Slab ℂ_[p]) (h : D.rawY x = D.rawX y) :
    D.rawX (D.hOne x y) = x ∧ D.rawY (D.hOne x y) = y := by
  have a : second (D.unpack true false x) = first (D.unpack false true y) := by
    apply D.inject true true
    rw [← D.second_pack,← D.first_pack,D.recover,D.recover,h]
  obtain ⟨f,g⟩ := two_steps (q_unit p) _ _ a
  rw [hOne,D.first_pack,D.second_pack,f,g,D.recover,D.recover]
  exact ⟨rfl,rfl⟩
theorem pack_zero (u v : Bool) : D.pack u v allZero = allZero := by
  funext j k i
  simp [pack,allZero]
theorem raw_top (x : Slab ℂ_[p]) :
    D.rawX x = allZero ∧ D.rawY x = allZero ↔
      ∃ f : Strip ℂ_[p], localRow f ∧ x = D.pack false false (lifted f) := by
  constructor
  · intro h
    have ht : first (D.unpack false false x) = allZero ∧
        second (D.unpack false false x) = allZero := by
      constructor
      · apply D.inject true false
        rw [← D.first_pack,D.recover,D.pack_zero,h.1]
      apply D.inject false true
      rw [← D.second_pack,D.recover,D.pack_zero,h.2]
    obtain ⟨f,hl,eq⟩ := (local_equiv _).mp ht
    exact ⟨f,hl,by rw [← eq,D.recover]⟩
  rintro ⟨f,hl,rfl⟩
  obtain ⟨a,b⟩ := (local_equiv (lifted f)).mpr ⟨f,hl,rfl⟩
  rw [D.first_pack,D.second_pack,a,b,D.pack_zero,D.pack_zero]
  exact ⟨rfl,rfl⟩
end R40.PAdic.Scale
end
end

-- Shift
section
noncomputable section
namespace R40.Cut
variable (K : Type) [Field K]
def rows : Submodule K (Strip K) :=
  { carrier := {f | localRow f}, add_mem' := by
      intro x y hx hy j
      change localRow x at hx
      change localRow y at hy
      funext i
      change delta (fun l => x (j+1) l + y (j+1) l) i = x j i + y j i
      rw [delta_sum,hx,hy]
    zero_mem' := by
      intro j
      funext i
      simp [delta]
    smul_mem' := by
      intro c x hx j
      change localRow x at hx
      funext i
      change delta (fun l => c * x (j+1) l) i = c * x j i
      conv => rhs;rw [← hx j]
      unfold delta
      ring
  }
abbrev V := ↥(rows K)
def shift : Module.End K (V K) where
  toFun x := ⟨fun j i => x.val j (i+1),by
    intro j
    funext i
    exact congrFun ((show localRow x.val from x.property) j) (i+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def liftJ : Module.End K (V K) where
  toFun x := ⟨fun j => x.val (j+1),by
    intro j
    exact (show localRow x.val from x.property) (j+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def centre := Subring.centralizer (Subring.centralizer
  ({shift K,liftJ K} : Set (Module.End K (V K))) : Set (Module.End K (V K)))
abbrev Operators := ↥(centre K)
variable {K}
theorem central_mem (a : Operators K) :
    a.val ∈ Subring.centralizer ({shift K,liftJ K} : Set (Module.End K (V K))) := by
  rw [Subring.mem_centralizer_iff]
  have g := Subring.mem_centralizer_iff.mp a.property
  intro b hb
  apply g
  change b ∈ Subring.centralizer _
  rw [Subring.mem_centralizer_iff]
  intro d hd
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb hd
  rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;> rfl
instance opsCommRing (K : Type) [Field K] : CommRing (Operators K) where
  __ := (inferInstance : Ring (Operators K))
  mul_comm x y := Subtype.ext (Subring.mem_centralizer_iff.mp y.property x.val (central_mem x))
instance action (K : Type) [Field K] : Module (Operators K) (V K) :=
  Module.compHom (V K) (centre K).subtype
instance actionOp (K : Type) [Field K] : Module (Operators K)ᵐᵒᵖ (V K) :=
  Module.compHom (V K) ((centre K).subtype.fromOpposite (fun x y => by
    change (centre K).subtype x * (centre K).subtype y = (centre K).subtype y * (centre K).subtype x
    rw [← map_mul,← map_mul,mul_comm]))
instance centralAction (K : Type) [Field K] : IsCentralScalar (Operators K) (V K) where
  op_smul_eq_smul _ _ := rfl
abbrev Combined (K : Type) [Field K] := TrivSqZeroExt (Operators K) (V K)
def S (K : Type) [Field K] : Operators K := ⟨shift K,by
  intro f h
  exact (Subring.mem_centralizer_iff.mp h (shift K) (by simp)).symm⟩
def J (K : Type) [Field K] : Operators K := ⟨liftJ K,by
  intro f h
  exact (Subring.mem_centralizer_iff.mp h (liftJ K) (by simp)).symm⟩
theorem S_apply (x : V K) (j i : ℕ) :
    (S K • x : V K).val j i = x.val j (i+1) := rfl
theorem J_apply (x : V K) (j i : ℕ) :
    (J K • x : V K).val j i = x.val (j+1) i := rfl
end R40.Cut
end
end
