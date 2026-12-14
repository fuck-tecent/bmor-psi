import Mathlib
import Conjectures.Erdos.P52.Part013

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V : Type} {G : Map V}

def project (p : Dart V → Prop) [DecidablePred p] : Route.Endo V where
  toFun x d := if p d then x d else 0
  map_add' _ _ := by funext d;by_cases h : p d <;> simp [h]
  map_smul' _ _ := by funext d;by_cases h : p d <;> simp [h]

set_option maxHeartbeats 4000000 in
lemma exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  let _ := Fintype.ofFinite V
  obtain ⟨l,R,h⟩ := Route.whole conn
  let b := l.filter (p ·)
  have mem d : d ∈ b ↔ p d := by
    simp only [b,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp fun e => by
      by_contra no
      exact (h.used _ (Finset.mem_univ _) no).2 (fixed _ e)
  let z := project p
  have form x d : z x d = if p d then x d else 0 := rfl
  have zero x : (l.map (z x)).sum = (b.map x).sum := sum_map_ite_filter p _ _
  refine ⟨b,h.nodup.filter _,mem,⟨R.comp z,?_,?_,?_⟩⟩
  · intro x d hd
    exact (h.agree _ _ (.inr (List.mem_filter.mp hd).1)).trans (ite_eq_left ((mem d).mp hd))
  · intro x hx
    refine ⟨fun v => h.balance _ ((zero x).trans hx) v (Finset.mem_univ _),?_⟩
    intro d hd
    have nd := mt (mem d).mpr hd
    have ne : ¬ p (G.flip d) := fun g =>
      nd (by rwa [show d = G.flip d from (G.flip_flip d).symm.trans (fixed _ g)])
    exact h.skew (z x) d (by rw [form,form,ite_eq_right ne,ite_eq_right nd,neg_zero])
  intro x y hx hy
  rw [totalArea_eq]
  apply (h.formula _ _ ((zero x).trans hx) ((zero y).trans hy)).trans
  have key : pair (z x) (z y) = (fun d => if p d then pair x y d else 0) := by
    funext d
    unfold pair
    rw [form,form]
    split <;> rfl
  rw [key]
  exact area_map_ite_filter p l _

set_option maxHeartbeats 4000000 in
lemma order_boundary [Finite V] (conn : G.Preconn) (p : Dart V → Prop)
    (fixed : ∀ d, p d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ p d) ∧ G.OpenLift (List.ofFn stub) := by
  obtain ⟨l,hl,mem,⟨R⟩⟩ := exists_routing conn p fixed
  refine ⟨_,l.get,hl.injective_get,fun d => ?_,?_⟩
  · rw [← mem];exact List.mem_iff_get.symm
  rw [List.ofFn_get]
  exact R.lift hl

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} {G : Map V} {p : V → I} {s : Finset I}

abbrev Block (p : V → I) (i : I) := {v // p v = i}
abbrev sub (G : Map V) (p : V → I) (i) := G.induce (p · = i)
abbrev down {i : I} (d : Dart (Block p i)) : Dart V := onDart Subtype.val d
abbrev ends (G : Map V) (p : V → I) (i) (d : Dart (Block p i)) := p (G.flip (down d)).1

structure Drawing (G : Map V) (p : V → I) (s : Finset I) where
  use : Dart V → Prop
  opp : ∀ d, use d → use (G.flip d)
  b : ∀ i, List (Dart (Block p i))
  mem : ∀ i d, d ∈ b i ↔ use (down d)
  routes : ∀ i, (sub G p i).Routing (b i)
  nod : ∀ i, ((b i).map (ends G p i)).Nodup
  hits : ∀ i j, j ∈ (b i).map (ends G p i) ↔ (i,j) ∈ G.arcs p s

set_option maxHeartbeats 4000000 in
lemma draw [Finite V] [Fintype I] (hp : G.Part p) (s : Finset I) :
    Nonempty (Drawing G p s) := by
  obtain ⟨use,ha,opp,unique⟩ := representatives G p s
  have src i (d : Dart (Block p i)) : p (down d).1 = i := d.1.property
  have arc i (d : Dart (Block p i)) (h : use (down d)) :
      (i,ends G p i d) ∈ G.arcs p s := by
    have a := ha _ h
    rw [src] at a
    exact a
  have fixed i (d : Dart (Block p i)) (h : use (down d)) : (sub G p i).flip d = d :=
    G.induce_flip_of_neg _ _ ((G.mem_arcs p ..).mp (arc i d h)).2.2.1.symm
  choose b nb mem R using fun i =>
    exists_routing (hp i) (fun d => use (down d)) (fixed i)
  refine ⟨⟨use,opp,b,mem,fun i => (R i).some,?_,?_⟩⟩
  · intro i
    apply (nb i).map_on
    intro d hd e he eq
    have u := (mem i d).mp hd
    have same := (unique _ _ (arc _ _ u)).unique
      (show use (down d) ∧ _ from ⟨u,src _ d,rfl⟩)
      (show use (down e) ∧ _ from ⟨(mem i e).mp he,src _ e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun a : Dart V => a.2) same)
  intro i j
  constructor
  · intro a
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp a
    exact arc _ _ ((mem _ _).mp hd)
  intro a
  obtain ⟨d,⟨u,t,e⟩,_⟩ := unique i j a
  exact List.mem_map.mpr ⟨(⟨d.1,t⟩,d.2),(mem i _).mpr u,e⟩

end SumProductProof.Map.Minor

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} {G : Map V} {p : V → I} {s : Finset I}

def Skew (x : I → I → ℚ) := ∀ i j, x j i = -x i j
def Balanced (l : I → List I) (x : I → I → ℚ) := ∀ i, ((l i).map (x i)).sum = 0

namespace Drawing

variable (D : Drawing G p s)

def word (i : I) := (D.b i).map (ends G p i)
abbrev row (G : Map V) (p : V → I) (i : I) (x : I → I → ℚ) :=
  x i ∘ ends G p i

def part (i : I) : (I → I → ℚ) →ₗ[ℚ] Dart (Block p i) → ℚ where
  toFun x := (D.routes i).route (row G p i x)
  map_add' x y := (D.routes i).route.map_add (row G p i x) (row G p i y)
  map_smul' c x := (D.routes i).route.map_smul c (row G p i x)

abbrev atDart (p : V → I) (d : Dart V) : Dart (Block p (p d.1)) := (⟨_,rfl⟩,d.2)

def lift : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ where
  toFun x d := D.part _ x (atDart p d)
  map_add' x y := funext fun d => congrFun ((D.part _).map_add x y) (atDart p d)
  map_smul' c x := funext fun d => congrFun ((D.part _).map_smul c x) (atDart p d)

set_option maxHeartbeats 4000000 in
lemma restrict (x) i (d : Dart (Block p i)) : D.lift x (down d) = D.part i x d := by
  obtain ⟨⟨v,hv⟩,q⟩ := d
  subst i
  rfl

set_option maxHeartbeats 4000000 in
lemma bal {x} (h : Balanced D.word x) (i) : ((D.b i).map (row G p i x)).sum = 0 := by
  simpa only [word,List.map_map,row] using h i

set_option maxHeartbeats 4000000 in
lemma flow {x} (a : Skew x) (h : Balanced D.word x) : G.Flow [] (D.lift x) := by
  have localF i : (sub G p i).Flow (D.b i) (D.part i x) := (D.routes i).flow _ (D.bal h i)
  have val d (g : D.use d) : D.lift x d = x (p d.1) (p (G.flip d).1) :=
    (D.routes _).agree (row G p _ x) (atDart p d) ((D.mem _ _).mpr g)
  have off d (g : ¬D.use d) (z : p (G.flip d).1 ≠ p d.1) : D.lift x d = 0 := by
    have n := (localF _).neg (atDart p d) (mt (D.mem _ _).mp g)
    rw [G.induce_flip_of_neg _ _ z] at n
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp n)
  refine ⟨fun v => (localF _).sum ⟨v,rfl⟩,?_⟩
  intro d _
  by_cases g : D.use d
  · rw [val _ (D.opp _ g),val _ g,flip_flip]
    exact a _ _
  by_cases z : p (G.flip d).1 = p d.1
  · have e : down ((sub G p _).flip (atDart p d)) = G.flip d := by
      rw [G.induce_flip_of_pos _ _ z]
    rw [← e,D.restrict]
    exact (localF _).neg (atDart p d) (mt (D.mem _ _).mp g)
  have ng : ¬ D.use (G.flip d) := fun v => g (by simpa using D.opp _ v)
  rw [off _ ng (by simpa using Ne.symm z),off _ g z,neg_zero]

end Drawing

end SumProductProof.Map.Minor

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} {G : Map V} {p : V → I} {s : Finset I}

variable [Fintype I]

def LowRank (l : I → List I) (k : ℕ) : Prop :=
  ∃ t : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ x y : I → I → ℚ,
    Skew x → Skew y → Balanced l x → Balanced l y → t x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

set_option maxHeartbeats 4000000 in
lemma Drawing.total [Fintype V] (D : Drawing G p s) (x y)
    (a : Balanced D.word x) (b : Balanced D.word y) :
    ∑ i, area ((D.word i).map (pair (x i) (y i))) =
      totalArea (pair (D.lift x) (D.lift y)) := by
  rw [totalArea_eq,← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea (pair (D.part i x) (D.part i y)) := by
      rw [word,List.map_map]
      exact ((D.routes i).areas _ _ (D.bal a i) (D.bal b i)).symm
    _ = totalArea ((pair (D.lift x) (D.lift y)) ∘ (@down V I p i)) := by
      congr 1
      funext d
      simp only [Function.comp_apply,pair,D.restrict]
    _ = _ := totalArea_eq _

set_option maxHeartbeats 4000000 in
lemma contraction [Finite V] {k : ℕ} (h : G.Limited k) (p : V → I) (hp : G.Part p)
    (s : Finset I) : ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  let _ := Fintype.ofFinite V
  obtain ⟨D⟩ := draw hp s
  obtain ⟨t,ht⟩ := h
  refine ⟨D.word,D.nod,D.hits,t.comp D.lift,?_⟩
  intro x y sx sy a b z
  rw [D.total x y a b]
  exact ht _ ((D.flow sx a).pair (D.flow sy b)) z

end SumProductProof.Map.Minor

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
variable {n : ℕ}

set_option maxHeartbeats 4000000 in
lemma cycle_induction [NeZero n] {P : Fin n → Prop} (start : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact Fin.induction start (fun j e => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc e) i

set_option maxHeartbeats 4000000 in
lemma potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r+x i.castSucc
    have e (i : Fin n) : c (i.castSucc+1) - c i.castSucc = x i.castSucc := by
      simp [c,Fin.coeSucc_eq_succ]
    refine ⟨c,Fin.lastCases ?_ e⟩
    have z : ∑ i, (c (i+1)-c i) = ∑ i, x i := by
      rw [Finset.sum_sub_distrib,h,sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight 1) c
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc x] at z
    simp only [e] at z
    exact add_left_cancel z

set_option maxHeartbeats 4000000 in
lemma summation (x y c : Fin (n+1) → ℚ)
    (h : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn (pair x y)) + (2*c 0 + ∑ i, x i)*(∑ i, y i) =
      ∑ i, (2*c i + x i)*y i := by
  induction n with
  | zero => simp [area,wedge,pair]
  | succ n ih =>
    have tail := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ) (fun i => h i.succ)
    have first : c (Fin.succ 0) - c 0 = x 0 := h 0
    rw [show pair (x ∘ Fin.succ) (y ∘ Fin.succ) = (fun i => (x i.succ,y i.succ)) from rfl] at tail
    simp only [comp_apply] at tail
    rw [List.ofFn_succ,area_cons,List.sum_ofFn,Fin.sum_univ_succ x,Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge,Prod.fst_sum,Prod.snd_sum,pair]
    linear_combination tail - 2 * (∑ i, y (Fin.succ i)) * first

set_option maxHeartbeats 4000000 in
lemma area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn (pair x y)) = ∑ i, (2*c i + x i) * y i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    simpa only [hy,mul_zero,add_zero] using
      summation x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)

end SumProductProof.Map.Euler

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {I : Type} {s : Finset I}

structure Rows (s : Finset I) where
  l : I → List I
  nod : ∀ i, (l i).Nodup
  internal : ∀ i j, j ∈ l i → i ∈ s
  simple : ∀ i, i ∉ l i
  sym : ∀ i j, j ∈ l i → i ∈ l j

namespace Rows

variable (R : Rows s)

abbrev D := (i : I) × Fin (R.l i).length
abbrev tip (d : R.D) := (R.l d.1).get d.2
set_option maxHeartbeats 4000000 in
lemma listed (d : R.D) : R.tip d ∈ R.l d.1 := List.get_mem _ _
abbrev src (d : R.D) : s := ⟨d.1,R.internal _ _ (R.listed d)⟩

set_option maxHeartbeats 4000000 in
lemma unique {d e : R.D} (a : d.1 = e.1) (b : R.tip d = R.tip e) : d = e := by
  obtain ⟨i,x⟩ := d
  obtain ⟨j,y⟩ := e
  change i = j at a
  subst j
  exact congrArg (Sigma.mk i) ((R.nod i).injective_get b)

set_option maxHeartbeats 4000000 in
lemma tip_ne (d : R.D) : R.tip d ≠ d.1 :=
  fun h => R.simple _ (h ▸ R.listed d)

def rev (d : R.D) : R.D :=
  ⟨R.tip d,(List.mem_iff_get.mp (R.sym _ _ (R.listed d))).choose⟩

@[simp] lemma rev_src (d : R.D) : (R.rev d).1 = R.tip d := rfl
@[simp] lemma rev_tip (d : R.D) : R.tip (R.rev d) = d.1 :=
  (List.mem_iff_get.mp (R.sym _ _ (R.listed d))).choose_spec

set_option maxHeartbeats 4000000 in
lemma inv : Function.Involutive R.rev := fun d => R.unique (R.rev_tip d) (R.rev_tip _)

set_option maxHeartbeats 4000000 in
lemma rev_ne (d : R.D) : R.rev d ≠ d := fun e => R.tip_ne d (congrArg Sigma.fst e)

def rot (d : R.D) : R.D := ⟨d.1,finRotate _ d.2⟩
@[simp] lemma rot_src (d : R.D) : (R.rot d).1 = d.1 := rfl

set_option maxHeartbeats 4000000 in
lemma rot_ne (h : ∀ i ∈ s, 2 ≤ (R.l i).length) (d : R.D) : R.rot d ≠ d := by
  obtain ⟨i,x⟩ := d
  have a := h i (R.src ⟨i,x⟩).property
  intro e
  have inj : Function.Injective (fun y : Fin (R.l i).length => (⟨i,y⟩ : R.D)) := by
    intro u v eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  have bad : finRotate _ x = x := inj e
  let _ : NeZero (R.l i).length := ⟨by omega⟩
  rw [finRotate_apply] at bad
  have eq : (1 : Fin (R.l i).length) = 0 := add_left_cancel (bad.trans (add_zero x).symm)
  have val : (1 : Fin (R.l i).length).val = 1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  rw [eq] at val
  exact absurd val (by simp)

set_option maxHeartbeats 4000000 in
lemma face_ne (d : R.D) : (R.rot ∘ R.rev) d ≠ d :=
  fun e => R.tip_ne d (congrArg Sigma.fst e)

set_option maxHeartbeats 4000000 in
lemma face_twice (h : ∀ i ∈ s, 2 ≤ (R.l i).length) (d : R.D) :
    (R.rot ∘ R.rev) ((R.rot ∘ R.rev) d) ≠ d := by
  intro bad
  have t : R.tip (R.rot (R.rev d)) = d.1 := congrArg Sigma.fst bad
  exact R.rot_ne h (R.rev d) (R.unique rfl (t.trans (R.rev_tip d).symm))

end Rows

end SumProductProof.Map.Minor

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
variable {D : Type}

def markCycle (f : D → D) (d : D) : {z : D → ℚ // ∀ a, z (f a) = z a} → ℚ :=
  fun z => z.val d
abbrev Cycles (f : D → D) := Set.range (markCycle f)
abbrev tag (f : D → D) (d : D) : Cycles f := Set.rangeFactorization (markCycle f) d

set_option maxHeartbeats 4000000 in
lemma tag_step (f : D → D) (d) : tag f (f d) = tag f d :=
  Subtype.ext (funext fun z => z.property d)

set_option maxHeartbeats 4000000 in
lemma realize {f : D → D} (z : D → ℚ) (h : ∀ d, z (f d) = z d) :
    ∃ a : Cycles f → ℚ, ∀ d, a (tag f d) = z d :=
  ⟨fun t => t.val ⟨z,h⟩,fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
lemma cycle_count [Finite D] (f : D → D) {n : ℕ} (seq : D → Fin n → D)
    (stay : ∀ d i, tag f (seq d i) = tag f d) (distinct : ∀ d, Injective (seq d)) :
    n*Nat.card (Cycles f) ≤ Nat.card D := by
  choose rep hr using (Set.rangeFactorization_surjective (f := markCycle f))
  let g (p : Fin n × Cycles f) := seq (rep p.2) p.1
  have label (i t) : tag f (g (i,t)) = t := (stay _ _).trans (hr t)
  have inj : Injective g := by
    rintro ⟨i,t⟩ ⟨j,s⟩ h
    have eq : t = s := (label i t).symm.trans ((congrArg (tag f) h).trans (label j s))
    subst s
    exact Prod.ext (distinct _ h) rfl
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective g inj

set_option maxHeartbeats 4000000 in
lemma at_least_two [Finite D] (f : D → D) (n : ∀ d, f d ≠ d) :
    2*Nat.card (Cycles f) ≤ Nat.card D := by
  apply cycle_count f (fun d => ![d,f d])
  · intro d i
    fin_cases i
    · rfl
    exact tag_step f d
  intro d i j e
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm (n d)]

set_option maxHeartbeats 4000000 in
lemma at_least_three [Finite D] (f : D → D) (n : ∀ d, f d ≠ d)
    (m : ∀ d, f (f d) ≠ d) : 3*Nat.card (Cycles f) ≤ Nat.card D := by
  apply cycle_count f (fun d => ![d,f d,f (f d)])
  · intro d i
    fin_cases i
    · rfl
    · exact tag_step f d
    exact (tag_step f _).trans (tag_step f d)
  intro d i j e
  fin_cases i <;> fin_cases j <;>
    simp_all [Ne.symm (n d),Ne.symm (m d),Ne.symm (n (f d))]

end SumProductProof.Map.Euler

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open LinearMap
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

set_option maxHeartbeats 4000000 in
lemma through (A : V →ₗ[ℚ] W) (u : V →ₗ[ℚ] ℚ) (h : ∀ x, A x = 0 → u x = 0) :
    ∃ g : W →ₗ[ℚ] ℚ, ∀ x, u x = g (A x) := by
  have same {x y : V} (e : A x = A y) : u x = u y := by
    rw [← sub_eq_zero,← map_sub]
    exact h _ (by simp [e])
  choose rep hr using fun z : LinearMap.range A => z.property
  let r : LinearMap.range A →ₗ[ℚ] ℚ := {
    toFun z := u (rep z)
    map_add' x y := by
      rw [← map_add]
      apply same
      rw [hr,map_add,hr,hr]
      rfl
    map_smul' c x := by
      change u _ = c • u _
      rw [← map_smul]
      apply same
      rw [hr,map_smul,hr]
      rfl
  }
  obtain ⟨g,hg⟩ := r.exists_extend
  refine ⟨g,fun x => ?_⟩
  let w := A.rangeRestrict x
  change u x = (g.comp (LinearMap.range A).subtype) w
  rw [hg]
  exact same (hr w).symm

end SumProductProof.Map.Euler

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

variable {D J : Type} [Fintype D] {src : D → J} {rev rot : D → D}

def flux (src : D → J) : (D → ℚ) →ₗ[ℚ] (J → ℚ) where
  toFun x i := ∑ d, if src d = i then x d else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp

def rep (f : D → D) (z : Cycles f) := z.property.choose
omit [Fintype D] in
set_option maxHeartbeats 4000000 in
lemma tag_rep (f : D → D) (z : Cycles f) : tag f (rep f z) = z :=
  Subtype.ext z.property.choose_spec

def symPart (rev : D → D) : (D → ℚ) →ₗ[ℚ] (Cycles rev → ℚ) where
  toFun x z := x (rep rev z) + x (rev (rep rev z))
  map_add' x y := by funext; simp only [Pi.add_apply]; abel
  map_smul' c x := by funext; simp [mul_add]

omit [Fintype D] in
set_option maxHeartbeats 4000000 in
lemma sym_zero (r : Function.Involutive rev) (x : D → ℚ) :
    symPart rev x = 0 ↔ ∀ d, x (rev d) = -x d := by
  have h (d) : (fun d => x d + x (rev d)) (rev d) = x d + x (rev d) := by
    dsimp only
    rw [r d,add_comm]
  obtain ⟨v,hv⟩ := realize (f:=rev) (fun d => x d + x (rev d)) h
  constructor
  · intro eq d
    have e : x (rep rev (tag rev d)) + x (rev (rep rev (tag rev d))) = 0 :=
      congrFun eq (tag rev d)
    rw [← hv,tag_rep,hv,add_comm] at e
    exact eq_neg_of_add_eq_zero_left e
  intro e
  funext z
  change x (rep rev z) + x (rev (rep rev z)) = 0
  rw [e,add_neg_cancel]

def delta (d : D) (a : D) : ℚ := if d = a then 1 else 0

set_option maxHeartbeats 4000000 in
lemma flux_delta (src : D → J) (d : D) :
    flux src (delta d) = delta (src d) := by
  funext i
  change (∑ a, if src a = i then delta d a else 0) = _
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp [delta]
  exact fun a _ h => by simp [delta,Ne.symm h]

def dot (z : D → ℚ) : (D → ℚ) →ₗ[ℚ] ℚ where
  toFun y := ∑ d, z d * y d
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_left_comm c]

set_option maxHeartbeats 4000000 in
lemma dot_delta (z : D → ℚ) (d : D) : dot z (delta d) = z d := by simp [dot,delta]

end SumProductProof.Map.Euler

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

variable {D J : Type} [Fintype D] {src : D → J} {rev rot : D → D}

set_option maxHeartbeats 4000000 in
lemma offset (r : Function.Involutive rev) (z : D → ℚ)
    (ann : ∀ y, flux src y = 0 → (∀ d, y (rev d) = -y d) → dot z y = 0) :
    ∃ w : J → ℚ, ∀ d, z d - z (rev d) = w (src d) - w (src (rev d)) := by
  let A := (flux src).prod (symPart rev)
  have vanishes (y) (h : A y = 0) : dot z y = 0 :=
    ann _ (congrArg Prod.fst h) ((sym_zero r y).mp (congrArg Prod.snd h))
  obtain ⟨g,hg⟩ := through A (dot z) vanishes
  refine ⟨fun i => g (delta i,0),?_⟩
  intro d
  let y := delta d - delta (rev d)
  have no : symPart rev y = 0 := by
    apply (sym_zero r _).mpr
    intro e
    have h : d = rev e ↔ rev d = e := by
      constructor <;> intro k
      · rw [k,r e]
      rw [← k,r d]
    simp only [y,Pi.sub_apply,delta,h,r.injective.eq_iff]
    abel
  have aa : A y = (delta (src d),0) - (delta (src (rev d)),0) := by
    refine Prod.ext ?_ ?_
    · change flux src (delta d - delta (rev d)) = delta (src d) - delta (src (rev d))
      rw [map_sub,flux_delta,flux_delta]
    change symPart rev y = 0 - 0
    rw [no,sub_zero]
  have t := hg y
  rw [aa,map_sub] at t
  simpa only [y,map_sub,dot_delta] using t

def changeAlong (rev rot : D → D) :
    (Cycles (rot ∘ rev) → ℚ) →ₗ[ℚ] (D → ℚ) where
  toFun a d := a (tag (rot ∘ rev) (rot d)) - a (tag (rot ∘ rev) d)
  map_add' x y := by funext; simp only [Pi.add_apply]; abel
  map_smul' c x := by funext; simp [mul_sub]

set_option maxHeartbeats 4000000 in
lemma face_values (r : Function.Involutive rev) (atV : ∀ d, src (rot d) = src d)
    (x c : D → ℚ) (op : ∀ d, x (rev d) = -x d) (grad : ∀ d, c (rot d)-c d = x d)
    (ann : ∀ y, flux src y = 0 → (∀ d, y (rev d) = -y d) →
      dot (fun d => 2*c d+x d) y = 0) : x ∈ LinearMap.range (changeAlong rev rot) := by
  obtain ⟨w,hw⟩ := offset r _ ann
  let t d := c d - w (src d)/2
  have stay (d) : t ((rot ∘ rev) d) = t d := by
    dsimp only [t,Function.comp_apply]
    rw [atV]
    have u := hw d
    linear_combination grad (rev d) - u / 2 + op d / 2
  obtain ⟨a,ha⟩ := realize t stay
  refine ⟨a,?_⟩
  funext d
  change a (tag _ (rot d)) - a (tag _ d) = x d
  rw [ha,ha]
  dsimp only [t]
  rw [atV,sub_sub_sub_cancel_right,grad]

end SumProductProof.Map.Euler

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

variable {D J : Type} [Fintype D] {src : D → J} {rev rot : D → D}

open Module LinearMap

set_option maxHeartbeats 4000000 in
lemma euler_bound [Fintype J] (src : D → J) (rev rot : D → D)
    (r : Function.Involutive rev) (nf : ∀ d, rev d ≠ d)
    (v : ∀ d, src (rot d) = src d)
    (one : ∀ d, (rot ∘ rev) d ≠ d) (two : ∀ d, (rot ∘ rev) ((rot ∘ rev) d) ≠ d)
    {k : ℕ} (test : (D → ℚ) →ₗ[ℚ] (Fin k → ℚ))
    (localArea : ∀ x, flux src x = 0 → (∀ d, x (rev d) = -x d) → test x = 0 →
      ∃ c : D → ℚ, (∀ d, c (rot d)-c d = x d) ∧
        ∀ y, flux src y = 0 → (∀ d, y (rev d) = -y d) →
          dot (fun d => 2*c d+x d) y = 0) :
    Fintype.card D ≤ 6*(Fintype.card J+k) := by
  let _ := Fintype.ofFinite (Cycles rev)
  let _ := Fintype.ofFinite (Cycles (rot ∘ rev))
  let A := (flux src).prod ((symPart rev).prod test)
  let B := changeAlong rev rot
  have contain : ker A ≤ LinearMap.range B := by
    intro x hx
    change (flux src x,symPart rev x,test x) = (0,0,0) at hx
    obtain ⟨a,b,t⟩ := (by simpa only [Prod.mk.injEq] using hx :
      flux src x = 0 ∧ symPart rev x = 0 ∧ test x = 0)
    have op := (sym_zero r _).mp b
    obtain ⟨c,g,h⟩ := localArea x a op t
    exact face_values r v x c op g h
  have ka := (Submodule.finrank_mono contain).trans (LinearMap.finrank_range_le B)
  have ra := Submodule.finrank_le (LinearMap.range A)
  have total := A.finrank_range_add_finrank_ker
  have edges := at_least_two rev nf
  have faces := at_least_three (rot ∘ rev) one two
  simp only [finrank_prod,finrank_pi,Fintype.card_fin,Nat.card_eq_fintype_card] at ka ra total edges faces
  omega

end SumProductProof.Map.Euler

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Minor.Rows

variable {I : Type} {s : Finset I} (R : Rows s)

open Euler
variable [Fintype I]

def read : (R.D → ℚ) →ₗ[ℚ] I → I → ℚ where
  toFun x i j := ∑ d : R.D, if d.1 = i ∧ R.tip d = j then x d else 0
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  map_smul' c x := by
    funext i j
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp

set_option maxHeartbeats 4000000 in
lemma read_at (x) (d : R.D) : R.read x d.1 (R.tip d) = x d := by
  change (∑ a : R.D, if a.1 = d.1 ∧ R.tip a = R.tip d then x a else 0) = x d
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp
  exact fun a _ h => ite_eq_right fun e => h (R.unique e.1 e.2)

set_option maxHeartbeats 4000000 in
lemma skew (x) (h : ∀ d, x (R.rev d) = -x d) : Skew (R.read x) := by
  intro i j
  change (∑ d : R.D, if d.1 = j ∧ R.tip d = i then x d else 0) =
    -(∑ d : R.D, if d.1 = i ∧ R.tip d = j then x d else 0)
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv R.inv.toPerm _ _ fun d => ?_
  change _ = -(if (R.rev d).1 = i ∧ R.tip (R.rev d) = j then x (R.rev d) else 0)
  rw [R.rev_src,R.rev_tip,h]
  split_ifs <;> first | tauto | simp

set_option maxHeartbeats 4000000 in
lemma row (x) (a : flux R.src x = 0) (i : I) :
    ∑ j : Fin (R.l i).length, x ⟨i,j⟩ = 0 := by
  by_cases hi : i ∈ s
  · have eq := congrFun a ⟨i,hi⟩
    simp only [flux,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at eq
    rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at eq
    · simpa [src] using eq
    intro j _ h
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg Subtype.val e)
  have a : IsEmpty (Fin (R.l i).length) := ⟨fun j => hi (R.src ⟨i,j⟩).property⟩
  exact Finset.sum_eq_zero fun j _ => isEmptyElim j

set_option maxHeartbeats 4000000 in
lemma balanced (x) (a : flux R.src x = 0) : Balanced R.l (R.read x) := by
  intro i
  conv_lhs => rw [← List.ofFn_get (R.l i),List.map_ofFn,List.sum_ofFn]
  exact (Finset.sum_congr rfl fun j _ => R.read_at x ⟨i,j⟩).trans (R.row x a i)

end SumProductProof.Map.Minor.Rows

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Minor.Rows

variable {I : Type} {s : Finset I} (R : Rows s)

open Euler
variable [Fintype I]

set_option maxHeartbeats 4000000 in
lemma corners (x : R.D → ℚ) (h : flux R.src x = 0) :
    ∃ c : R.D → ℚ, ∀ d, c (R.rot d) - c d = x d := by
  have each (i) : ∃ c : Fin (R.l i).length → ℚ, ∀ j, c (finRotate _ j) - c j = x ⟨i,j⟩ := by
    cases isEmpty_or_nonempty (Fin (R.l i).length) with
    | inl e => exact ⟨0,fun j => isEmptyElim j⟩
    | inr e =>
      let _ := (Classical.choice e).neZero
      obtain ⟨c,hc⟩ := potential_exists _ (R.row x h i)
      exact ⟨c,fun j => by rw [finRotate_apply]; exact hc j⟩
  choose c hc using each
  exact ⟨fun d => c d.1 d.2,fun d => hc _ _⟩

set_option maxHeartbeats 4000000 in
lemma total (x y c : R.D → ℚ) (hy : flux R.src y = 0)
    (g : ∀ d, c (R.rot d) - c d = x d) :
    ∑ i, area ((R.l i).map (pair (R.read x i) (R.read y i))) =
      dot (fun d => 2*c d + x d) y := by
  change _ = ∑ d : R.D, (2*c d + x d)*y d
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  let idx : Fin (R.l i).length → R.D := fun j => ⟨i,j⟩
  have eq : (R.l i).map (pair (R.read x i) (R.read y i)) =
      List.ofFn (pair (x ∘ idx) (y ∘ idx)) := by
    conv_lhs => rw [← List.ofFn_get (R.l i),List.map_ofFn]
    congr 1
    exact funext fun j => Prod.ext (R.read_at x ⟨i,j⟩) (R.read_at y ⟨i,j⟩)
  rw [eq]
  cases isEmpty_or_nonempty (Fin (R.l i).length) with
  | inl e =>
    have z : List.ofFn (pair (x ∘ idx) (y ∘ idx)) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_ofFn]
      exact Nat.eq_zero_of_not_pos (fun h => e.false ⟨0,h⟩)
    rw [z]
    simp [area]
  | inr e =>
    let _ := (Classical.choice e).neZero
    refine area_formula (x ∘ idx) (y ∘ idx) (c ∘ idx) ?_ (R.row y hy i)
    intro j
    simpa only [rot,idx,Function.comp_apply,finRotate_apply] using g ⟨i,j⟩

set_option maxHeartbeats 4000000 in
lemma count {k} (degree : ∀ i ∈ s, 2 ≤ (R.l i).length) (h : LowRank R.l k) :
    Fintype.card R.D ≤ 6*(s.card+k) := by
  obtain ⟨test,ht⟩ := h
  rw [← Fintype.card_coe]
  apply euler_bound R.src R.rev R.rot R.inv R.rev_ne (fun d => rfl)
    R.face_ne (R.face_twice degree) (test.comp R.read)
  intro x hx sx tx
  obtain ⟨c,hc⟩ := R.corners x hx
  refine ⟨c,hc,fun y hy sy => ?_⟩
  rw [← R.total _ _ _ hy hc]
  exact ht _ _ (R.skew x sx) (R.skew y sy) (R.balanced _ hx) (R.balanced _ hy) tx

end SumProductProof.Map.Minor.Rows

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

open Minor Finset
variable {V I : Type} [Finite V] [Fintype I] {k : ℕ} {G : Map V}

omit [Finite V] in
set_option maxHeartbeats 4000000 in
lemma count_rows (p : V → I) {s : Finset I} (R : Rows s)
    (hits : ∀ i j, j ∈ R.l i ↔ (i,j) ∈ G.arcs p s) :
    Fintype.card R.D = (G.arcs p s).card := by
  let f (d : R.D) : G.arcs p s := ⟨(d.1,R.tip d),(hits ..).mp (R.listed d)⟩
  have inj : Function.Injective f := fun d e h => R.unique
      (congrArg (fun x => x.val.1) h) (congrArg (fun x => x.val.2) h)
  have sur : Function.Surjective f := by
    rintro ⟨⟨i,j⟩,h⟩
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp ((hits i j).mpr h)
    exact ⟨⟨i,a⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans (Fintype.card_coe _)

set_option maxHeartbeats 4000000 in
theorem Limited.arcs_le (h : G.Limited k) (p : V → I) (hp : G.Part p) (s : Finset I) :
    (G.arcs p s).card ≤ 6*(s.card+k) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨l,nd,hit,low⟩ := contraction h p hp s
    let R : Rows s := {
      l := l
      nod := nd
      internal := fun i j g => ((G.mem_arcs p ..).mp ((hit i j).mp g)).1
      simple := fun i g => ((G.mem_arcs p ..).mp ((hit i i).mp g)).2.2.1 rfl
      sym := fun i j g => (hit j i).mpr (G.arc_swap p ((hit i j).mp g))
    }
    by_cases small : ∀ i ∈ s, 2 ≤ (l i).length
    · rw [← count_rows p R hit]
      exact R.count small low
    push Not at small
    obtain ⟨i,hi,thin⟩ := small
    obtain ⟨j,u⟩ := G.little_neighbor _ _ (hit i) (not_le.mpr thin)
    have less := ih (s.erase i) (erase_ssubset hi)
    have e := G.arc_erase p u
    rw [card_erase_of_mem hi] at less
    have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    omega

set_option maxHeartbeats 4000000 in
theorem Limited.sparse (h : G.Limited k) : G.Sparse k := by
  intro J _ p hp s
  let _ := Fintype.ofFinite J
  have b := h.arcs_le p hp s
  omega

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {V W : Type} {G : Map V} {b k : ℕ} {terminal : V → Option (Fin b)}

structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each : ∀ i : Fin b, ∃! v, terminal v = some i
  stub : ∀ v, terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of : ∀ r : Fin b → V, (∀ i, terminal (r i) = some i) →
    G.Disk (List.ofFn fun i => (r i,0))

set_option maxHeartbeats 4000000 in
lemma Flow.closed {u : Dart V → Plane} (h : G.Flow [] u)
    {d} (e : G.flip d = d) : u d = 0 := by
  have g := h.neg d (by simp)
  rw [e] at g
  exact Prod.ext (neg_eq_self.mp (congrArg Prod.fst g.symm))
    (neg_eq_self.mp (congrArg Prod.snd g.symm))

set_option maxHeartbeats 4000000 in
lemma Disk.closed {l} (h : G.Disk l) (fixed : ∀ d ∈ l, G.flip d = d) : G.Disk [] := by
  intro u hu
  rw [h u ⟨hu.sum,fun d _ => hu.neg d (by simp)⟩]
  change area (l.map u) = 0
  clear h
  induction l with
  | nil => rfl
  | cons d t ih =>
    have z := hu.closed (fixed d (by simp))
    simp [ih fun a ha => fixed a (by simp [ha]),z,wedge]

set_option maxHeartbeats 4000000 in
lemma Disk.limited (h : G.Disk []) : G.Limited k :=
  ⟨0,fun u g _ => h u g⟩

namespace Panel
variable (h : G.Panel terminal)

def root (i : Fin b) : V := (h.each i).exists.choose
set_option maxHeartbeats 4000000 in
lemma terminal_root (i : Fin b) : terminal (h.root i) = some i := (h.each i).exists.choose_spec
set_option maxHeartbeats 4000000 in
lemma eq_root {v : V} {i} (e : terminal v = some i) : v = h.root i :=
  (h.each i).unique e (h.terminal_root i)
set_option maxHeartbeats 4000000 in
lemma root_injective : Injective h.root := fun i j e =>
  Option.some.inj (by rw [← h.terminal_root i,← h.terminal_root j,e])
@[simp] lemma flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by rw [h.terminal_root]; simp)
set_option maxHeartbeats 4000000 in
lemma disk : G.Disk (List.ofFn fun i => (h.root i,0)) := h.disk_of h.root h.terminal_root
include h
set_option maxHeartbeats 4000000 in
lemma limited : G.Limited 0 := by
  apply Disk.limited
  refine h.disk.closed ?_
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact h.flip_root i
set_option maxHeartbeats 4000000 in
lemma sparse [Finite V] : G.Sparse 0 := h.limited.sparse
end Panel

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof

structure Knit (b : ℕ) (D : Type) where
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (h : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
    Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  charge : R → D → ℤ
  heat : R → ℕ
instance instP52Knitfinite : (fun {α : Sort _} (_ : α) => α) (@Knit.finite) := @Knit.finite

namespace Knit
variable {b : ℕ} {D : Type} {V : Type} [Finite V]

variable (L : Knit b D)
def roots (m : Multiset L.R) := (m.map L.terminal).count (some ⟨0,L.pos⟩)
def Exposes (x : Fin b → Bool) (m : Multiset L.R) :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i
def cost (m : Multiset L.R) : D → ℤ := (m.map L.charge).sum

structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m

structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows

set_option maxHeartbeats 4000000 in
lemma Cfg.ext {L : Knit b D} {x : Fin b → Bool} {a b : L.Cfg x} (h0 : a.rows = b.rows) : a = b := by
  cases a; cases b; simp_all

variable {L} {x : Fin b → Bool} {m : Multiset L.R} {f : V → L.R}
@[simp] lemma exposes_tab :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]

set_option maxHeartbeats 4000000 in
lemma Valid.nonempty (h : L.Valid x m) (e : Multiset.tab f = m) : Nonempty V := by
  have g := h.roots
  rw [Knit.roots,← e, Multiset.map_tab, Multiset.count_tab] at g
  obtain ⟨⟨v,_⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq g.symm)).1
  exact ⟨v⟩

set_option maxHeartbeats 4000000 in
lemma Valid.sound (h : L.Valid x m) (e : Multiset.tab f = m)
    {G : Map V} (g : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f g h.roots.le
set_option maxHeartbeats 4000000 in
lemma Valid.exists_match (h : L.Valid x m) (e : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal
set_option maxHeartbeats 4000000 in
lemma Valid.sock_inj (h : L.Valid x m) (e : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,g⟩ := h.exists_match e
  exact (h.sound e g).1
set_option maxHeartbeats 4000000 in
lemma Valid.inj (h : L.Valid x m) (e : Multiset.tab f = m) : Function.Injective f := by
  intro v w eq
  have a : ((v,0) : Dart V) = (w,0) := h.sock_inj e (by simp [onPorts,eq])
  exact congrArg Prod.fst a
set_option maxHeartbeats 4000000 in
lemma Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)
instance : Fintype (L.Cfg x) := by
  let _ := Fintype.ofFinite L.R
  let f : L.Cfg x → Finset L.R := fun c => ⟨c.rows,c.valid.nodup⟩
  have : Finite (L.Cfg x) := Finite.of_injective f fun _ _ h => Cfg.ext (congrArg Finset.val h)
  exact Fintype.ofFinite _
end Knit

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {I X Y : Type}

set_option maxHeartbeats 4000000 in
lemma finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (h : ∀ y, (f y).length ≤ n) : Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let code (y : Y) (i : Fin n) := (f y)[i.val]?
  have inj : Injective code := by
    intro a b e
    apply hf
    apply List.ext_getElem?
    intro i
    by_cases g : i < n
    · exact congrFun e ⟨i,g⟩
    rw [List.getElem?_eq_none ((h _).trans (not_lt.mp g)),
      List.getElem?_eq_none ((h _).trans (not_lt.mp g))]
  refine ⟨Finite.of_injective code inj,?_⟩
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective code inj

set_option maxHeartbeats 4000000 in
lemma finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (h : ∀ y, (f y).card ≤ n) : Finite Y ∧ Nat.card Y ≤ (Nat.card X+1)^n := by
  let g y := (f y).toList
  have inj : Injective g := fun u v e => hf (by
    simpa [g] using congrArg (fun a : List X => (a : Multiset X)) e)
  exact finite_card_list inj (n:=n) fun y => by simpa [g] using h y

def separate (a : List X) (c : List (Option X)) : List (Option X) := a.map some ++ none :: c

set_option maxHeartbeats 4000000 in
lemma decode_separator {a b : List X} {c d : List (Option X)} (h : separate a c = separate b d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [separate]
  | cons x a ih =>
    cases b with
    | nil => simp [separate] at h
    | cons y b =>
      have e : x = y ∧ separate a c = separate b d := by simpa [separate] using h
      exact ⟨by rw [e.1,(ih e.2).1],(ih e.2).2⟩

set_option maxHeartbeats 4000000 in
lemma card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n : ℕ} (h : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X+2)^(n + Fintype.card I) := by
  let g (l : List I) (y : Y) := l.flatMap fun i => (f y i).map some ++ [none]
  have read (l : List I) (a b : Y) (e : g l a = g l b) : ∀ i ∈ l, f a i = f b i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have m := decode_separator (a:=f a i) (b:=f b i) (c:=g l a) (d:=g l b)
        (by simpa [g,separate] using e)
      simpa using And.intro m.1 (ih m.2)
  have inj : Injective (g Finset.univ.toList) := fun a b e =>
    hf (funext fun i => read _ a b e i (by simp))
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list inj (n:=n + Fintype.card I) fun y => ?_).2
  simpa [g,List.length_flatMap,Finset.sum_add_distrib] using h y

set_option maxHeartbeats 4000000 in
lemma card_soups [Fintype I] {Z : I → Type} [∀ i, Finite (Z i)]
    {m : ℕ} (hm : ∀ i, Nat.card (Z i) ≤ m) {f : Y → ∀ i, Multiset (Z i)}
    (hf : Injective f) {n : ℕ} (h : ∀ y, ∑ i, (f y i).card ≤ n) :
    Nat.card Y ≤ (m+2)^(n + Fintype.card I) := by
  let lab (i : I) := (Finite.equivFin (Z i)).toEmbedding.trans (Fin.castLEEmb (hm i))
  let g y i := ((f y i).map (lab i)).toList
  have inj : Injective g := by
    intro y z e
    refine hf (funext fun i => Multiset.map_injective (lab i).injective ?_)
    simpa [g] using congrArg (fun l : List (Fin m) => (l : Multiset (Fin m))) (congrFun e i)
  simpa using card_lists inj (n:=n) (fun y => by simpa [g] using h y)

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof

structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  key : Row → Key

namespace Soup

instance instP52row_fin : (fun {α : Sort _} (_ : α) => α) (@row_fin) := @row_fin
instance instP52coord_fin : (fun {α : Sort _} (_ : α) => α) (@coord_fin) := @coord_fin
instance instP52coord_ne : (fun {α : Sort _} (_ : α) => α) (@coord_ne) := @coord_ne
instance instP52key_fin : (fun {α : Sort _} (_ : α) => α) (@key_fin) := @key_fin
variable {s : Scale} (A : Soup s)

def exponent (m : Multiset A.Row) := (m.map A.exp).sum
def weights (m : Multiset A.Row) := (m.map A.weight).prod
def charges (m : Multiset A.Row) := (m.map A.charge).sum

structure Valid (x : s.Input) (m : Multiset A.Row) : Prop where
  size : m.card ≤ A.cap
  lo : -(s.D : ℤ) ≤ A.exponent m
  hi : A.exponent m ≤ 0
  charges : ∀ c, A.charges m c + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat

abbrev Config (x : s.Input) := {m // A.Valid x m}
set_option maxHeartbeats 4000000 in
lemma configs (x : s.Input) : Finite (A.Config x) ∧
    Nat.card (A.Config x) ≤ (Nat.card A.Row + 1)^A.cap :=
  Grammar.finite_card_soup Subtype.val_injective (fun m => m.property.size)
instance (x : s.Input) : Finite (A.Config x) := (A.configs x).1

def term (m : Multiset A.Row) := (2 : ℝ) ^ A.exponent m * A.weights m
def val (x : s.Input) : ℝ := ∑ᶠ m : A.Config x, A.term m.val
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : A.Config x, if A.exponent m.val = -(i : ℤ) then A.weights m.val else 0

def SmallB := A.cap ≤ s.N * s.B (peak - 10000 * 10000)

end Soup

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

abbrev Signals (σ : Type) := Set (σ → Bool)
def available {σ : Type} (s : Signals σ) : Signals σ :=
  s ∪ Set.range (fun b _ => b)

variable {σ : Type}

inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k D} {n : ℕ} (arity : n ≤ max 4 w)
      (a : Fin n → σ → Bool) (read : ∀ i, a i ∈ available S) (g : (Fin n → Bool) → Bool)
      (tail : Makes w (insert (fun x => g (a · x)) S) k D) : Makes w S (k+1) D

def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) := Makes w S k {b}
def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) :=
  Bit w S k (fun s => decide (P s))

def coords (I : Type) : Signals (I → Bool) := Set.range fun i u => u i

variable {S D E : Signals σ} {w k l : ℕ}

set_option maxHeartbeats 4000000 in
lemma available_sup (h : S ⊆ available D) : available S ⊆ available D :=
  Set.union_subset h Set.subset_union_right

set_option maxHeartbeats 4000000 in
lemma available_insert (T : Signals σ) (b : σ → Bool) :
    available (insert b T) = insert b (available T) := by
  ext; simp only [available,Set.mem_union,Set.mem_insert_iff,or_assoc]

namespace Makes

set_option maxHeartbeats 4000000 in
lemma weaken (a : Makes w S k D) {j v} {T F : Signals σ}
    (hw : w ≤ v) (hs : S ⊆ available T) (hk : k ≤ j)
    (hd : F ⊆ D ∪ available T) : Makes v T j F := by
  induction a generalizing T j with
  | stop g =>
    exact .stop (hd.trans (Set.union_subset (g.trans (available_sup hs)) (Set.Subset.refl _)))
  | step n b hb f _ ih =>
    cases j with
    | zero => omega
    | succ j =>
      refine step (n.trans (max_le_max le_rfl hw)) b (fun i => available_sup hs (hb i)) f ?_
      apply ih _ (Nat.le_of_succ_le_succ hk)
      · rw [available_insert]
        exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
      rw [available_insert]
      exact Set.insert_subset_insert hs

set_option maxHeartbeats 4000000 in
lemma mono (h : Makes w S k D) (a : k ≤ l) : Makes w S l D :=
  h.weaken le_rfl Set.subset_union_left a Set.subset_union_left

set_option maxHeartbeats 4000000 in
lemma widen (h : Makes w S k D) (a : w ≤ l) : Makes l S k D :=
  h.weaken a Set.subset_union_left le_rfl Set.subset_union_left

set_option maxHeartbeats 4000000 in
lemma more (h : Makes w S k D) (a : S ⊆ E) : Makes w E k D :=
  h.weaken le_rfl (a.trans Set.subset_union_left) le_rfl Set.subset_union_left

set_option maxHeartbeats 4000000 in
lemma sub (h : Makes w S k D) (a : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (a.trans Set.subset_union_left)

set_option maxHeartbeats 4000000 in
lemma keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl (Set.union_subset
    (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

set_option maxHeartbeats 4000000 in
lemma refl : Makes w S k S := .stop Set.subset_union_left

set_option maxHeartbeats 4000000 in
lemma trans (h : Makes w S k D) (b : Makes w D l E) : Makes w S (k+l) E := by
  induction h with
  | stop h => exact b.weaken le_rfl h (Nat.le_add_left ..) Set.subset_union_left
  | step n a g f _ ih => rw [Nat.succ_add]; exact step n a g f (ih b)

set_option maxHeartbeats 4000000 in
lemma union (h : Makes w S k D) (a : Makes w S l E) : Makes w S (k+l) (D ∪ E) :=
  h.keep.trans ((a.more Set.subset_union_left).keep.sub
    (Set.union_subset_union_left _ Set.subset_union_right))

set_option maxHeartbeats 4000000 in
lemma bit (h : Makes w S k D) {b : σ → Bool} (e : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr e)

end Makes

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

namespace Bit
variable {b a : σ → Bool}

set_option maxHeartbeats 4000000 in
lemma mono (h : Bit w S k b) (e : k ≤ l) : Bit w S l b := Makes.mono h e
set_option maxHeartbeats 4000000 in
lemma widen (h : Bit w S k b) (e : w ≤ l) : Bit l S k b := Makes.widen h e
set_option maxHeartbeats 4000000 in
lemma more (h : Bit w S k b) (e : S ⊆ D) : Bit w D k b := Makes.more h e
set_option maxHeartbeats 4000000 in
lemma input (e : b ∈ S) : Bit w S k b := Makes.refl.bit e
set_option maxHeartbeats 4000000 in
lemma coord (i : I) : Bit w (coords I) k (fun u => u i) := input ⟨i,rfl⟩
set_option maxHeartbeats 4000000 in
lemma const (v : Bool) : Bit w S k (fun _ => v) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨v,rfl⟩))

set_option maxHeartbeats 4000000 in
lemma congr (h : Bit w S k b) (e : ∀ x, b x = a x) : Bit w S k a := (funext e : b = a) ▸ h
set_option maxHeartbeats 4000000 in
lemma after (h : Bit w D k b) (u : Makes w S l D) : Bit w S (l+k) b := u.trans h
set_option maxHeartbeats 4000000 in
lemma test (h : Bit w S k b) : Test w S k (fun x => b x = true) :=
  h.congr (fun x => by simp)
end Bit

namespace Test
variable {P Q : σ → Prop}

set_option maxHeartbeats 4000000 in
lemma mono (h : Test w S k P) (e : k ≤ l) : Test w S l P := Bit.mono h e
set_option maxHeartbeats 4000000 in
lemma widen (h : Test w S k P) (e : w ≤ l) : Test l S k P := Bit.widen h e
set_option maxHeartbeats 4000000 in
lemma more (h : Test w S k P) (e : S ⊆ D) : Test w D k P := Bit.more h e
set_option maxHeartbeats 4000000 in
lemma const (P : Prop) : Test w S k (fun _ => P) := Bit.const _
set_option maxHeartbeats 4000000 in
lemma congr (h : Test w S k P) (e : ∀ x, P x ↔ Q x) : Test w S k Q :=
  (funext (fun x => propext (e x)) : P = Q) ▸ h
set_option maxHeartbeats 4000000 in
lemma after (h : Test w D k P) (u : Makes w S l D) : Test w S (l+k) P := Bit.after h u
set_option maxHeartbeats 4000000 in
lemma bit (h : Test w S k P) [DecidablePred P] : Bit w S k (fun x => decide (P x)) :=
  Bit.congr h fun _ => decide_eq_decide.mpr Iff.rfl
end Test

set_option maxHeartbeats 4000000 in
lemma test_bit_iff {b : σ → Bool} : Test w S k (fun s => b s = true) ↔ Bit w S k b :=
  ⟨fun h => h.bit.congr (by simp),Bit.test⟩

set_option maxHeartbeats 4000000 in
lemma Makes.iUnion [Finite I] {f : I → Signals σ} (h : ∀ i, Makes w S k (f i)) :
    Makes w S (Nat.card I*k) (⋃ i, f i) := by
  let _ := Fintype.ofFinite I
  have g (t : Finset I) : Makes w S (t.card*k) (⋃ i ∈ t, f i) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
      exact .stop (Set.empty_subset _)
    | @insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using g Finset.univ

set_option maxHeartbeats 4000000 in
lemma Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I*k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Makes.gateFin (h : Makes w S k D) {n} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))

namespace Bit
variable {a b c : σ → Bool}

set_option maxHeartbeats 4000000 in
lemma map (h : Bit w S k a) (f : Bool → Bool) : Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))

set_option maxHeartbeats 4000000 in
lemma map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a,b] (by simp [Fin.forall_fin_two])
    (fun x => f (x 0) (x 1))

set_option maxHeartbeats 4000000 in
lemma map₃ (h : Bit w S k a) (g : Bit w S l b) (r : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) : Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union r).gateFin (n:=3) (by omega) ![a,b,c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))

set_option maxHeartbeats 4000000 in
lemma not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _
set_option maxHeartbeats 4000000 in
lemma and (h : Bit w S k a) (g : Bit w S l b) : Bit w S (k+l+1) (fun s => a s && b s) :=
  h.map₂ g _
set_option maxHeartbeats 4000000 in
lemma or (h : Bit w S k a) (g : Bit w S l b) : Bit w S (k+l+1) (fun s => a s || b s) :=
  h.map₂ g _
set_option maxHeartbeats 4000000 in
lemma eq (h : Bit w S k a) (g : Bit w S l b) : Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)

set_option maxHeartbeats 4000000 in
lemma ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : Bit w S l a) (u : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g u (fun t x y => if t then x else y)).congr (by simp)

end Bit

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℤ) :=
  ∀ i, Bit w S k (fun s => (x s).testBit i)

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i.val)
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) := Makes w S k (lowBits n x)

namespace Low

set_option maxHeartbeats 4000000 in
lemma mono (h : Low w S k n x) (e : k ≤ l) : Low w S l n x := Makes.mono h e
set_option maxHeartbeats 4000000 in
lemma after (h : Low w D k n x) (a : Makes w S l D) : Low w S (l+k) n x := a.trans h
set_option maxHeartbeats 4000000 in
lemma congr (h : Low w S k n x) (e : ∀ s, x s = y s) : Low w S k n y := (funext e : x = y) ▸ h
set_option maxHeartbeats 4000000 in
lemma empty : Low w S k 0 x := Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)
set_option maxHeartbeats 4000000 in
lemma input (a : lowBits n x ⊆ S) : Low w S k n x := Makes.refl.sub a
set_option maxHeartbeats 4000000 in
lemma const (a : ℤ) : Low w S k n (fun _ => a) := by
  apply Makes.stop
  rintro _ ⟨i,rfl⟩
  exact .inr ⟨a.testBit i,rfl⟩

set_option maxHeartbeats 4000000 in
lemma cut (h : Low w S k n x) (e : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE e,rfl⟩)
set_option maxHeartbeats 4000000 in
lemma bit (h : Low w S k n x) {i} (e : i < n) :
    Bit w S k (fun s => (x s).testBit i) := Makes.bit h ⟨⟨i,e⟩,rfl⟩
set_option maxHeartbeats 4000000 in
lemma assemble (a : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low,lowBits] using Makes.range (fun i : Fin n => a i i.isLt)

set_option maxHeartbeats 4000000 in
lemma bodd (h : Low w S k (n+1) x) : Bit w S k (fun s => (x s).bodd) := by
  apply (h.bit (Nat.zero_lt_succ _)).congr
  intro s
  simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2
set_option maxHeartbeats 4000000 in
lemma div2 (h : Low w S k (n+1) x) : Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  refine ⟨i.succ,funext fun s => ?_⟩
  simpa only [Fin.val_succ,Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2
set_option maxHeartbeats 4000000 in
lemma prepend {a : σ → Bool} (h : Bit w S l a) (g : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply (Makes.union h g).sub
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero => exact .inl (Set.mem_singleton_iff.mpr (funext fun s => Int.testBit_bit_zero ..))
  | succ j => exact .inr ⟨j, funext fun s => (Int.testBit_bit_succ ..).symm⟩

end Low

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

namespace Low

private def sumBit (a b c : Bool) := xor a (xor b c)
private def nextBit (a b c : Bool) := (a && b) || (b && c) || (a && c)

set_option maxHeartbeats 4000000 in
private lemma full_adder (r t : ℤ) (c : Bool) :
    Int.bit (sumBit r.bodd t.bodd c)
      (r.div2 + t.div2 + (nextBit r.bodd t.bodd c).toNat) = r + t + c.toNat := by
  have hr := Int.bodd_add_div2 r
  have ht := Int.bodd_add_div2 t
  cases er : r.bodd <;> cases et : t.bodd <;> cases c <;>
    simp [Int.bit_val, sumBit, nextBit, er, et] at * <;> omega

set_option maxHeartbeats 4000000 in
lemma add_carry {a : σ → Bool} (h : Low w S k n x) (g : Low w S l n y) (b : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have p : Low w T 0 (n+1) x := input (Set.subset_union_left.trans Set.subset_union_left)
    have q : Low w T 0 (n+1) y := input (Set.subset_union_right.trans Set.subset_union_left)
    have r : Bit w T 0 a := .input (.inr rfl)
    have head := p.bodd.map₃ q.bodd r sumBit
    have tail := ih p.div2 q.div2 (p.bodd.map₃ q.bodd r nextBit)
    have joined := (prepend head tail).after ((Makes.union h g).union b)
    exact (joined.congr (fun s => full_adder ..)).mono (by omega)

set_option maxHeartbeats 4000000 in
lemma add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)
set_option maxHeartbeats 4000000 in
lemma complement (h : Low w S k n x) : Low w S (k+n) n (fun s => (x s).lnot) := by
  have p : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  refine (assemble (k:=1) (fun i hi => ?_)).mono (by simp)
  exact (p.bit hi).not.congr (fun _ => (Int.testBit_lnot ..).symm)
set_option maxHeartbeats 4000000 in
lemma sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) := by
  refine ((h.add_carry g.complement (.const (k:=0) true)).congr ?_).mono (by omega)
  intro s
  cases y s <;> simp [Int.lnot] <;> omega

end Low

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

namespace Low
set_option maxHeartbeats 4000000 in
lemma mask {a : σ → Bool} (h : Low w S k n x) (b : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have p : Low w T 0 n x := input Set.subset_union_left
  have q : Bit w T 0 a := .input (.inr rfl)
  apply after _ (Makes.union h b)
  refine (assemble (k:=1) (fun i hi => ?_)).mono (by simp)
  exact (q.map₂ (p.bit hi) (fun t v => if t then v else (0 : ℤ).testBit i)).congr
    (by intro s; cases a s <;> simp)

set_option maxHeartbeats 4000000 in
private lemma shift_add (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u*v := by
  have eq := Int.bodd_add_div2 v
  cases e : v.bodd <;> simp [e, Int.bit_val] at eq ⊢ <;> linear_combination u * eq

set_option maxHeartbeats 4000000 in
lemma mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have p : Low w T 0 (n+1) x := input Set.subset_union_left
    have q : Low w T 0 (n+1) y := input Set.subset_union_right
    have shifted := prepend (.const (k:=0) false) (ih (p.cut (Nat.le_succ n)) q.div2)
    have addRow := shifted.add (p.mask q.bodd)
    apply after _ (Makes.union h g)
    exact (addRow.congr (fun _ => shift_add ..)).mono (by nlinarith)

end Low

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

set_option maxHeartbeats 4000000 in
lemma testBit_hi {z : ℤ} {i} (hz : z.natAbs ≤ 2^n) (hi : n < i) :
    z.testBit i = decide (z < 0) := by
  have b := hz.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases z with
  | ofNat a =>
    rw [decide_eq_false (not_lt.mpr (show 0 ≤ Int.ofNat a from Int.natCast_nonneg a))]
    exact Nat.testBit_lt_two_pow (show a < 2^i from b)
  | negSucc a =>
    have q : a < 2^i := by omega
    simp [Int.testBit,Nat.testBit_lt_two_pow q]

namespace Digits
set_option maxHeartbeats 4000000 in
lemma mono (h : Digits w S k x) (e : k ≤ l) : Digits w S l x := fun i => (h i).mono e
set_option maxHeartbeats 4000000 in
lemma widen (h : Digits w S k x) (e : w ≤ l) : Digits l S k x := fun i => (h i).widen e
set_option maxHeartbeats 4000000 in
lemma more (h : Digits w S k x) (e : S ⊆ D) : Digits w D k x := fun i => (h i).more e
set_option maxHeartbeats 4000000 in
lemma const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _
set_option maxHeartbeats 4000000 in
lemma congr (h : Digits w S k x) (e : ∀ s, x s = y s) : Digits w S k y := (funext e : x = y) ▸ h
set_option maxHeartbeats 4000000 in
lemma after (h : Digits w D k x) (a : Makes w S l D) : Digits w S (l+k) x :=
  fun i => (h i).after a
set_option maxHeartbeats 4000000 in
lemma low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x := .assemble fun i _ => h i

set_option maxHeartbeats 4000000 in
lemma of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (b : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  exact (h (n+1) (by omega)).congr fun s => by
    rw [testBit_hi (b s) (by omega),testBit_hi (b s) (by omega)]

set_option maxHeartbeats 4000000 in
lemma of_low (h : Low w S k (n+2) x) (b : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x :=
  of_small (fun _ => h.bit) b
set_option maxHeartbeats 4000000 in
lemma sign_test (h : Digits w S k x) (n : ℕ) (b : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) := by
  refine (h (n+1)).test.congr fun s => ?_
  simp [testBit_hi (b s) (Nat.lt_succ_self n)]
set_option maxHeartbeats 4000000 in
lemma ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : Digits w S l x) (u : Digits w S m y) :
    Digits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun i => (Bit.ite h (g i) (u i)).congr (by intro s; by_cases hs : P s <;> simp [hs])

end Digits

end SumProductProof

end
end
