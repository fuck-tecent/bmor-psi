import Conjectures.Erdos.P943.Part034

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part057PatchFinish.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchInitial
section

/-!
# Initial polygon

A patch gives a polygon, with strands imposing edge matches and
leg signals. Vertex sites may overlap terminal sites; this only helps
locality. We use s ≤ 4K and a polygon of 4K sites.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {N w : ℕ} {X : Space}

def hit (i : ℕ) (p : ℕ) : ℕ := if i = p then 1 else 0

theorem Web.link (W : Web N X)
    {i j : ℕ} (hi : i < N) (hj : j < N)
    {a b : X.el → Msg w} (ha : Local i a) (hb : Local j b) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ send (a z) = send (b z)) ∧
      (∀ p, V.cost (inc p) = W.cost (inc p) + (w+w) * (hit p i + hit p j)) := by
  simp only [send_inj.eq_iff]
  rcases le_total i j with h|h
  · obtain ⟨V,ok,cost⟩ := W.add (e := ⟨i,j,h,hj⟩)
      ⟨_,_,_,ha.post (pack ..),hb.post (pack ..)⟩
    refine ⟨V,?_,fun _ => cost _⟩
    simpa [Strand.Ok] using ok
  · obtain ⟨V,ok,cost⟩ := W.add (e := ⟨j,i,h,hi⟩)
      ⟨_,_,_,hb.post (pack ..),ha.post (pack ..)⟩
    refine ⟨V,fun z => ?_,fun p => ?_⟩
    · rw [eq_comm]
      simpa [Strand.Ok] using ok z
    · rw [add_comm (hit p i)]
      exact cost _

variable {I : Type}

theorem few_hits {f : I → Dart ℕ} (hf : Function.Injective f)
    (s : Finset I) (p : ℕ) :
    ∑ i ∈ s, hit p (f i).1 ≤ 4 := by
  let t := s.filter (fun i => p = (f i).1)
  have inj : Function.Injective (fun i : t => (f i).2) := fun i j e =>
    Subtype.ext <| hf <| Prod.ext
      (((Finset.mem_filter.mp i.property).2).symm.trans (Finset.mem_filter.mp j.property).2) e
  rw [show ∑ i ∈ s, hit p (f i).1 = ∑ _i ∈ t, (1:ℕ) from
    (Finset.sum_filter (fun i => p = (f i).1) (fun _ => (1:ℕ))).symm]
  simpa [Port] using Fintype.card_le_of_injective _ inj

theorem Web.links (W : Web N X) (s : Finset I)
    (f g : I → Dart ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfN : ∀ i, (f i).1 < N) (hgN : ∀ i, (g i).1 < N)
    {a b : I → X.el → Msg w} (ha : ∀ i, Local (f i).1 (a i)) (hb : ∀ i, Local (g i).1 (b i)) :
    ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) ≤ W.cost (inc p) + 16*w) := by
  classical
  suffices ∃ V : Web N X,
      (∀ z, V.Ok z ↔ W.Ok z ∧ ∀ i ∈ s, send (a i z) = send (b i z)) ∧
      (∀ p, V.cost (inc p) =
        W.cost (inc p) + (w+w) * ∑ i ∈ s, (hit p (f i).1 + hit p (g i).1)) by
    obtain ⟨V,ok,cost⟩ := this
    refine ⟨V,ok,fun p => ?_⟩
    rw [cost,Finset.sum_add_distrib, show 16*w = (w+w)*(4+4) by omega]
    exact add_le_add le_rfl (Nat.mul_le_mul_left _
      (add_le_add (few_hits hf s p) (few_hits hg s p)))
  induction s using Finset.induction_on with
  | empty => exact ⟨W, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,ok,cost⟩ := ih
    obtain ⟨V',ok',cost'⟩ := V.link (hfN i) (hgN i) (ha i) (hb i)
    refine ⟨V',fun z => ?_,fun p => ?_⟩
    · rw [ok',ok,Finset.forall_mem_insert,and_assoc]
      exact and_congr_right (fun _ => and_comm)
    · rw [cost',cost,Finset.sum_insert hi]
      conv => rhs; rw [mul_add]
      omega

variable {V : Type} [Finite V] {s K : ℕ}

theorem leg_bound (hK : Nat.card V ≤ K)
    {leg : Fin s → Dart V} (hinj : Function.Injective leg) : s ≤ 4*K := by
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
  omega

theorem initial (hK : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (leg : Fin s → Dart V) (hinj : Function.Injective leg) :
    ∃ P : Polygon (4*K) w s, P.Small K ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  let pos (v) := ((Fintype.equivFin V) v).val
  have posN (v) : pos v < 4*K :=
    ((Fintype.equivFin V v).isLt).trans_le (by rw [Fintype.card_eq_nat_card]; omega)
  let place := onDart pos
  have place_inj : Function.Injective place :=
    fun _ _ e => Prod.ext
      ((Fintype.equivFin V).injective (Fin.ext (congrArg Prod.fst e))) (congrArg (fun d : Dart ℕ => d.2) e)
  let Ω := Space.family pos (fun v => (r v).state)
  let Y := Joint w s Ω
  have local_state (v) : Local (pos v) (fun z : Y.el => z.2 v) := fun _ _ _ => rfl
  let msg (d : Dart V) (z : Y.el) : Msg w :=
    (⟨_, (hr d.1).fst (z.2 d.1) d.2⟩, ⟨_, (hr d.1).snd (z.2 d.1) d.2⟩)
  have hm (d) : Local (pos d.1) (msg d) :=
    (local_state d.1).post (fun u =>
      ((⟨_, (hr d.1).fst u d.2⟩, ⟨_, (hr d.1).snd u d.2⟩) : Msg w))
  have ht (i : Fin s) : Local i.val (fun z : Y.el => z.1 i) := fun _ _ _ => rfl
  obtain ⟨W₀,ok₀,cost₀⟩ := Web.zero (N := 4*K) (X := Y)
  obtain ⟨W₁,ok₁,cost₁⟩ := W₀.links (Finset.univ.filter (fun d => d ∉ Set.range leg))
    (place ∘ G.flip) place (place_inj.comp G.involutive.injective) place_inj
    (fun _ => posN _) (fun _ => posN _)
    (a := fun d => msg (G.flip d)) (b := fun d z => (msg d z).swap)
    (fun _ => hm _) (fun _ => (hm _).post Prod.swap)
  obtain ⟨W,ok,cost⟩ := W₁.links Finset.univ (place ∘ leg) (fun i => (i.val,0))
    (place_inj.comp hinj) (fun _ _ e => Fin.ext (congrArg Prod.fst e))
    (fun _ => posN _) (fun i => i.isLt.trans_le (leg_bound hK hinj))
    (a := fun i => msg (leg i)) (fun _ => hm _) ht
  have matched (x : Bdy w s) (y : Ω.el) :
      W.Ok (x,y) ↔ G.Matched leg (encode x) (LocalRule.messages r y) := by
    let z : Y.el := (x,y)
    change W.Ok z ↔ _
    rw [ok z, ok₁ z]
    simp only [ok₀ z, true_and, Finset.mem_filter, Finset.mem_univ, forall_const]
    exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.flip,h.leg⟩⟩
  let g (z : Y.el) := ∏ v, (r v).wt (z.2 v)
  have sep : Separable g := by
    intro S z u
    unfold g
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((local_state v).post (r v).wt).separable S z u
  let P : Polygon (4*K) w s := ⟨Ω, W, g, sep⟩
  refine ⟨P, ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    refine (LocalRule.card_states hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [mul_comm K]
    exact Nat.mul_le_mul_left _ hK
  · intro z
    exact (LocalRule.abs_prod_wt hr z.2).trans (one_le_pow₀ (by decide))
  · intro i
    have := cost₁ i
    rw [cost₀] at this
    exact (cost i).trans (by omega)
  · change (∑ y : Ω.el, if W.Ok (x,y) then g (x,y) else 0) = _
    simp only [matched]
    exact (G.partition_eq ..).symm

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchUncross
section

/-!
# Uncrossing polygons

Given a polygon that fails fat-noncrossing, we extract the two
fat strands. They are on the diagonals of a square of sites.
Then, for each term of a crossing replacement, we can install
the new strands along sides of the square and update the states
and weight kernel. This gives a new polygon of strictly lower
energy. Load does not increase at any site, though weight and
state bounds might deteriorate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

/-  Four sites in increasing order. -/
structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

variable {N w s k : ℕ}

namespace Quad
variable (q : Quad N)

def e13 : Edge N :=
  ⟨q.a, q.c, (q.ab.trans q.bc).le, q.cd.trans q.bound⟩
def e24 : Edge N :=
  ⟨q.b, q.d, (q.bc.trans q.cd).le, q.bound⟩

def e12 : Edge N :=
  ⟨q.a, q.b, q.ab.le, q.bc.trans (q.cd.trans q.bound)⟩
def e34 : Edge N :=
  ⟨q.c, q.d, q.cd.le, q.bound⟩
def e23 : Edge N :=
  ⟨q.b, q.c, q.bc.le, q.cd.trans q.bound⟩
def e14 : Edge N :=
  ⟨q.a, q.d, (q.ab.trans (q.bc.trans q.cd)).le, q.bound⟩

def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
def vert (f : Edge N → ℕ) := f q.e23 + f q.e14

lemma horiz_inc (i : ℕ) : q.horiz (inc i) = q.cross (inc i) := by
  let f (p) : ℕ := if i = p then 1 else 0
  change f q.a + f q.b + (f q.c + f q.d) = f q.a + f q.c + (f q.b + f q.d)
  exact add_add_add_comm ..

lemma vert_inc (i : ℕ) : q.vert (inc i) = q.cross (inc i) := by
  let f (p) : ℕ := if i = p then 1 else 0
  change f q.b + f q.c + (f q.a + f q.d) = f q.a + f q.c + (f q.b + f q.d)
  omega

private lemma potential_cast (e : Edge N) :
    (potential e : ℤ) = (e.tgt - (e.src:ℤ)) * (N - (e.tgt - (e.src:ℤ))) := by
  rw [potential, Nat.cast_mul, Nat.cast_sub ((Nat.sub_le ..).trans e.lt.le),
    Nat.cast_sub e.le]

/-  Strict uncrossing inequalities. -/
lemma horiz_potential : q.horiz potential < q.cross potential := by
  rw [← Int.ofNat_lt]
  simp only [horiz, cross, Nat.cast_add, potential_cast, e12, e34, e13, e24]
  have h₁ : 0 < (q.c:ℤ) - q.b := by have := q.bc; omega
  have h₂ : 0 < (N:ℤ) - (q.d - (q.a:ℤ)) := by have := q.bound; omega
  linarith only [mul_pos h₁ h₂]

lemma vert_potential : q.vert potential < q.cross potential := by
  rw [← Int.ofNat_lt]
  simp only [vert, cross, Nat.cast_add, potential_cast, e23, e14, e13, e24]
  have h₁ : 0 < (q.b:ℤ) - q.a := by have := q.ab; omega
  have h₂ : 0 < (q.d:ℤ) - q.c := by have := q.cd; omega
  linarith only [mul_pos h₁ h₂]

lemma drop {u v : ℕ} (h : u+v ≤ k) :
    (u*q.horiz potential + v*q.vert potential) + k ≤ k*q.cross potential := by
  have hh := q.horiz_potential
  have hv := q.vert_potential
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_mul, add_mul]
  have hm (n x : ℕ) (hx : x < q.cross potential) :
      n*x + n ≤ n*q.cross potential := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hx
  have := hm u _ hh
  have := hm v _ hv
  have := hm r 0 (by omega)
  omega

end Quad

namespace Polygon

variable {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok (z) : P.web.Ok z ↔ core.Ok z ∧ a z = c z ∧ b z = d z
  cost (f) : P.web.cost f = core.cost f + k * q.cross f

theorem spot (h : ¬ Noncrossing (P.web.Fat k)) : Nonempty (P.Spot k) := by
  unfold Noncrossing at h
  push Not at h
  obtain ⟨_,_,_,_,ab,bc,cd,⟨e,rfl,rfl,he⟩,⟨p,rfl,rfl,hp⟩,_⟩ := h
  obtain ⟨a,c,W,la,lc,dW,okW,costW⟩ := P.web.split he
  have hwp : k ≤ W.d p := by
    rw [dW p (fun e => ab.ne (congrArg _ e.symm))]
    exact hp
  obtain ⟨b,d,V,lb,ld,_,okV,costV⟩ := W.split hwp
  refine ⟨⟨⟨_,_,_,_,ab,bc,cd,p.lt⟩, a,b,c,d,la,lb,lc,ld,V,fun z => ?_,fun f => ?_⟩⟩
  · rw [okW,okV,and_assoc,@and_comm (b z = d z)]
  · rw [costW,costV,Quad.cross]
    change _ = _ + k * (f e + f p)
    rw [mul_add]
    omega

namespace Spot
variable (spt : P.Spot k)

include spt in
theorem floor : k ≤ P.energy := by
  -- spt is a parameter
  rw [energy, spt.cost]
  exact (Nat.le_mul_of_pos_right _ ((Nat.zero_le _).trans_lt spt.q.horiz_potential)).trans (Nat.le_add_left ..)

open Classical in
def kernel (z : P.All.el) : ℤ := if spt.core.Ok z then P.g z else 0

def test (z : P.All.el) : ℤ :=
  if spt.a z = spt.c z ∧ spt.b z = spt.d z then 1 else 0

theorem eval_test (x : Bdy w s) :
    P.eval x = ∑ y : P.Ω.el, spt.kernel (x,y) * spt.test (x,y) := by
  classical
  unfold eval
  apply Finset.sum_congr rfl
  intro y _
  simp only [kernel, test, mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr ((spt.ok (x,y)).trans and_comm) rfl rfl

def resolved (t : Term k) (z : P.All.el) : ℤ :=
  t.contract (spt.a z) (spt.b z) (spt.c z) (spt.d z)

/-! Auxiliary endpoint states, in square order. -/

variable (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t

def aux : Space :=
  (Space.atom (Color t) spt.q.a).prod
    ((Space.atom (Color t) spt.q.b).prod
      ((Space.atom (Color t) spt.q.c).prod (Space.atom (Color t) spt.q.d)))

/-  Constraints on new strands. -/
def linked (r : Tuple t) : Prop :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) : ℤ :=
  t.t₁ (spt.a z) r.1.1 r.1.2 *
  t.t₂ (spt.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (spt.c z) r.2.2.1.1 r.2.2.1.2 *
  t.t₄ (spt.d z) r.2.2.2.1 r.2.2.2.2

open Classical in
theorem contract (z : P.All.el) :
    spt.resolved t z = ∑ r, if linked t r then spt.weight t z r else 0 := by
  let f : Label t.u × Label t.u × Label t.v × Label t.v → Tuple t
    | (i,j,a,b) => ((i,b),(i,a),(j,a),(j,b))
  let g (r : Tuple t) := (r.1.1, r.2.2.1.1, r.2.1.2, r.1.2)
  have hf : Function.LeftInverse g f := fun ⟨_,_,_,_⟩ => rfl
  calc
    _ = ∑ x, spt.weight t z (f x) := by
      rw [resolved,Term.contract]
      simp only [Fintype.sum_prod_type, f, weight]
    _ = _ := by
      refine Fintype.sum_of_injective f hf.injective _ _ (fun r hr => ite_eq_right ?_) ?_
      · rintro ⟨e₁,e₂,e₃,e₄⟩
        exact hr ⟨g r, Prod.ext rfl (Prod.ext (Prod.ext e₁ rfl)
          (Prod.ext (Prod.ext rfl e₃) (Prod.ext e₂ e₄)))⟩
      · rintro ⟨_,_,_,_⟩
        exact (ite_eq_left ⟨rfl,rfl,rfl,rfl⟩).symm

theorem aux_card : Fintype.card (spt.aux t).el ≤ 2^(4*k) := by
  change Fintype.card (Tuple t) ≤ _
  simp only [Tuple, Color, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := t.width; omega)

theorem weight_bound {B : ℕ} (ht : t.Small B) (z : P.All.el) (r : Tuple t) :
    |spt.weight t z r| ≤ 2^(4*(B*k)) := by
  rcases ht with ⟨-,h₁,h₂,h₃,h₄⟩
  unfold weight
  rw [abs_mul,abs_mul,abs_mul]
  rw [show 4*(B*k) = (B*k)+(B*k)+(B*k)+(B*k) by omega, pow_add,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul (mul_le_mul (h₁ ..) (h₂ ..) (abs_nonneg _) (by positivity))
    (h₃ ..) (abs_nonneg _) (by positivity)) (h₄ ..) (abs_nonneg _) (by positivity)

/-! ## The new polygon -/

abbrev AuxΩ := P.Ω.prod (spt.aux t)
abbrev New := Joint w s (spt.AuxΩ t)

def fst (z : (spt.New t).el) : P.All.el := (z.1,z.2.1)
def snd (z : (spt.New t).el) : Tuple t := z.2.2

theorem proj : Preserves (spt.fst t) := fun _ _ _ => rfl

theorem aux_local :
    Local spt.q.a (fun z => (spt.snd t z).1) ∧
    Local spt.q.b (fun z => (spt.snd t z).2.1) ∧
    Local spt.q.c (fun z => (spt.snd t z).2.2.1) ∧
    Local spt.q.d (fun z => (spt.snd t z).2.2.2) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def newKernel (z : (spt.New t).el) : ℤ :=
  P.g (spt.fst t z) * spt.weight t (spt.fst t z) (spt.snd t z)

theorem sep : Separable (spt.newKernel t) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  have p := spt.proj t
  have a := (((spt.la.pull p).pair ha).post (fun r => t.t₁ r.1 r.2.1 r.2.2)).separable
  have b := (((spt.lb.pull p).pair hb).post (fun r => t.t₂ r.1 r.2.1 r.2.2)).separable
  have c := (((spt.lc.pull p).pair hc).post (fun r => t.t₃ r.1 r.2.1 r.2.2)).separable
  have d := (((spt.ld.pull p).pair hd).post (fun r => t.t₄ r.1 r.2.1 r.2.2)).separable
  exact (P.sep.pull p).mul (((a.mul b).mul c).mul d)

theorem new_web :
    ∃ W : Web N (spt.New t),
      (∀ z, W.Ok z ↔ spt.core.Ok (spt.fst t z) ∧ linked t (spt.snd t z)) ∧
      (∀ f, W.cost f =
        spt.core.cost f + (t.u * spt.q.horiz f + t.v * spt.q.vert f)) := by
  obtain ⟨ha,hb,hc,hd⟩ := spt.aux_local t
  obtain ⟨W₁,ok₁,c₁⟩ := (spt.core.pull (spt.proj t)).add (e := spt.q.e12)
    ⟨t.u, _, _, ha.post Prod.fst, hb.post Prod.fst⟩
  obtain ⟨W₂,ok₂,c₂⟩ := W₁.add (e := spt.q.e34)
    ⟨t.u, _, _, hc.post Prod.fst, hd.post Prod.fst⟩
  obtain ⟨W₃,ok₃,c₃⟩ := W₂.add (e := spt.q.e23)
    ⟨t.v, _, _, hb.post Prod.snd, hc.post Prod.snd⟩
  obtain ⟨W₄,ok₄,c₄⟩ := W₃.add (e := spt.q.e14)
    ⟨t.v, _, _, ha.post Prod.snd, hd.post Prod.snd⟩
  refine ⟨W₄, fun z => ?_, fun f => ?_⟩
  · simp only [ok₄,ok₃,ok₂,ok₁,Web.ok_pull,and_assoc]
    rfl
  · simp only [c₄,c₃,c₂,c₁,Web.cost_pull,Quad.horiz,Quad.vert,mul_add,add_assoc]

/-  Polygon after installing one term of the crossing resolution. -/
theorem child {C B : ℕ} (hk : k ≤ w) (hP : P.Small C) (ht : t.Small B) :
    ∃ Q : Polygon N w s,
      Q.Small (C + 4*B + 4) ∧ Q.energy + k ≤ P.energy ∧
      ∀ x, Q.eval x =
        ∑ y : P.Ω.el, spt.kernel (x,y) * spt.resolved t (x,y) := by
  classical
  obtain ⟨W,ok,cost⟩ := spt.new_web t
  let Q : Polygon N w s := ⟨_, W, _, spt.sep t⟩
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_, fun x => ?_⟩
  · change Fintype.card (P.Ω.el × (spt.aux t).el) ≤ _
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hP.card (spt.aux_card t)).trans ?_
    rw [← pow_add, add_mul, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro z
    change |spt.newKernel t z| ≤ _
    rw [newKernel, abs_mul]
    refine (mul_le_mul (hP.weight _) (spt.weight_bound t ht ..)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, add_mul, add_mul, mul_assoc]
    have := Nat.mul_le_mul_left B hk
    exact pow_le_pow_right₀ (by decide) (by omega)
  · intro i
    change W.cost _ ≤ _
    refine le_trans ?_ (hP.load i)
    rw [cost, spt.cost, Quad.horiz_inc, Quad.vert_inc, ← add_mul]
    exact add_le_add le_rfl (Nat.mul_le_mul_right _ t.width)
  · change W.cost _ + k ≤ P.web.cost _
    rw [cost, spt.cost, add_assoc]
    exact add_le_add le_rfl (spt.q.drop t.width)
  · change (∑ p : P.Ω.el × Tuple t,
      if W.Ok (x,p) then P.g (x,p.1) * spt.weight t (x,p.1) p.2 else 0) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    erw [spt.contract t (x,y), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [kernel, ite_mul, zero_mul]
    simp only [mul_ite, mul_zero, ← ite_and]
    exact if_congr (ok (x,y,r)) rfl rfl

end Spot
end Polygon

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten
section

/-!
# Straightening

Induct on energy / strand chunk size. Each uncrossing step
calls the crossing rule at a prescribed precision, then applies the
induction at higher precision chosen to absorb both term count and
height. This yields the pre-clipping approximation by narrow pieces,
without exponent bounds.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
def Above (k : ℤ) (x : ℝ) := ∃ z : ℤ, x = (2:ℝ)^k * z

section
variable {k l : ℤ} {x y : ℝ}

theorem Below.mono (h : Below k x) (e : k ≤ l) : Below l x :=
  le_trans h (zpow_le_zpow_right₀ (by norm_num) e)

theorem Below.zero (k) : Below k 0 := by unfold Below; rw [abs_zero]; exact zpow_nonneg (by norm_num) _
theorem Below.pow (k) : Below k ((2:ℝ)^k) :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le

theorem Below.int {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below, zpow_natCast]
  exact_mod_cast h

theorem Below.neg (h : Below k x) : Below k (-x) := by rwa [Below,abs_neg]

theorem Below.add (h : Below k x) (j : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add h j)

theorem Below.sub (h : Below k x) (j : Below k y) : Below (k+1) (x-y) := h.add j.neg

theorem Below.mul (h : Below k x) (j : Below l y) : Below (k+l) (x*y) := by
  rw [Below, abs_mul, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]
  exact mul_le_mul h j (abs_nonneg _) (zpow_nonneg (by norm_num) _)

theorem Below.sum {I : Type} [Fintype I] {f : I → ℝ}
    (h : ∀ i, Below k (f i)) {n : ℕ} (hc : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast]
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℝ)^k) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)

theorem Above.zero (k) : Above k 0 := ⟨0, by simp⟩
theorem Above.pow (k) : Above k ((2:ℝ)^k) := ⟨1, by simp⟩
theorem Above.int (z : ℤ) : Above 0 z := ⟨z, by simp⟩

theorem Above.mono (h : Above k x) (e : l ≤ k) : Above l x := by
  obtain ⟨z,rfl⟩ := h
  let n := (k-l).toNat
  refine ⟨2^n*z, ?_⟩
  conv => lhs; rw [show k = l + n by omega]
  simp [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]

theorem Above.add (h : Above k x) (j : Above k y) : Above k (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a+b, by rw [Int.cast_add,mul_add]⟩

theorem Above.sub (h : Above k x) (j : Above k y) : Above k (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a-b, by rw [Int.cast_sub,mul_sub]⟩

theorem Above.mul (h : Above k x) (j : Above l y) : Above (k+l) (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a*b, by rw [Int.cast_mul, mul_mul_mul_comm,
    zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]⟩

theorem Above.sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Above k (f i)) :
    Above k (∑ i, f i) := by
  choose z e using h
  exact ⟨∑ i, z i, by simp [e,Finset.mul_sum]⟩

theorem strip (h : Above k x) {n : ℕ} (b : Below (k+n) x) :
    ∃ z : ℤ, |z| ≤ 2^n ∧ x = (2:ℝ)^k * z := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have p : 0 < (2:ℝ)^k := zpow_pos (by norm_num) _
  rw [Below, abs_mul, abs_of_pos p, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num),
    zpow_natCast] at b
  exact_mod_cast le_of_mul_le_mul_left b p

end

def Almost (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above m z ∧ Below (-(m:ℤ)) (x-y-z)

namespace Almost
variable {m n : ℕ} {x y : ℝ}

theorem refl (m x) : Almost m x x :=
  ⟨0, Above.zero _, by rw [sub_self, sub_zero]; exact Below.zero _⟩

theorem mono (h : Almost m x y) (e : n ≤ m) : Almost n x y := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,a.mono (by omega),b.mono (by omega)⟩

theorem trans {z} (h : Almost (m+1) x y) (j : Almost (m+1) y z) :
    Almost m x z := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := j
  refine ⟨u+v,(a.add c).mono (by omega),?_⟩
  rw [show x-z-(u+v) = (x-y-u)+(y-z-v) by ring]
  exact (b.add d).mono (by omega)

theorem scale (h : Almost m x y) {z : ℝ} {k : ℕ}
    (a : Above (-(k:ℤ)) z) (b : Below k z) (e : k+n ≤ m) :
    Almost n (z*x) (z*y) := by
  obtain ⟨u,c,d⟩ := h
  refine ⟨z*u,(a.mul c).mono (by omega),?_⟩
  rw [← mul_sub, ← mul_sub]
  exact (b.mul d).mono (by omega)

theorem sum {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, Almost m (f i) (g i))
    {k : ℕ} (hc : Fintype.card I ≤ 2^k) (e : k+n ≤ m) :
    Almost n (∑ i, f i) (∑ i, g i) := by
  choose z a b using h
  refine ⟨∑ i, z i, (Above.sum a).mono (by omega), ?_⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Below.sum b hc).mono (by omega)

end Almost

open Filter

theorem tendsto_div_const (D : ℕ) (hD : 0 < D) :
    Tendsto (fun w : ℕ => w/D) atTop atTop :=
  tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (n*D)).mono (fun _ h => (Nat.le_div_iff_mul_le hD).mpr h)

theorem eventually_exp (a b D : ℕ) (hD : 0 < D) :
    ∀ᶠ w : ℕ in atTop, a*w+b ≤ 2^(w/D) := by
  let d := D*2
  have hd : 0 < d := Nat.mul_pos hD (by decide)
  filter_upwards [(tendsto_div_const d hd).eventually
    (eventually_ge_atTop (a*d+b))] with w h
  let n := w/d
  change a*d+b ≤ n at h
  have hw : w ≤ d*(n+1) := by
    rw [mul_comm,add_mul,one_mul]
    exact (Nat.lt_div_mul_add hd).le
  calc
    a*w+b ≤ a*(d*(n+1))+b*(n+1) := add_le_add (Nat.mul_le_mul_left _ hw) (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ 2^n * 2^n := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul (h.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have : n = w/D/2 := (Nat.div_div_eq_div_mul ..).symm
      omega

theorem div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) :
    w ≤ (2*D)*(w/D) := by
  rw [mul_assoc,mul_comm D]
  have h : D ≤ w/D*D := Nat.le_mul_of_pos_left _ (Nat.div_pos hw hD)
  have := Nat.lt_div_mul_add (a := w) hD
  omega

namespace Polygon

open Crossing

variable {N w s k C B : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

variable {P : Polygon N w s}

theorem Approx.of_thin {n d : ℕ} (h : Thin P.eval (100*w) (List.ofFn id))
    (hP : P.Small C) (hd : 2*C*w+1 ≤ 2^d) :
    P.Approx n d := by
  obtain ⟨t,ht,_,eq⟩ := h.expand 0 _ hP.eval_bound
  simp only [zpow_zero,one_mul] at eq
  exact ⟨_, inferInstance, t, by simpa, fun i => (ht i).mono (by omega),
    fun x => by rw [← eq]; exact Almost.refl ..⟩

/-  Combining weighted approximations. -/
theorem Approx.combine {n m d d₁ d₂ r cap : ℕ}
    (e : Fin r → ℤ) (he : ∀ i, |e i| ≤ cap)
    (Q : Fin r → Polygon N w s) (ha : ∀ i, (Q i).Approx m d₂)
    (hp : ∀ x, Almost (n+1) (P.eval x)
      (∑ i, (2:ℝ)^(e i) * ((Q i).eval x : ℝ)))
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d) (hm : cap + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose I fin t hc ht ha using ha
  let u (p : Sigma I) : Piece s :=
    { t p.1 p.2 with e := e p.1 + (t p.1 p.2).e }
  refine ⟨_, inferInstance, u, ?_, fun p => ht p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hd
  · apply (hp x).trans
    rw [Fintype.sum_sigma]
    refine Almost.sum (fun i => ?_) (k := d₁) (by simpa) le_rfl
    have eq (j) : (u ⟨i,j⟩).term x = (2:ℝ)^(e i) * (t i j).term x := by
      change (2:ℝ)^(e i + (t i j).e) * ((t i j).eval _ : ℝ) = _
      rw [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]
      rfl
    simp only [eq, ← Finset.mul_sum]
    have hb := abs_le.mp (he i)
    exact (ha i x).scale ((Above.pow _).mono hb.1) ((Below.pow _).mono hb.2) hm

theorem Spot.approx (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {r prec n m d d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*B+4) → Q.energy + k ≤ P.energy → Q.Approx m d₂)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : B*k + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ he eq using fun i => spot.child (t i) hk hP (ht i)
  refine Approx.combine (fun i => (t i).e) (fun i => (ht i).1) Q
    (fun i => ih _ (hQ i) (he i)) ?_ hr hd hm
  intro x
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^(C*w) := by
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int hb) hp

private theorem depth_lemma (cross : CrossingRule) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    obtain ⟨B,hcross⟩ := cross R (D*2) (by omega)
    have hchild := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD] with w hw child ge grows
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx hP hk (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [add_mul,add_mul]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega

theorem straighten (cross : CrossingRule) (N C A : ℕ) :
    ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))
  filter_upwards [depth_lemma cross N J hJ (Nat.le_succ _) (cap*(2*J)+1)
    C A 1 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h s hs hsN P hP he

end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
section

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual allows a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

/-  Scalar clipping lemma. -/
theorem clip {I : Type} [Fintype I]
    (x : ℤ) (e : I → ℤ) (f : I → ℝ) {b w : ℕ}
    (hx : |x| ≤ 2^b) (ha : ∀ i, Above (e i) (f i)) (hb : ∀ i, Below (e i+b) (f i))
    (hc : Fintype.card I ≤ 2^w)
    (l h m : ℕ) (hm : b+w+2 ≤ m)
    (approx : Almost (l+h) x (∑ i, f i)) :
    ∃ y z : ℤ, |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x : ℝ) =
        (∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i) +
        ((2:ℝ)^(-(l:ℤ)) * y + (2:ℝ)^(h:ℤ) * z) := by
  let mid := ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i
  let low (i) := if e i < -(l:ℤ) then f i else 0
  let high (i) := if (h:ℤ) < e i then f i else 0
  have sum_eq : ∑ i, f i = mid + (∑ i, low i) + ∑ i, high i := by
    have eq : mid = ∑ i, if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0 :=
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
        (fun i hi => ite_eq_right (fun z => hi ⟨⟨_,z⟩,rfl⟩))
        (fun i => (ite_eq_left i.property).symm)
    rw [eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold low high
    split_ifs <;> first | omega | simp
  have ma : Above (-(l:ℤ)) mid := Above.sum (fun i => (ha i).mono i.property.1)
  have mb : Below ((w:ℤ)+((h:ℤ)+b)) mid :=
    Below.sum (fun (i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}) => (hb i).mono (add_le_add i.property.2 le_rfl))
      ((Fintype.card_subtype_le _).trans hc)
  rw [sum_eq] at approx
  obtain ⟨u,ua,ub⟩ := approx
  let hi := u + ∑ i, high i
  let lo := (x:ℝ) - mid - hi
  have hia : Above (h:ℤ) hi := (ua.mono (by omega)).add (Above.sum (fun i => by
    unfold high
    split
    · exact (ha i).mono (by omega)
    · exact Above.zero _))
  have loa : Above (-(l:ℤ)) lo :=
    (((Above.int x).mono (by omega)).sub ma).sub (hia.mono (by omega))
  have lob : Below ((w:ℤ)+(-(l:ℤ)+b)+1) lo := by
    rw [show lo = ((x:ℝ)-(mid + (∑ i, low i) + ∑ i, high i)-u) + ∑ i, low i
        by unfold lo hi; ring]
    refine Below.add (ub.mono (by omega)) (Below.sum (fun i => ?_) hc)
    unfold low
    split
    · exact (hb i).mono (by omega)
    · exact Below.zero _
  have hib : Below ((w:ℤ)+((h:ℤ)+b)+1+1) hi := by
    rw [show hi = ((x:ℝ)-mid)-lo by unfold lo; ring]
    exact (((Below.int hx).mono (by omega)).sub mb).sub (lob.mono (by omega))
  obtain ⟨y,by',ey⟩ := strip (n := m) loa (lob.mono (by omega))
  obtain ⟨z,bz,ez⟩ := strip (n := m) hia (hib.mono (by omega))
  refine ⟨y,z,by',bz,?_⟩
  change _ = mid + _
  rw [← ey, ← ez]
  unfold lo
  ring

variable {K M L H w s : ℕ}

theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := (thin_wide τ hs).expand e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    have : w*s ≤ 4*(K*w) := calc
      _ ≤ w*(4*K) := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    rw [mul_assoc 2, mul_assoc 1000, add_mul,one_mul]
    omega
  refine ⟨t,fun i => ?_,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := by omega
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have hi : 0 ≤ (H:ℤ)*w := by exact_mod_cast Nat.zero_le _
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, (tw i).mono widen, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, add_mul, neg_mul]
    intro h₁ h₂
    exfalso
    omega

theorem Polygon.Approx.exact_expansion {N : ℕ} {P : Polygon N w s}
    (ha : P.Approx ((L+H)*w) w)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  rw [add_mul] at ha
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i)).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  choose y z hy hz dec using fun x =>
    clip (P.eval x) (fun i => (t i).e) (fun i => (t i).term x) (hx x)
      (fun i => ⟨_,rfl⟩) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm (eq x)
  obtain ⟨a,ba,ey⟩ := edge_expansion (L := L) (H := H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := edge_expansion (L := L) (H := H) hs hsK z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds ..
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, (ht i).mono ?_, fun _ _ => ht i⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H M)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl

section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)

open Classical in
def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }

theorem mask_small (v : V) {d : ℕ} (h : (r v).Small d) :
    (mask w r leg v).Small d := by
  refine ⟨h.card,h.fst,h.snd,fun a => ?_⟩
  dsimp [mask]
  split
  · exact h.wt _
  · simp

theorem mask_id (h : ∀ v, (r v).Small w) :
    mask w r leg = r := by
  have key (v a) : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p, (h v).snd a p⟩
  funext v
  simp [mask,key]

def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)

theorem to_bdy (x : Fin s → ℕ × ℕ) (hx : Legal w x) :
    ∃ y : Bdy w s, x = encode y :=
  ⟨fun i => (⟨_,(hx i).1⟩, ⟨_,(hx i).2⟩), rfl⟩

open Classical in
theorem partition_mask [Finite V] (G : Map V) (x : Fin s → ℕ × ℕ) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  change (∑ᶠ a : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r a)
    then ∏ᶠ v, (mask w r leg v).wt (a v)
    else 0) = _
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  by_cases hx : Legal w x
  · rw [ite_eq_left hx, Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    split
    next ha =>
      refine Finset.prod_congr rfl (fun v _ => ite_eq_left ?_)
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi, ha.leg]
      exact hx i
    next => rfl
  · rw [ite_eq_right hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    apply Finset.sum_eq_zero
    intro a _
    split
    next ha =>
      refine Finset.prod_eq_zero (Finset.mem_univ (leg i).1) (ite_eq_right ?_)
      intro h
      apply hi
      rw [← ha.leg]
      exact h (leg i).2 ⟨i,rfl⟩
    next => rfl

def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }

theorem Piece.Bounds.masked {t : Piece s} (h : t.Bounds K M L H w) :
    (t.masked w).Bounds K M L H w :=
  ⟨h.lower,h.upper,fun v => mask_small _ _ _ _ (h.wide v),
   fun a b v => mask_small _ _ _ _ (h.narrow a b v)⟩

end mask

end Patch

open Patch Filter

theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  let M := 12000*K + 3
  refine ⟨M, by omega, fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (4*K) K (L+H), eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w straighten hw grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := (straighten s hs hsK P hp).exact_expansion hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => (u (σ i)).masked w, hc.trans ?_, fun i => (hu _).masked w, fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · conv => lhs; rw [← mask_id w r leg hr]
    simp only [Piece.masked, Piece.eval, partition_mask]
    by_cases hx : Legal w x
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end

-- From the 4.36.0 mathematical port, Part097PhaseBRowsBase1.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.total_apply
    {Row A : Type*} [AddCommMonoid A] (f : Row → A) (m : Multiset Row) :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs.total f m = (m.map f).sum := rfl

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile
section

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, Diagonal assembly (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

/-! ## Canonical serialization of sparse vectors -/

namespace Sparse

variable {C : Type} {n b : ℕ}

/-  Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

/-  The coordinate sequence maps onto the nonzero support. -/
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)

theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)

theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]

end Sorted

theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

/-  Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-  Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

/-  Group row-count bound. -/
abbrev block := s.B (((10^200)^4*10^150))
/-  Upper bound on packets per group. -/
abbrev packetLimit := s.B (((10^200)^4*10^160))
/-  Bit length budget for packet amounts. -/
abbrev amountFuel := s.B (10^220)
/-  Total volume (number of packets) budget. -/
def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

/-  Extra public coordinates: cardinality, exponent, negative exponent. -/
abbrev Extra := Option Bool

def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne

/-  Supply a fixed charge from one pid. -/
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

/-  Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      simp [publicSum, Jobs.total_apply]
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]

theorem allows_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]

theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [allows_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩

theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _

/-  One small group has a short sequence of packets. -/
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact (Nat.le_trans (BoundCore.R_add s true (load (A.charges m)) 3 ⟨0,(((10^200)^4*10^150) + 10^200),0,1⟩
      1 1 (BoundCore.R_trans true (load (A.charges m)) (m.card * fuel s) (BoundCore.v s ⟨0,(((10^200)^4*10^150)
      + 10^200),0,1⟩) (Soup.FastData.load_charges A.data m) (by
        exact BoundCore.R_mul s true m.card (fuel s) ⟨0,(((10^200)^4*10^150)),0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.R_trans
          true m.card (block s) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩) hm (BoundCore.R_of_eq true
          (s.B (((10^200)^4*10^150))) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^150)))))
          (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200)))))
      (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^150) + 10^200),0,1⟩)
      (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,0,3⟩ ⟨0,(((10^200)^4*10^150) + 10^200),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^150) + 10^200),0,2⟩ ⟨0,(((10^200)^4*10^160)),0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B (((10^200)^4*10^160))) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^160))))))
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact (Nat.le_trans (BoundCore.R_trans true (A.exponent m).natAbs (m.card * 2 ^ fuel s) (Nat.pow 2 (BoundCore.v
          s ⟨0,(10^200),0,2⟩)) (Soup.FastData.exponent_bound A.data m) (by
            exact BoundCore.L_mul s true m.card (2 ^ fuel s) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans true
              m.card (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩)) (Nat.pow 2 (BoundCore.v
              s ⟨0,(10^200),0,1⟩)) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s
              ⟨0,0,1,(((10^200)^4*10^150))⟩)) hm (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (Nat.pow
              2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩)) (BoundCore.L_B s (((10^200)^4*10^150)))))
              (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^4*10^150))⟩ ⟨0,(10^200),0,1⟩
              (by decide +kernel))))) (by
                exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi
                  s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
                  (BoundCore.v_B s (10^200)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,(10^200),0,2⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩)
              (BoundCore.v_B s (10^220))))))
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (Nat.le_trans (BoundCore.R_trans true (A.charges m a).natAbs (m.card * (fuel s * 2 ^ fuel s)) (Nat.pow
        2 (BoundCore.v s ⟨0,(10^200),0,3⟩)) (Soup.FastData.charges_bound A.data m a) (by
          exact BoundCore.L_mul s true m.card (fuel s * 2 ^ fuel s) ⟨0,(10^200),0,1⟩ 1 2 (BoundCore.R_trans
            true m.card (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩)) (Nat.pow 2 (BoundCore.v
            s ⟨0,(10^200),0,1⟩)) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
            hm (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
            (BoundCore.L_B s (((10^200)^4*10^150))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
            s ⟨0,0,1,(((10^200)^4*10^150))⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (by
              exact BoundCore.L_mul s true (fuel s) (2 ^ fuel s) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans
                true (fuel s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(10^200)⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩))
                (BoundCore.R_of_eq true (s.B (10 ^ 200)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(10^200)⟩))
                (BoundCore.L_B s (10^200))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(10^200)⟩
                ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (by
                  exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi
                    s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s
                    ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt
        (BoundCore.lt_of_dom s ⟨0,(10^200),0,3⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩)
            (BoundCore.v_B s (10^220))))))
    · rw [Int.natAbs_natCast]; exact (Nat.le_trans (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
        hm (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^150))⟩))
        (BoundCore.L_B s (((10^200)^4*10^150))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
        s ⟨0,0,1,(((10^200)^4*10^150))⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (amountFuel s) ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩)
            (BoundCore.v_B s (10^220))))))
    · simpa
    · exact h

/-  Total serialized length budget, from **net** charges in each key group. -/
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  allows : A.Admits x (A.net p)

theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.allows_iff ..).mp h.allows).2.2.2

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h

theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1

theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)

theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm

theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)

set_option maxRecDepth 5000 in
/-  Each nonempty fiber can be decoded separately. -/
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩

theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2

theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.allows⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl

theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl

theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        (2:ℝ) ^ A.temperature p.val * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => (2:ℝ) ^ A.temperature p)
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]

end Starter

/-! ## Encoding budget and profile entropy -/

/-  Bits per packet slot. -/
abbrev tape := s.B (10^230)
/-  Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-  Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}

/-  Terminals for a job of this length. -/
def terminals (n : Index s) := (n.val+1) * tape s

theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

namespace Starter

variable (A : Starter s)

theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (Capsule.volume p) (tape s) ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,3⟩
          ⟨0,(10^230),0,1⟩ (BoundCore.R_trans true (Capsule.volume p) (quota s) (BoundCore.v s ⟨1,((10^100
          - 1)*((10^200)^4*10^100)),0,3⟩) h.volume (by
            exact BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) ⟨0,0,0,3⟩ ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
              (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (by
                exact BoundCore.R_mul s true s.N (s.B (peak - gap)) ⟨1,0,0,1⟩ ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
                  (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                  true (s.B (peak - gap)) (BoundCore.v s ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩) (BoundCore.v_B
                  s ((10^100 - 1)*((10^200)^4*10^100))))))) (BoundCore.R_of_eq true (s.B (10 ^ 230)) (BoundCore.v
          s ⟨0,(10^230),0,1⟩) (BoundCore.v_B s (10^230)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨1,((10^100 - 1)*((10^200)^4*10^100) + 10^230),0,3⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
      (by decide +kernel))) (by
        exact BoundCore.R_mul s false s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
          (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
          false (s.B recutIndex) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
          (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)))))))

theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (fuel s + (3 * 1 + 1))) 5 ⟨0,(10^200),0,6⟩ 6 1 (by
        exact BoundCore.R_mul s true 3 (fuel s + (3 * 1 + 1)) ⟨0,0,0,3⟩ ⟨0,(10^200),0,2⟩ (BoundCore.R_of_eq
          true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (fuel s) (3
          * 1 + 1) ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
          (BoundCore.v_B s (10^200))) (BoundCore.R_trans true (3 * 1 + 1) (BoundCore.v s ⟨0,0,0,4⟩) (BoundCore.v
          s ⟨0,(10^200),0,1⟩) (BoundCore.R_add s true (3 * 1) 1 ⟨0,0,0,3⟩ 3 1 (by
            exact BoundCore.R_mul s true 3 1 ⟨0,0,0,3⟩ ⟨0,0,0,1⟩ (BoundCore.R_of_eq true 3 (BoundCore.v
              s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
              (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,4⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))))
      (BoundCore.R_trans true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq
      true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩
      ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,7⟩
      ⟨0,(10^210),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 210)) (BoundCore.v s
      ⟨0,(10^210),0,1⟩) (BoundCore.v_B s (10^210))))))

theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 210) + (7 * amountFuel s + 37)) 1 ⟨0,(10^220),0,9⟩
      9 1 (BoundCore.R_add s true (s.B (10 ^ 210)) (7 * amountFuel s + 37) ⟨0,(10^220),0,1⟩ 1 8 (BoundCore.R_trans
      true (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq
      true (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩) (BoundCore.v_B s (10^210))) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(10^210),0,1⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))) (BoundCore.R_add
      s true (7 * amountFuel s) 37 ⟨0,(10^220),0,7⟩ 7 1 (by
        exact BoundCore.R_mul s true 7 (amountFuel s) ⟨0,0,0,7⟩ ⟨0,(10^220),0,1⟩ (BoundCore.R_of_eq true
          7 (BoundCore.v s ⟨0,0,0,7⟩) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true (s.B (10 ^ 220))
          (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.v_B s (10^220)))) (BoundCore.R_trans true 37 (BoundCore.v
      s ⟨0,0,0,37⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq true 37 (BoundCore.v s ⟨0,0,0,37⟩)
      (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,37⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel))))))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(10^220),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^220),0,10⟩
      ⟨0,(10^225),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 225)) (BoundCore.v s
      ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225))))))

theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B (10 ^ 225)) 1 ⟨0,(10^225),0,2⟩ 2 1 (BoundCore.R_add
      s true (fuel s) (s.B (10 ^ 225)) ⟨0,(10^225),0,1⟩ 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v
      s ⟨0,(10^200),0,1⟩) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v
      s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,1⟩
      ⟨0,(10^225),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s
      ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
      s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^225),0,3⟩ ⟨0,(10^230),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (10 ^ 230)) (BoundCore.v s ⟨0,(10^230),0,1⟩) (BoundCore.v_B s (10^230))))))

/-  Serialize the key again for each packet, padding with zeros. -/
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]

theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩

private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)

/-  The compression error allows paying for all profiles. -/
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact (Nat.le_trans (by
        exact BoundCore.L_pow s true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (quota
          s) ⟨0,(10^225),0,4⟩ ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,3⟩ (BoundCore.R_trans true (Nat.card
          A.Key * (packetLimit s * Nat.card A.Packet) + 1) (Nat.pow 2 ((BoundCore.v s ⟨0,(10^225),0,3⟩).add
          1)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,4⟩)) (BoundCore.L_add (Nat.card A.Key * (packetLimit
          s * Nat.card A.Packet)) 1 (BoundCore.v s ⟨0,(10^225),0,3⟩) (by
            exact BoundCore.L_mul s true (Nat.card A.Key) (packetLimit s * Nat.card A.Packet) ⟨0,(10^225),0,1⟩
              1 2 (BoundCore.R_trans true (Nat.card A.Key) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩))
              (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,1⟩)) (BoundCore.R_trans true (Nat.card A.Key) (2
              ^ fuel s) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩)) (card_le A.data.key_fast) (by
                exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi
                  s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
                  (BoundCore.v_B s (10^200))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s
              ⟨0,(10^200),0,1⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (by
                exact BoundCore.L_mul s true (packetLimit s) (Nat.card A.Packet) ⟨0,(10^225),0,1⟩ 1 1
                  (BoundCore.R_trans true (packetLimit s) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^160))⟩))
                  (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,1⟩)) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160)))
                  (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^4*10^160))⟩)) (BoundCore.L_B s (((10^200)^4*10^160))))
                  (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^4*10^160))⟩
                  ⟨0,(10^225),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true (Nat.card A.Packet)
                  (2 ^ s.B (10 ^ 225)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,1⟩)) (card_le (packet_fast
                  A)) (by
                    exact BoundCore.L_pow s true 2 (s.B (10 ^ 225)) ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩ (BoundCore.L_lit_hi
                      s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v
                      s ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225))))))) (BoundCore.R_trans true 1 (Nat.pow
          2 (BoundCore.v s ⟨0,0,0,0⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,(10^225),0,3⟩)) (BoundCore.L_lit_hi
          s 1 0 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,0⟩
          ⟨0,(10^225),0,3⟩ (by decide +kernel)))))) (BoundCore.R_two true ((BoundCore.v s ⟨0,(10^225),0,3⟩).add
          1) (BoundCore.v s ⟨0,(10^225),0,4⟩) (BoundCore.R_add s true (BoundCore.v s ⟨0,(10^225),0,3⟩)
          1 ⟨0,(10^225),0,3⟩ 3 1 (Nat.le_refl (BoundCore.v s ⟨0,(10^225),0,3⟩)) (BoundCore.R_trans true
          1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩
          (by decide +kernel))))))) (by
            exact BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) ⟨0,0,0,3⟩ ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
              (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (by
                exact BoundCore.R_mul s true s.N (s.B (peak - gap)) ⟨1,0,0,1⟩ ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
                  (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                  true (s.B (peak - gap)) (BoundCore.v s ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩) (BoundCore.v_B
                  s ((10^100 - 1)*((10^200)^4*10^100))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt
      (BoundCore.lt_of_dom s ⟨1,((10^100 - 1)*((10^200)^4*10^100) + 10^225),0,12⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
      (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (volume s) ⟨0,0,0,1⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
          (BoundCore.L_lit_lo s 2 1 (by decide +kernel)) (by
            exact BoundCore.R_mul s false s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
              (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
              false (s.B recutIndex) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
              (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99))))))))

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

end
end
end
end

