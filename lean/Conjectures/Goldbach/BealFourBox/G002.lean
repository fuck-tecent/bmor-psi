import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B005
import Conjectures.Goldbach.BealFourBox.B008
import Conjectures.Goldbach.BealFourBox.G001
import Conjectures.Goldbach.BealFourBox.L000
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.BealFourBox.T000
import Conjectures.Goldbach.BealFourBox.T001
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Gauss (system)
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone Filter Topology
variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B]
structure Arena (A B : Type) [Field A] [Field B] where
  emb : A →+* B
  var : ℝ → ℕ → B
namespace Arena
variable (a : Arena A B)
def scale (g : ℝ) : Arena A B := ⟨a.emb, fun r => a.var (g*r)⟩
@[simp] theorem scale_emb (g : ℝ) : (a.scale g).emb = a.emb := rfl
theorem scale_var (g r : ℝ) (n : ℕ) : (a.scale g).var r n = a.var (g*r) n := rfl
def num (ν : Type) [Finite ν] : ν ↪ ℕ := ⟨_, (Countable.exists_injective_nat ν).choose_spec⟩
variable {ν : Type} [Finite ν]
def x (w : ν → ℝ) (j : ν) := a.var (w j) (num ν j)
def eval (w : ν → ℝ) : MvPolynomial ν A →+* B := MvPolynomial.eval₂Hom a.emb (a.x w)
theorem scale_x (g : ℝ) (w : ν → ℝ) : (a.scale g).x w = a.x (g • w) := rfl
theorem scale_eval (g : ℝ) (w : ν → ℝ) : (a.scale g).eval w = a.eval (g • w) := rfl
@[simp] theorem eval_C (w : ν → ℝ) (c : A) : a.eval w (MvPolynomial.C c) = a.emb c := by
  simp [eval]
@[simp] theorem eval_X (w : ν → ℝ) (j : ν) : a.eval w (MvPolynomial.X j) = a.x w j := by
  simp [eval]
def Generic (p : PriceAt B) := ∀ r n, p.av (a.var r n) = Real.exp (-r)
theorem Generic.av_x {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    (w : ν → ℝ) (j : ν) : p.av (a.x w j) = Real.exp (-w j) := h _ _
theorem Generic.scale {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    {g : ℝ} (hg : 0 < g) : (a.scale g).Generic (p.scale hg) := by
  intro r n
  rw [scale_var, PriceAt.scale_av, h, ← Real.exp_mul]
  congr 1
  field_simp
end Arena
structure GHZSystem (i : K →+* A) where
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  arena : Arena A B
  cold : PriceAt B
  Ω : FinPlace K → ℝ → Type
  lab : ∀ {v t}, Ω v t → PriceAt B
  mean : ∀ v t, Mean (Ω v t)
  cold_emb (x : A) : cold.av (arena.emb x) = OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV A x
  av_base {v : FinPlace K} {t : ℝ} (ht : 0 < t) (s : Ω v t) (x : K) :
    (lab s).av (arena.emb (i x)) = v.abv x ^ t
  generic_cold : arena.Generic cold
  generic_lab {v t} (s : Ω v t) : arena.Generic (lab s)
instance {i : K →+* A} (T : GHZSystem i) : Field T.B := T.field
instance {i : K →+* A} (T : GHZSystem i) : CharZero T.B := T.charZero
variable {i : K →+* A}
structure Zoom (S : GHZSystem i) where
  I : Type
  U : Ultrafilter I
  b : I → ℕ
  b_pos (j) : 0 < b j
  tendsto_b : Tendsto b U atTop
  t : I → ℝ
  t_pos (j) : 0 < t j
  tendsto_t : Tendsto (fun j => b j * t j) U (𝓝 0)
  cold : ∀ v j, S.Ω v (t j)
  calm_cold {v : FinPlace K} (f : ℕ → ∀ r, S.Ω v r → ℝ)
      (hb : ∀ n, 0 < n → ∀ r, 0 < r → Mean.Bdd (f n r))
      (h0 : ∀ n, 0 < n → ∀ r, 0 < r → ∀ s, 0 ≤ f n r s)
      (h : ∀ n, 0 < n → Tendsto (fun r => S.mean v r (f n r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun j => f (b j) (t j) (cold v j)) U (𝓝 0)
  Z : FinPlace K → ℝ → Type
  pr : ∀ {v κ}, Z v κ → ∀ j, S.Ω v (κ / b j)
  mean : ∀ v κ, Mean (Z v κ)
  calm {v κ} (z : Z v κ) (f : ∀ n : ℕ, S.Ω v (κ / n) → ℝ)
      (hb : ∀ n, 0 < n → Mean.Bdd (f n))
      (h0 : ∀ n, 0 < n → ∀ s, 0 ≤ f n s)
      (h : Tendsto (fun n => S.mean v _ (f n)) atTop (𝓝 0)) :
    Tendsto (fun j => f (b j) (pr z j)) U (𝓝 0)
  fatou {v κ} (f : ∀ j, S.Ω v (κ / b j) → ℝ)
      (hb : ∀ j, Mean.Bdd (f j)) (h0 : ∀ j s, 0 ≤ f j s)
      {g : Z v κ → ℝ} (hg : Mean.Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, g z ≤ f j (pr z j) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in U, mean v κ g ≤ S.mean v _ (f j) + ε
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.Integral
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open MvPolynomial
def intPoly (ν A : Type) [Field A] : Subring (MvPolynomial ν A) :=
  (map (integralClosure ℤ A).toSubring.subtype).range
variable {ν A : Type} [Field A]
theorem intPoly_coeff {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) (d : ν →₀ ℕ) :
    IsIntegral ℤ (f.coeff d) := by
  obtain ⟨g, rfl⟩ := hf
  rw [coeff_map]
  exact (g.coeff d).2
theorem intPoly_C {x : A} (hx : IsIntegral ℤ x) :
    C x ∈ intPoly ν A :=
  ⟨C ⟨x,hx⟩, map_C _ _⟩
theorem intPoly_X (j : ν) : X j ∈ intPoly ν A :=
  ⟨X j, map_X _ _⟩
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.Trial
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
structure Trial (A ν X : Type) [Field A] where
  env : Env X
  tap : View Plane X
  S : Type
  idx : S → Type
  [finS : Fintype S]
  [finIdx : ∀ s, Finite (idx s)]
  site : S → Plane
  coeff : ∀ s, idx s → X → MvPolynomial ν A
  sep : ∀ x y, (∀ a, tap.rel a x y) → x = y
  unit : ∀ s, ∃ k, ∀ x, coeff s k x = 1
  integral : ∀ s k x, coeff s k x ∈ intPoly ν A
namespace Trial
instance {A ν X : Type} [Field A] (T : Trial A ν X) : Fintype T.S := T.finS
instance {A ν X : Type} [Field A] (T : Trial A ν X) (s : T.S) : Finite (T.idx s) := T.finIdx s
variable {A B K ν X : Type} [Field A] [Field B] [Field K]
variable (T : Trial A ν X)
instance (s : T.S) : Nonempty (T.idx s) := (T.unit s).nonempty
def scale (g : ℝ) : Trial A ν X :=
  { T with
    site := fun s => g • T.site s
    tap := T.tap.map (g • ·)
    sep := fun x y h => T.sep x y (fun a => h (g • a) a rfl) }
def dim : ℝ := Real.log (Nat.card X) + ∑ s, Real.log (Nat.card (T.idx s))
def Arch [Fintype X] (i : K →+* A)
    (radius : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ)
    {J : Type} [Fintype J] (sign : J → ν → Bool) : Prop :=
  ∀ (σ : A →+* ℂ) (z : ν → ℂ),
    (∀ v, ‖z v‖ = Real.exp (radius (σ.comp i) v)) →
    ∃ b : J → X → ℝ,
      (∀ j x (k : ∀ s, T.idx s),
        (∏ s, ‖MvPolynomial.eval₂Hom σ
          (fun v => if sign j v then -z v else z v) (T.coeff s (k s) x)‖) ≤ Real.exp (b j x)) ∧
      (𝔼 j, 𝔼 x, b j x) ≤ M (σ.comp i)
variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ) (s : T.S)
def leg : Leg p.lab X :=
  Leg.span _ (fun k x => a.eval w (T.coeff s k x)) (by
    obtain ⟨k,hk⟩ := T.unit s
    apply Submodule.subset_span
    exact ⟨k, funext fun x => by dsimp only; rw [hk, map_one]; rfl⟩)
theorem gen_leg : (T.leg a p w s).Gen (fun k x => a.eval w (T.coeff s k x)) := rfl
end Trial
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Gauss.Valid
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B] {i : K →+* A}
variable {ν X : Type} [Finite ν] [Finite X]
namespace Trial
variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)
def body : Body p.lab X :=
  Body.view p.lab T.tap + ∑ s, (T.leg a p w s).atSite (T.site s)
theorem body_sep : (T.body a p w).Sep :=
  (Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _
def price : ℝ := (T.body a p w).cost T.env
end Trial
namespace GHZSystem
def coldPrice (S : GHZSystem i) (T : Trial A ν X) (w : ν → ℝ) :=
  T.price S.arena S.cold w
def loss (S : GHZSystem i) (T : Trial A ν X) (w : ν → ℝ) {v t} (s : S.Ω v t) :=
  S.coldPrice T w - T.price S.arena (S.lab s) w
structure Valid (S : GHZSystem i) : Prop where
  hom {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w
  nonneg {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) {v t} (ht : 0 < t) (s : S.Ω v t) :
    0 ≤ S.loss T w s
  bdd {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) (v) {t} (ht : 0 < t) :
    Mean.Bdd (S.loss T w : S.Ω v t → ℝ)
  bound {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T : Trial A ν X) (v) :
    ∃ C : ℝ, ∀ w, ∀ t, 0 < t → S.mean v t (S.loss T w) ≤ t * C
  pf {ν X : Type} [Finite ν] [Fintype X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) (V : Finset (FinPlace K))
      {t} (ht : 0 < t)
      (M : (K →+* ℂ) → ℝ) (w₁ w₂ : (K →+* ℂ) → ν → ℝ)
      (q : ℝ) (hq : 0 ≤ q)
      {J : Type} [Fintype J] [Nonempty J] (sign : J → ν → Bool)
      (h : T.Arch i
        (fun σ j => (w₁ σ j - w j + q * (w₂ σ j - w j)) / t) M sign) :
    ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w) ≤
      𝔼 σ, (t * (M σ + T.dim)
        + (S.coldPrice T (w₁ σ) - S.coldPrice T w)
        + q * (S.coldPrice T (w₂ σ) - S.coldPrice T w))
end GHZSystem
def Existence : Prop :=
  ∀ {K A : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A),
    ∃ S : GHZSystem i, S.Valid
end OAI.NumberTheory.Beal.Gauss
end
end
end

-- OAI.NumberTheory.Beal.Bose.Gauss
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Cone Gauss
class UnivBose : Prop where
  μ_eq_of_scale {B : Type} [Field B] [CharZero B] {p p'}
      (L : LocalModel B p) (L' : LocalModel B p') {g} (hg : 0 < g)
      (h : L'.toPriceAt = L.toPriceAt.scale hg) : L.μ = L'.μ
  μ_eq {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A] [IsAlgClosed A]
      {i : K →+* A} {S : Gauss.GHZSystem i} (hv : S.Valid)
      {v v' t t'} (ht : 0 < t) (ht' : 0 < t') (s : S.Ω v t) (s' : S.Ω v' t')
      {p p'} (L : LocalModel S.B p) (L' : LocalModel S.B p')
      (h : L.toPriceAt = S.lab s) (h' : L'.toPriceAt = S.lab s') :
    L.μ = L'.μ
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Bose.WeightedPowers
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)
def select (x : S.X (L.R i)) : S.X (L.S i) :=
  S.coord.symm (fun d => ⟨L.lift i (S.coord x d), L.lift_mem _⟩)
theorem coord_select (x : S.X (L.R i)) (d : S.D) :
    (S.coord (select S x) d).val = L.lift i (S.coord x d) := by
  simp [select]
@[simp] theorem π_select (x : S.X (L.R i)) :
    S.map (L.π i) (select S x) = x := by
  apply S.ext
  intro d
  rw [S.coord_map, ← red_coe, coord_select, red_lift]
def obs (u : B) (x : S.X (L.S i)) (d : S.D) : B :=
  u ^ S.w d * (S.coord x d).val
theorem coord_obs (u : B) (x : S.X (L.S i)) (d : S.D) :
    S.coord (S.scale u (S.map (L.S i).subtype x)) d = obs S u x d := by
  rw [S.coord_scale, S.coord_map]
  rfl
theorem int_obs (hu : L.av u ≤ 1) (x : S.X (L.S i)) (d : S.D) :
    L.av (obs S u x d) ≤ 1 :=
  L.int.mul_mem (L.int.pow_mem hu _) (L.av_le_one_of_mem (S.coord x d).property)
def weighted (u : B) (x : E → S.X (L.S i)) : Leg L.lab E :=
  L.powerLeg S u (fun d e => (S.coord (x e) d).val)
theorem weighted_eq [Fintype S.D] (u : B) (x : E → S.X (L.S i)) :
    weighted S u x = ∑ d, Leg.power L.lab (fun e => obs S u (x e) d) := by
  cases Subsingleton.elim (inferInstance : Fintype S.D) (Fintype.ofFinite S.D)
  rfl
theorem queryLeg_eq (L : LocalModel B p) (s : ℝ) (i : ι B) :
    L.queryLeg S s i = weighted S (L.lab.scl s) (select S) := by
  unfold weighted queryLeg
  simp_rw [coord_select]
theorem weighted_id (u : B) (x : E → L.S i) :
    weighted Shape.id u x = Leg.power L.lab (fun e => u * (x e).val) := by
  rw [weighted_eq, Fintype.sum_unique]
  simp [Shape.id, obs]
theorem closed_weighted (u : B) (x : E → S.X (L.S i)) :
    (weighted S u x).Closed := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Leg.Closed.sum (fun _ _ => Leg.closed_power ..)
theorem le_tap (u : B) (x : E → S.X (L.S i)) :
    weighted S u x ≤ Leg.tap L.lab id := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact (Leg.closed_tap _).sum_le (fun _ _ => Leg.power_le_tap (by simp))
omit [Finite E] in
theorem atSite_sum {D : Type*} (s : Finset D) (f : D → Leg L.lab E) (c : Plane) :
    (∑ d ∈ s, f d).atSite c = ∑ d ∈ s, (f d).atSite c :=
  map_sum (AddMonoidHom.mk ⟨(Leg.atSite · c), Leg.atSite_zero c⟩
    (fun _ _ => Leg.atSite_add ..)) f s
theorem comap_weighted [Finite F] (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) (f : F → E) :
    (weighted S u x).comap f = weighted S u (x ∘ f) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine (map_sum (AddMonoidHom.mk ⟨(Leg.comap · f), Leg.comap_zero f⟩
    (fun _ _ => Leg.comap_add ..)) _ _).trans ?_
  exact Finset.sum_congr rfl (fun _ _ => Leg.comap_power (fun _ => int_obs S hu _ _) f)
theorem weighted_mono (hv : L.av v ≤ 1) (huv : L.av u ≤ L.av v)
    (x : E → S.X (L.S i)) :
    weighted S u x ≤ weighted S v x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine Finset.sum_le_sum (fun d _ => ?_)
  refine Leg.power_smul_le (L := L.lab) (a := u ^ S.w d) (b := v ^ S.w d)
      (f := fun e => (S.coord (x e) d).val) ?_ (fun e => int_obs S hv (x e) d)
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (L.av.nonneg _) huv _
theorem weighted_congr (hu : L.av u ≤ 1) (huv : L.av u = L.av v)
    (x : E → S.X (L.S i)) : weighted S u x = weighted S v x :=
  le_antisymm (weighted_mono S (huv ▸ hu) huv.le x) (weighted_mono S hu huv.ge x)
theorem weighted_scale (u : B) (v : L.S i) (x : E → S.X (L.S i)) :
    weighted S u (fun e => S.scale v (x e)) = weighted S (u * (v : B)) x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  simp [obs, mul_pow, mul_assoc]
theorem component_le (u : B) (x : E → S.X (L.S i)) (d : S.D) :
    Leg.power L.lab (fun e => obs S u (x e) d) ≤ weighted S u x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Finset.single_le_sum (f := fun d => Leg.power L.lab (fun e => obs S u (x e) d))
    (fun _ _ => Leg.nonneg _) (Finset.mem_univ d)
section witness
variable {M : Leg L.lab E} (hM : M.Closed)
private def eval (e : E) : hM.subring →+* B :=
  (Pi.evalRingHom (fun _ => B) e).comp hM.subring.subtype
private def Presents (u : B) (x : E → S.X (L.S i)) (x' : S.X hM.subring) : Prop :=
  ∀ e, S.map (eval hM e) x' = S.scale u (S.map (L.S i).subtype (x e))
private theorem le_of_presents {x : E → S.X (L.S i)}
    (x' : S.X hM.subring) (hx : Presents S hM u x x') :
    weighted S u x ≤ M := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine hM.sum_le (fun d _ => hM.power_le ?_)
  have heq : (fun e => obs S u (x e) d) = (S.coord x' d).val := by
    funext e
    rw [← coord_obs, ← hx e, S.coord_map]
    rfl
  rw [heq]
  exact (S.coord x' d).property
private theorem presents_of_le (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : weighted S u x ≤ M) :
    ∃ x', Presents S hM u x x' := by
  let f (d : S.D) : hM.subring :=
    ⟨(fun e => obs S u (x e) d), h (component_le S u x d
      (Leg.mem_power (fun e => int_obs S hu (x e) d)))⟩
  exact ⟨S.coord.symm f, fun e => S.ext fun d => by
    rw [coord_obs, S.coord_map, Equiv.apply_symm_apply]
    rfl⟩
end witness
theorem weighted_neg_le (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted S u (fun e => -(x e)) ≤ weighted S u x := by
  have h := closed_weighted S u x
  obtain ⟨x', hx⟩ := presents_of_le S h hu le_rfl
  refine le_of_presents S h (-x') (fun e => ?_)
  rw [map_neg, hx e, map_neg, map_neg]
theorem weighted_add_le (hu : L.av u ≤ 1) (x y : E → S.X (L.S i)) :
    weighted S u (fun e => x e + y e) ≤ weighted S u x + weighted S u y := by
  have h := (closed_weighted S u x).add (closed_weighted S u y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le S h hu (Leg.le_add_right ..)
  refine le_of_presents S h (x' + y') (fun e => ?_)
  rw [map_add, hx e, hy e, map_add, map_add]
variable {S T V}
variable {m n : ℕ}
theorem weighted_unary_le (g : Shape.Unary m n S T)
    (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted T (u ^ n) (fun e => g.f (x e)) ≤ weighted S (u ^ m) x := by
  have h := closed_weighted S (u ^ m) x
  obtain ⟨x', hx⟩ := presents_of_le S h (L.int.pow_mem hu m) le_rfl
  refine le_of_presents T h (g.f x') (fun e => ?_)
  rw [g.map_f, hx e, g.f_scale, g.map_f]
theorem weighted_bilin_le (g : Shape.Bilin S T V)
    (hu : L.av u ≤ 1) (hv : L.av v ≤ 1) (x : E → S.X (L.S i)) (y : E → T.X (L.S i)) :
    weighted V (u*v) (fun e => g.f (x e) (y e)) ≤ weighted S u x + weighted T v y := by
  have h := (closed_weighted S u x).add (closed_weighted T v y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le T h hv (Leg.le_add_right ..)
  refine le_of_presents V h (g.f x' y') (fun e => ?_)
  rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply]
theorem le_weighted_unary {g : Shape.Unary m n S T}
    (hg : g.Reflects) (u : B) (x : E → S.X (L.S i)) :
    weighted S (u ^ m) x ≤ weighted T (u ^ n) (fun e => g.f (x e)) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine (closed_weighted T _ _).sum_le (fun d _ => ?_)
  obtain ⟨j, hw, hj⟩ := hg d
  simpa only [obs, ← pow_mul, hj, hw] using
    component_le T (u ^ n) (fun e => g.f (x e)) j
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

-- OAI.NumberTheory.Beal.Bose.Shears
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}
theorem int_scl (L : LocalModel B p) (hs : 0 ≤ s) : L.av (L.lab.scl s) ≤ 1 :=
  L.lab.scl_mem_int.mpr hs
theorem av_scl (L : LocalModel B p) (s : ℝ) : L.av (L.lab.scl s) = Real.exp (-s) :=
  L.lab.av_scl s
section
open Real Filter Topology
variable {E F : Type} [Finite E]
private def fee (L : LocalModel B p) (S : Shape) (a c : Plane) (i : ι B) : ℝ :=
  Nat.card S.D * boseCost (dist a c) (-log (L.threshold i))
private theorem tends_fee (L : LocalModel B p) (S : Shape) (a c : Plane) :
    Tendsto (fee L S a c) (U B) (𝓝 0) := by
  have h : Tendsto L.threshold (U B) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨L.tendsto_threshold, .of_forall L.threshold_pos⟩
  unfold fee
  simpa only [mul_zero, Function.comp_apply] using ((boseCost_tendsto_atTop (dist a c)).comp
    (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h))).const_mul (Nat.card S.D : ℝ)
private theorem cheap_of_zero [Costs] (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = 0)
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v) (fee L S a c i) := by
  let := Fintype.ofFinite S.D
  have hs : 0 < -log (L.threshold i) :=
    neg_pos.mpr (log_neg (L.threshold_pos i) (L.threshold_lt i))
  rw [weighted_eq, atSite_sum, fee, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Body.frameLE_pay_sum _ _ (fun d _ =>
    Body.wire_power (fun e e' he => by rw [hx e e' he]) hs (fun e => ?_) _ _)
  rw [neg_neg, exp_log (L.threshold_pos i)]
  have hd : L.av (S.coord (x e) d).val ≤ L.threshold i :=
    (L.π_eq_zero _).mp (by rw [← S.coord_map, h e, S.coord_zero])
  change L.av (obs S u (x e) d) ≤ _
  rw [obs, map_mul]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (L.int.pow_mem hu _)).trans hd
private theorem change_lift [Costs] (hu : L.av u ≤ 1)
    {x y : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = S.map (L.π i) (y e))
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e')
    (hy : ∀ e e', v e = v e' → y e = y e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v + (weighted S u y).atSite c) (fee L S a c i) := by
  have h' : ∀ e, S.map (L.π i) (x e - y e) = 0 :=
    fun e => by rw [map_sub, h e, sub_self]
  have hp := cheap_of_zero hu h' (v := v)
    (fun e e' he => by rw [hx e e' he, hy e e' he]) a c
  refine (hp.add_right _).sandwich ?_ le_rfl
  rw [add_assoc, ← Leg.atSite_add]
  refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
  simpa only [sub_add_cancel] using weighted_add_le S hu (fun e => x e - y e) y
theorem comap_queryBody (hs : 0 ≤ s) (f : E → S.X (L.R i)) :
    (L.queryBody S a c s i).comap f =
      Body.tap L.lab a f + (weighted S (L.lab.scl s) (select S ∘ f)).atSite c := by
  rw [queryBody, queryLeg_eq, Body.comap_add, Body.comap_tap, Leg.comap_atSite,
    comap_weighted S (int_scl L hs), Function.id_comp]
theorem queryBody_le_taps :
    L.queryBody S a c s i ≤ Body.tap L.lab a id + Body.tap L.lab c id := by
  rw [queryBody, queryLeg_eq, ← Leg.tap_atSite c]
  exact add_le_add le_rfl (Leg.atSite_mono (le_tap ..) _)
private theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (he : fee L S a c i ≤ ε) :
    Good (L.queryBody S a c s i) ε where
  sep := (Body.sep_tap a).add_right _
  taps := by
    classical
    refine ⟨{a} ∪ {c}, ?_⟩
    rw [Body.taps_union, Body.taps_singleton, Body.taps_singleton]
    exact queryBody_le_taps
  neg := by
    rw [comap_queryBody hs, queryBody, queryLeg_eq]
    have h : ∀ e : S.X (L.R i),
        S.map (L.π i) (select S (-e)) = S.map (L.π i) (-(select S e)) := by simp
    refine ((change_lift (int_scl L hs) h (v := id)
      (by simp) (by simp) a c).mono he).sandwich ?_ ?_
    · exact add_le_add (Body.tap_mono _ _ (by simp)) le_rfl
    · exact add_le_add le_rfl (Leg.atSite_mono (weighted_neg_le S (int_scl L hs) _) _)
  shear := by
    rw [comap_queryBody hs, comap_queryBody hs, comap_queryBody hs]
    have h : ∀ e : S.X (L.R i) × S.X (L.R i),
        S.map (L.π i) (select S (e.1 + e.2)) =
          S.map (L.π i) (select S e.1 + select S e.2) := by simp
    let old : Leg L.lab (S.X (L.R i) × S.X (L.R i)) :=
      weighted S (L.lab.scl s) (select S ∘ Prod.fst)
    refine (((change_lift (int_scl L hs) h (v := id)
      (fun x y (e : x = y) => by rw [e]) (fun x y (e : x = y) => by rw [e]) a c).mono he).add_left
        (old.atSite c)).sandwich ?_ ?_
    · rw [add_add_add_comm, ← Body.tap_pair, add_left_comm (old.atSite c)]
      exact add_le_add (Body.tap_mono _ _ (fun x y (h : x = y) => by rw [h])) le_rfl
    · rw [add_add_add_comm (Body.tap L.lab a Prod.fst), ← Body.tap_pair, add_left_comm (old.atSite c), ← Leg.atSite_add, ← Leg.atSite_add]
      refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
      exact ((closed_weighted ..).add (closed_weighted ..)).add_le
        (Leg.le_add_left ..) (weighted_add_le S (int_scl L hs) _ _)
end
variable [Costs]
theorem valid_query (hs : 0 ≤ s) : Valid L.series (L.queryBody S a c s) := by
  intro ε he
  filter_upwards [(tends_fee L S a c).eventually (gt_mem_nhds he)] with i hi using good hs hi.le
theorem shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s := by
  rw [query_def, Probe.shift, Probe.shiftSeq_ofBody _ (valid_query hs), query_def]
  congr 1
  funext i
  rw [queryBody, queryBody, Body.add_shift, Body.shift_tap, Leg.shift_atSite]
theorem res_query {J : Sector} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s := by
  rw [query_def, query_def]
  exact Probe.res_ofBody (valid_query hs) h
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → S.X (L.R i)}
theorem realizes_query_body (hs : 0 ≤ s)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => (L.queryBody S a c s i).comap (f i)) := by
  rw [query_def]
  exact Probe.realizes_read_ofBody (valid_query hs) hf
variable {x : ∀ i, X i → S.X (L.S i)}
theorem realizes_tap_query (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z)
    {Y : ι B → Type} {v : ∀ i, X i → Y i}
    (hv : ∀ᶠ i in U B, ∀ z w, v i z = v i w → x i z = x i w) :
    (Read.tap a v ⊔ (L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => Body.tap L.lab a (v i) + (weighted S u (x i)).atSite c) := by
  refine ((Read.realizes_tap ..).sup (realizes_query_body hs hf)).of_frame ?_
  intro ε he
  filter_upwards [hx, hv, (tends_fee L S a c).eventually (gt_mem_nhds he)]
    with i hi hvi hfee
  have hvf (z w) (h : v i z = v i w) : f i z = f i w := by
    rw [← hi, ← hi, hvi _ _ h]
  have ha : Body.tap L.lab a (v i) + Body.tap L.lab a (f i) = Body.tap L.lab a (v i) :=
    le_antisymm ((add_le_add le_rfl (Body.tap_mono _ _ hvf)).trans_eq (Body.tap_add_self ..))
      (le_add_of_nonneg_right (Body.nonneg _))
  have eq := weighted_congr S (int_scl L hs) ((av_scl L s).trans hu.symm) (x i)
  rw [comap_queryBody hs, ← add_assoc, ha, ← eq]
  have hs' (z w) (h : v i z = v i w) :
      (select S ∘ f i) z = (select S ∘ f i) w := congrArg (select S) (hvf _ _ h)
  have heq (z) : S.map (L.π i) ((select S ∘ f i) z) = S.map (L.π i) (x i z) :=
    (π_select ..).trans (hi _).symm
  exact ⟨(change_lift (int_scl L hs) heq hs' hvi a c).mono hfee.le,
    (change_lift (int_scl L hs) (fun z => (heq z).symm) hvi hs' a c).mono hfee.le⟩
theorem realizes_weighted (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (x i)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.query I S 0 c s).read f),
    ← Read.tap_zero x]
  exact realizes_tap_query hs hu hf hx (.of_forall fun _ _ _ => id)
noncomputable def approxStage (L : LocalModel B p) (i : ι B) (x : B) : L.S i := by
  classical
  exact if h : x ∈ L.S i then ⟨x, h⟩ else 0
omit [Costs] in
theorem approxStage_val {y : B} (hy : y ∈ L.S i) :
    (approxStage L i y).val = y := by
  unfold approxStage
  rw [dite_eq_left hy]
omit [Costs] in
theorem π_approxStage {y : B} (hy : y ∈ L.S i) :
    L.π i (approxStage L i y) = L.red i y := by
  rw [← red_coe, approxStage_val hy]
theorem realizes_tap_sup_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  refine (realizes_tap_query (S := Shape.id) hs hu ?_
    (x := fun i z => approxStage L i (x i z)) ?_ ?_).congr ?_
  · exact hx.mono fun i hi => hi.1.post (L.red i)
  · exact hx.mono fun _ hi z => π_approxStage (hi.2 z)
  · exact .of_forall fun _ _ _ => congrArg _
  · filter_upwards [hx] with i hi
    rw [weighted_id]
    simp_rw [approxStage_val (hi.2 _)]
theorem realizes_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.ask I 0 c s).read _),
    ← Read.tap_zero x]
  exact realizes_tap_sup_read_ask hx hu hs
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

-- OAI.NumberTheory.Beal.Bose.Floor
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
section
variable {ι : Type} {U : Ultrafilter ι} {L : Series U} {I : Sector}
variable {X Y : ι → Type}
abbrev Test (L : Series U) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :=
  Read L (fun i => Env.atom I (X i))
theorem etype {f : ∀ i, X i → Y i} :
    ∀ᶠ i in U, (Env.atom I (X i)).Typed I (f i) :=
  .of_forall fun _ => Env.typed_atom
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable {P Q : Probe L I X}
abbrev test (P : Probe L I X) : Test L I X := P.read (fun _ => id)
theorem cost_test (hp : Probe.tap 0 ≤ P) : (test P).cost = P.len := by
  rw [test, Probe.cost_read_id, Probe.defect_tap_right hp, Probe.cap_zero]
theorem le_of_test (hq : Probe.tap 0 ≤ Q) (h : test P ≤ test Q) : P ≤ Q := by
  refine Probe.le_iff.mpr fun W x hx => ?_
  have ha := World.assigns_atom.mpr (World.has_tap.mp (hx.mono hq))
  have hs : W.Sees (test Q) x := (World.sees_read etype).mpr ⟨ha, hx⟩
  exact ((World.sees_read etype).mp (hs.mono h)).2
theorem eq_of_test (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (h : test P = test Q) : P = Q :=
  le_antisymm (le_of_test hq h.le) (le_of_test hp h.ge)
theorem test_sup (P Q : Probe L I X) : test (P ⊔ Q) = test P ⊔ test Q :=
  Probe.read_sup etype P Q
theorem test_tap (a : Plane) :
    test (Probe.tap a : Probe L I X) = Read.tap a (fun _ => id) :=
  Probe.read_tap etype a
theorem eq_of_shift {a : Plane} (h : P.shift a = Q.shift a) : P = Q :=
  le_antisymm (Probe.shift_le_shift_iff.mp h.le) (Probe.shift_le_shift_iff.mp h.ge)
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}
theorem read_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i)
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in U, (A i).Typed I (g i)) :
    ((P.pull 0 f).read g : Read L A) = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hg, World.has_pull, World.has_tap,
    World.sees_read (f := fun i z => f i (g i z)) (hg.mono fun i hi => hi.post (f i))]
  have ht := hx.typed hg
  have ha := hx.zero.map g
  exact and_congr_right' (and_iff_right ⟨ht, ha⟩)
theorem test_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i) :
    test (P.pull 0 f) = P.read (fun i => f i) :=
  read_pull _ _ etype
theorem eq_of_realizes {R S : Read L A} {b c : ∀ i, Body (L.lab i) (Z i)}
    (hr : R.Realizes b) (hs : S.Realizes c) (h : ∀ᶠ i in U, b i = c i) : R = S :=
  le_antisymm (hr.le hs (h.mono fun _ hi => hi.le)) (hs.le hr (h.mono fun _ hi => hi.ge))
end
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} [Costs]
variable {L : LocalModel B p} {s : ℝ} {I : Sector} {S : Shape} {a b c d : Plane}
theorem realizes_test (hs : 0 ≤ s) :
    (test (L.query I S a c s)).Realizes (L.queryBody S a c s) :=
  (realizes_query_body hs etype).congr (.of_forall fun _ => Body.comap_id _)
theorem realizes_test_leg (hs : 0 ≤ s) :
    (test (L.query I S 0 c s)).Realizes (fun i => (L.queryLeg S s i).atSite c) :=
  (Read.realizes_add_tap_zero_iff (fun _ => id)).mp (realizes_test hs)
private theorem tap_zero_le (hs : 0 ≤ s) : Probe.tap 0 ≤ L.query I S 0 c s := by
  have h : (L.query I S 0 c s).len = (test (L.query I S 0 c s)).cost := by
    rw [(realizes_test_leg hs).cost, query_def, Probe.len_ofBody _ (valid_query hs)]
    rfl
  rw [test, Probe.cost_read_id, Probe.defect, Probe.len_tap_zero, sub_zero] at h
  exact sup_eq_left.mp (Probe.eq_of_len le_sup_left h).symm
theorem tap_le_query (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s := by
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_tap, shift_query hs, add_neg_cancel]
  exact tap_zero_le hs
theorem query_le_taps (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c := by
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query hs, Probe.shift_sup, Probe.shift_tap,
    Probe.shift_tap, add_neg_cancel]
  apply le_of_test le_sup_left
  rw [test_sup, test_tap, test_tap]
  exact (realizes_test hs).le ((Read.realizes_tap ..).sup (Read.realizes_tap ..))
    (.of_forall fun _ => queryBody_le_taps)
theorem query_floor (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s := by
  apply eq_of_shift (a := -a)
  rw [Probe.shift_sup, shift_query hs, Probe.shift_tap, shift_query hs, add_neg_cancel]
  have hb (r) (hr : r ∈ I) : temp r 0 ≤ temp r (b + -a) := by
    simpa [← sub_eq_add_neg] using h r hr
  refine eq_of_test ((tap_zero_le hs).trans le_sup_left)
    ((Probe.tap_mono hb).trans (tap_le_query hs)) ?_
  rw [sup_comm, test_sup, test_tap]
  exact eq_of_realizes ((Read.realizes_tap ..).sup (realizes_test_leg hs))
    (realizes_test hs) (.of_forall fun _ => rfl)
private theorem query_score {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) :
    L.query I S a c s ≤ L.query I S a c s' := by
  have ht := hs'.trans hs
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query ht, shift_query hs', add_neg_cancel]
  refine le_of_test (tap_le_query hs') ((realizes_test_leg ht).le (realizes_test_leg hs') ?_)
  refine .of_forall fun _ => Leg.atSite_mono ?_ _
  rw [queryLeg_eq, queryLeg_eq]
  exact weighted_mono _ (int_scl L hs') (by simpa [av_scl]) _
theorem query_mono {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s)
    (h : ∀ r ∈ I, temp r c ≤ temp r d) :
    L.query I S a c s ≤ L.query I S a d s' := by
  have ht (r) (hr : r ∈ I) : temp r (c-d) ≤ temp r 0 := by
    simpa using h r hr
  have ha (r) (hr : r ∈ I) : temp r (a + (c-d)) ≤ temp r a := by
    simpa using h r hr
  have hh := (L.query I S a d s').shift_mono ht
  rw [Probe.shift_zero, shift_query hs', add_sub_cancel] at hh
  refine (query_score hs' hs).trans ?_
  rw [← query_floor hs' ha]
  exact sup_le hh (tap_le_query hs')
theorem cap_shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S (a+d) (c+d) s).cap (a+d) = (L.query I S a c s).cap a := by
  rw [Probe.cap, Probe.cap, ← shift_query hs, ← Probe.shift_tap, Probe.len_shift, Probe.len_shift, add_sub_add_right_eq_sub]
theorem has_shift_query {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔ (W.shift (-a)).Has (L.query I S 0 (c + -a) s) x := by
  rw [← World.has_shift (a := -a), shift_query hs, add_neg_cancel]
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

-- OAI.NumberTheory.Beal.Bose.Coordinate
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {S : Shape} {s t : ℝ} {a c : Plane}
open Real
theorem score_mul {u v : B} (hu : L.av u = exp (-s)) (hv : L.av v = exp (-t)) :
    L.av (u * v) = exp (-(s+t)) := by
  rw [map_mul, hu, hv, ← exp_add]
  congr 1
  ring
theorem score_pow {u : B} (hu : L.av u = exp (-s)) (m : ℕ) :
    L.av (u ^ m) = exp (-(m*s)) := by
  rw [map_pow, hu, ← mul_neg, exp_nat_mul]
variable [Costs]
section
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)}
theorem realizes_scalar (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → L.R i} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, X i → L.S i} (hx : ∀ᶠ i in U B, ∀ z, L.π i (x i z) = f i z) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes (fun i =>
      (Leg.power L.lab (fun z => u * (x i z).val)).atSite c) :=
  (realizes_weighted hs hu hf hx).congr (.of_forall fun _ => by rw [weighted_id])
theorem realizes_select (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (fun z => select S (f i z))).atSite c) :=
  realizes_weighted hs hu hf (.of_forall fun _ _ => π_select ..)
theorem read_coord [Fintype S.D] (hs : 0 ≤ s)
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A) =
      Finset.univ.sup (fun d =>
        (L.ask I 0 c (S.w d * s)).read (fun i z => S.coord (f i z) d)) := by
  refine eq_of_realizes (realizes_select hs (av_scl L s) hf)
    (Read.realizes_finset_sup (fun d _ => realizes_scalar (by positivity)
      (score_pow (av_scl L s) _) ?_
      (x := fun i z => S.coord (select S (f i z)) d) ?_)) ?_
  · exact hf.mono fun _ hi => hi.post (fun x => S.coord x d)
  · exact .of_forall fun _ _ => by rw [← S.coord_map, π_select]
  · exact .of_forall fun _ => by rw [weighted_eq, atSite_sum]; rfl
end
theorem tap_le_ask (hs : 0 ≤ s) : Probe.tap a ≤ L.ask I a c s :=
  tap_le_query (S := Shape.id) hs
private theorem has_coord_zero {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S 0 c s) x ↔
      ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  let := Fintype.ofFinite S.D
  let A (i) := Env.atom I (S.X (L.R i))
  have h (hx : W.Assigns A x) :
      W.Has (L.query I S 0 c s) x ↔
        ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
    have e : W.Has (L.query I S 0 c s) x ↔ W.Sees (test (L.query I S 0 c s)) x := by
      rw [test, World.sees_read etype, and_iff_right hx]
      rfl
    rw [e, test, read_coord hs etype, World.sees_finset_sup, and_iff_right hx]
    refine forall_congr' fun d => ?_
    rw [imp_iff_right (Finset.mem_univ _), World.sees_read etype, and_iff_right hx]
    rfl
  constructor
  · intro hx
    have ha := World.has_tap.mp (hx.mono (tap_le_query hs))
    exact (h (World.assigns_atom.mpr ha)).mp hx
  · intro hx
    have ha (d) := World.has_tap.mp ((hx d).mono (tap_le_ask (by positivity)))
    refine (h (World.assigns_atom.mpr ?_)).mpr hx
    have ht : W.Typed I (fun i z => S.coord (x i z)) :=
      World.typed_pi.mpr fun d => (ha d).1
    have hu : W.At 0 (fun i z => S.coord (x i z)) :=
      World.at_pi.mpr fun d => (ha d).2
    constructor
    · simpa using ht.map (fun _ => S.coord.symm)
    · simpa using hu.map (fun _ => S.coord.symm)
theorem has_query_coord {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  rw [has_shift_query hs, has_coord_zero hs]
  exact forall_congr' fun d =>
    (has_shift_query (S := Shape.id) (show 0 ≤ (S.w d : ℝ) * s by positivity)).symm
section
omit [Costs]
variable {ι : Type} {u : Ultrafilter ι} {K : Series u}
variable {X Y : ι → Type}
theorem iso_atom (I : Sector) (e : ∀ i, X i ≃ Y i) :
    ∀ᶠ i in u, (Env.atom I (X i)).IsIso (Env.atom I (Y i)) (e i) :=
  .of_forall fun i J x y => by simp
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
theorem len_eq_of_equiv {P : Probe K I X} {Q : Probe K I Y}
    (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (e : ∀ i, X i ≃ Y i)
    (h : ∀ (W : World K) (x : W.Val X), W.Has P x ↔ W.Has Q (fun i z => e i (x i z))) :
    P.len = Q.len := by
  rw [← cost_test hp, ← cost_test hq, ← Read.cost_comap (iso_atom I e)]
  congr 1
  rw [test, test, Read.comap_read ((iso_atom I e).mono fun _ hi => hi.local) etype]
  refine Read.ext fun W x _ => ?_
  rw [World.sees_read etype, World.sees_read etype]
  exact and_congr_right' (h W x)
end
private theorem len_coord (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S 0 c s).len = ∑ d, (L.ask I 0 c (S.w d * s)).len := by
  rw [← Probe.len_pi]
  refine len_eq_of_equiv (tap_le_query hs) ?_ (fun _ => S.coord) ?_
  · refine Probe.le_iff.mpr fun W y hy => World.has_tap.mpr ⟨hy.typed, World.at_pi.mpr ?_⟩
    intro d
    exact (World.has_tap.mp ((World.has_pi.mp hy d).mono (tap_le_ask (by positivity)))).2
  · intro W x
    rw [has_coord_zero hs, World.has_pi]
theorem cap_eq_len_query (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = (L.query I S 0 (c-a) s).len := by
  rw [← cap_shift_query hs (-a), add_neg_cancel, Probe.cap_zero, sub_eq_add_neg]
theorem cap_eq_len_ask (hs : 0 ≤ s) :
    (L.ask I a c s).cap a = (L.ask I 0 (c-a) s).len :=
  cap_eq_len_query (S := Shape.id) hs
theorem cap_query (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a := by
  rw [cap_eq_len_query hs, len_coord S hs]
  exact Finset.sum_congr rfl fun _ _ => (cap_eq_len_ask (by positivity)).symm
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

-- OAI.NumberTheory.Beal.Bose.Slice
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.BoseSlice
open Real Filter Topology
variable {m n : ℕ}
def degree (w : Fin n → Fin m) : Fin (n*m+1) :=
  ⟨∑ i, (w i).val, Nat.lt_add_one_of_le (by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (w i).isLt.le))⟩
abbrev Slice (m n : ℕ) (D : Fin (n*m+1)) :=
  {w : Fin n → Fin m // degree w = D}
theorem sum_val {D} (w : Slice m n D) :
    ∑ i, (w.val i).val = D.val :=
  congrArg Fin.val w.property
theorem descent {D} {v w : Slice m n D} (h : v ≠ w) :
    ∃ i, v.val i < w.val i := by
  by_contra! hn
  have e := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ =>
    (Fin.le_def.mp (hn i))).mp ((sum_val w).trans (sum_val v).symm)
  exact h.symm (Subtype.ext (funext fun i => Fin.ext (e i (Finset.mem_univ _))))
private theorem slow (a : ℝ) (h : ∀ n : ℕ, a^n ≤ n*m + (1 : ℝ)) : a ≤ 1 := by
  by_contra! ha
  have h0 : Tendsto (fun n : ℕ => (n*m+1) / a^n) atTop (𝓝 0) := by
    have c := (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).mul_const (m : ℝ)
    simpa only [add_div, div_mul_eq_mul_div, pow_one, pow_zero, zero_mul, add_zero]
      using c.add (tendsto_pow_const_div_const_pow_of_one_lt 0 ha)
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' h0 fun n =>
    (one_le_div (pow_pos (zero_lt_one.trans ha) n)).mpr (h n))
private theorem expansion (n : ℕ) (s d : ℝ) :
    (∑ j : Fin m, exp (-((j.val : ℝ) * s) / d)) ^ n =
      ∑ D, Nat.card (Slice m n D) * exp (-((D.val : ℝ) * s) / d) := by
  have e := Fintype.prod_sum (fun (_ : Fin n) (j : Fin m) =>
    exp (-((j.val : ℝ) * s) / d))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [e, ← Fintype.sum_fiberwise degree]
  refine Finset.sum_congr rfl fun D _ => ?_
  let p := exp (-((D.val : ℝ) * s) / d)
  calc
    _ = ∑ _ : Slice m n D, p := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← exp_sum]
      simp only [p, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib,
        ← Nat.cast_sum, sum_val]
    _ = Nat.card (Slice m n D) * p := by simp [Nat.card_eq_fintype_card]
theorem lower {d s t : ℝ} (hd : 0 < d) (hs : 0 < s) (hm : 0 < m)
    (h : ∀ (n : ℕ) (D) [Nonempty (Slice m n D)],
      d * log (Nat.card (Slice m n D)) ≤ n*t + D.val*s) :
    boseCost d s - boseCost d (m*s) ≤ t := by
  have := NeZero.mk hm.ne'
  rw [boseCost_sub_nat hd.le hs hm, ← Fin.sum_univ_eq_sum_range, mul_comm d,
    ← le_div_iff₀ hd, log_le_iff_le_exp (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty),
    ← div_le_one (exp_pos _)]
  apply slow (m := m)
  intro n
  rw [div_pow, expansion, div_le_iff₀ (pow_pos (exp_pos _) _), ← exp_nat_mul]
  calc
    _ ≤ ∑ _ : Fin (n*m+1), exp (n * (t / d)) := by
      refine Finset.sum_le_sum fun D _ => ?_
      rcases isEmpty_or_nonempty (Slice m n D) with hempty | hne
      · rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
        exact (exp_pos _).le
      · have hc : (0 : ℝ) < Nat.card (Slice m n D) := by exact_mod_cast Nat.card_pos
        rw [← log_le_iff_le_exp (mul_pos hc (exp_pos _)),
          log_mul hc.ne' (exp_pos _).ne', log_exp, ← mul_div_assoc, ← le_sub_iff_add_le,
          ← sub_div, le_div_iff₀ hd, sub_neg_eq_add, mul_comm _ d]
        exact h n D
    _ = _ := by simp
end OAI.NumberTheory.Beal.BoseSlice
end
end
end

-- OAI.NumberTheory.Beal.Bose.Newton
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.BoseSlice
open Cone Finset Real
variable {L : PriceModel} {X D : Type} {M : Leg L X}
variable {s : ℝ}
private theorem rescue_of_spikes [Costs] [Finite X] (c : Plane)
    (h : ∀ w : X, ∃ g ∈ M.space, L.av (g w) = exp (-s) ∧ ∀ v ≠ w, g v = 0) :
    (Body.tap L c id).FrameLE (M.atSite c) s := by
  choose g hg hnorm hzero using h
  have hne (w : X) : g w w ≠ 0 := L.av.pos_iff.mp (by rw [hnorm]; positivity)
  rw [← Leg.tap_atSite]
  suffices hp : ∀ f ∈ (Leg.tap L (id : X → X)).space, L.scl s • f ∈ M.space by
    simpa using Costs.leg_discount c _ (L.scl_ne_zero s) hp
  intro f hf
  let a (w : X) := (L.scl s / g w w) * f w
  have ha (w : X) : L.av (a w) ≤ 1 := by
    simpa [a, hnorm, map_div₀] using (L.mem_int.mp ((Leg.mem_tap.mp hf).1 w))
  let := Fintype.ofFinite X
  have eq : L.scl s • f = ∑ w, a w • g w := by
    funext v
    rw [Finset.sum_apply, sum_eq_single v]
    · simp only [Pi.smul_apply, smul_eq_mul, a]
      rw [mul_right_comm _ (f v) (g v v), div_mul_cancel₀ _ (hne v)]
    · intro w _ hw
      rw [Pi.smul_apply, hzero w v hw.symm, smul_zero]
    · simp
  rw [eq]
  exact M.space.sum_mem (fun w _ => L.smul_mem (ha w) (hg w))
variable {u : L.K}
private theorem spike (hM : M.Closed) (w : X) [Fintype D]
    (hu : L.av u = exp (-s))
    (t : D → X → L.K)
    (ht : ∀ d, u • t d ∈ M.space)
    (hnorm : ∀ d, L.av (t d w) = 1)
    (hk : ∀ v ≠ w, ∃ d, t d v = 0) :
    ∃ g ∈ M.space, L.av (g w) = exp (-(Fintype.card D * s)) ∧ ∀ v ≠ w, g v = 0 := by
  refine ⟨∏ d, u • t d, hM.subring.prod_mem (fun d _ => ht d), ?_, ?_⟩
  · rw [show (∏ d, u • t d) w = ∏ d, (u • t d) w from map_prod (Pi.evalRingHom (fun _ : X => L.K) w) (fun d => u • t d) univ, map_prod]
    simp [hnorm, hu, ← exp_nat_mul]
  · intro v hv
    obtain ⟨d, hd⟩ := hk v hv
    rw [show (∏ d, u • t d) v = ∏ d, (u • t d) v from map_prod (Pi.evalRingHom (fun _ : X => L.K) v) (fun d => u • t d) univ]
    exact prod_eq_zero (mem_univ d) (by simp [hd])
private theorem factor_mem {y : X → L.K} (hy : u • y ∈ M.space)
    {z : L.K} (hz : L.av (u*z) ≤ 1) :
    u • (fun v => y v - z) ∈ M.space := by
  change u • (y - fun _ => z) ∈ _
  rw [smul_sub]
  exact M.space.sub_mem hy (M.const_mem _ hz)
private theorem int_mul (hs : 0 ≤ s) (hu : L.av u = exp (-s))
    {z : L.K} (hz : L.av z ≤ 1) : L.av (u*z) ≤ 1 := by
  rw [map_mul, hu]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (by simpa using hs)).trans hz
variable [Costs]
private theorem rescue_label_id [Finite X] (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : X → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c id).FrameLE ((Leg.power L (u • x)).atSite c)
      (((Nat.card X : ℝ) - 1) * s) := by
  apply rescue_of_spikes
  intro w
  classical
  let := Fintype.ofFinite X
  have : Nonempty X := ⟨w⟩
  have eq : (Nat.card X : ℝ) - 1 = Fintype.card {v // v ≠ w} := by
    simp [Fintype.card_subtype_compl, Nat.card_eq_fintype_card,
      Nat.cast_sub (show 1 ≤ Fintype.card X from Fintype.card_pos)]
  rw [eq]
  have mem := Leg.mem_power (f := u • x) (fun i => int_mul hs hu (hx i))
  exact spike (Leg.closed_power ..) w hu (fun (i : {v // v ≠ w}) v => x v - x i.val)
    (fun i => factor_mem mem (int_mul hs hu (hx i.val)))
    (fun i => hsep i.property.symm)
    (fun v hv => ⟨⟨v,hv⟩, sub_self _⟩)
theorem rescue_label [Finite X] {Y : Type} [Finite Y] (c : Plane) (f : X → Y)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Y → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c f).FrameLE ((Leg.power L (fun z => u * x (f z))).atSite c)
      (((Nat.card Y : ℝ) - 1) * s) := by
  have h := (rescue_label_id c hs hu hx hsep).comap f
  rw [Leg.comap_atSite, Leg.comap_power (f := u • x) (fun i => int_mul hs hu (hx i)), Body.comap_tap] at h
  exact h
omit [Costs] in
theorem atSite_sum {α : Type*} (t : Finset α) (f : α → Leg L X) (c : Plane) :
    (∑ i ∈ t, f i).atSite c = ∑ i ∈ t, (f i).atSite c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]
variable {m n : ℕ}
theorem rescue_slice (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Fin m → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1)
    (k : Fin (n*m+1)) :
    (Body.tap L c id).FrameLE
      (∑ i, (Leg.power L (fun v : Slice m n k => u * x (v.val i))).atSite c)
      (k.val * s) := by
  let y (i) (v : Slice m n k) := x (v.val i)
  let M := ∑ i, Leg.power L (u • y i)
  rw [← atSite_sum]
  apply rescue_of_spikes (M := M)
  intro w
  have mem (i) : u • y i ∈ M.space := by
    have h : Leg.power L (u • y i) ≤ M :=
      single_le_sum (f := fun j => Leg.power L (u • y j)) (by simp) (mem_univ i)
    exact h (Leg.mem_power (fun v => int_mul hs hu (hx (v.val i))))
  have hclosed : M.Closed := Leg.Closed.sum (fun _ _ => Leg.closed_power ..)
  let J := Σ i, Fin (w.val i).val
  have eq : Fintype.card J = k.val := by simp [J, sum_val]
  let lab (j : J) : Fin m := ⟨j.2.val, j.2.isLt.trans (w.val j.1).isLt⟩
  rw [← eq]
  refine spike hclosed w hu (fun j v => y j.1 v - x (lab j))
    (fun j => factor_mem (mem j.1) (int_mul hs hu (hx (lab j)))) ?_ ?_
  · intro j
    exact hsep (Fin.ne_of_gt j.2.isLt)
  · intro v hv
    obtain ⟨i, hi⟩ := descent hv
    exact ⟨⟨i, ⟨_, hi⟩⟩, sub_self _⟩
end OAI.NumberTheory.Beal.BoseSlice
end
end
end

-- OAI.NumberTheory.Beal.Bose.Laws
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable [Costs] {L : LocalModel B p} {I : Sector} {S T V : Shape} {a c d : Plane}
variable {s s' t : ℝ}
section Pull
theorem pull_query_scale {k : ℝ} {u : B} (hs : 0 ≤ s)
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k) := by
  have hk0 : 0 ≤ k := by simpa [hk] using L.av_le_one hu
  have ht := add_nonneg hs hk0
  apply eq_of_shift (a := -a)
  rw [Probe.shift_pull, shift_query hs, shift_query ht, add_neg_cancel]
  refine eq_of_test (Probe.tap_le_pull _ _ _) (tap_le_query ht) ?_
  rw [test_pull]
  refine eq_of_realizes
    (realizes_weighted hs (av_scl L s) etype
      (x := fun i x => S.scale (approxStage L i u) (select S x)) ?_)
    (realizes_select ht (score_mul (av_scl L s) hk) etype) ?_
  · filter_upwards [L.eventually_mem_S hu] with i hi x
    rw [S.map_scale, π_select, π_approxStage hi]
  · filter_upwards [L.eventually_mem_S hu] with i hi
    rw [weighted_scale, approxStage_val hi]
    rfl
variable {m n : ℕ}
private theorem realizes_unary (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (test ((L.query I T 0 c (n*s)).pull 0 (fun _ => g.f))).Realizes
      (fun _ => (weighted T (L.lab.scl s ^ n) (fun x => g.f (select S x))).atSite c) := by
  rw [test_pull]
  refine realizes_weighted (by positivity) (score_pow (av_scl L s) n) etype ?_
  exact .of_forall fun i x => by rw [g.map_f, π_select]
theorem pull_query_unary_le (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s) := by
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (tap_le_query hm) ((realizes_unary g hs).le
    (realizes_select hm (score_pow (av_scl L s) m) etype) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (weighted_unary_le g (int_scl L hs) _) _
theorem pull_query_unary {g : Shape.Unary m n S T} (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s) := by
  refine le_antisymm (pull_query_unary_le g hs) ?_
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (Probe.tap_le_pull _ _ _) ((realizes_select hm
    (score_pow (av_scl L s) m) etype).le (realizes_unary g hs) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (le_weighted_unary hg _ _) _
end Pull
private theorem read_bilin (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((L.query I V 0 c (s+t)).read (fun _ z => g.f z.1 z.2) :
      Test L.series I (fun i => S.X (L.R i) × T.X (L.R i))) ≤
        (L.query I S 0 c s).read (fun _ => Prod.fst) ⊔
        (L.query I T 0 c t).read (fun _ => Prod.snd) := by
  refine (realizes_weighted (add_nonneg hs ht) (score_mul (av_scl L s) (av_scl L t)) etype
    (x := fun _ z => g.f (select S z.1) (select T z.2)) ?_).le
      ((realizes_select hs (av_scl L s) etype).sup (realizes_select ht (av_scl L t) etype)) ?_
  · exact .of_forall fun i z => by rw [g.map_f, π_select, π_select]
  · refine .of_forall fun i => ?_
    rw [← Leg.atSite_add]
    exact Leg.atSite_mono (weighted_bilin_le g (int_scl L hs) (int_scl L ht) _ _) _
theorem has_query_bilin {W : World L.series} {x y}
    (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : W.Has (L.query I S a c s) x)
    (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z)) := by
  rw [has_shift_query hs] at hx
  rw [has_shift_query ht] at hy
  rw [has_shift_query (add_nonneg hs ht)]
  have ha := World.assigns_atom.mpr ⟨hx.typed.pair hy.typed,
    (World.has_tap.mp (hx.mono (tap_le_query hs))).2.pair
    (World.has_tap.mp (hy.mono (tap_le_query ht))).2⟩
  have h := Read.le_iff.mp (read_bilin (I := I) (c := c + -a) g hs ht)
    (W.shift (-a)) (fun i z => (x i z, y i z))
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype] at h
  exact (h ⟨⟨ha, hx⟩, ha, hy⟩).2
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → L.R i}
omit [Costs] in
theorem select_id {i : ι B} (x : L.R i) :
    (select Shape.id x).val = L.lift i x := coord_select Shape.id x ()
theorem realizes_ask_lift (hs : 0 ≤ s) (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => L.lab.scl s * L.lift i (f i z))).atSite c) :=
  (realizes_select (S := Shape.id) hs (av_scl L s) hf).congr
    (.of_forall fun _ => by rw [weighted_id]; simp_rw [select_id])
omit [Costs] in
theorem mix_nonneg (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1-t)*s + t*s' := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs) (mul_nonneg ht.1 hs')
theorem interp_ask (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    Read.Interp t ((L.ask I 0 c s).read f : Read L.series A) ((L.ask I 0 d s').read f)
      ((L.ask I 0 ((1-t) • c + t • d) ((1-t)*s + t*s')).read f) := by
  have hm := mix_nonneg hs hs' ht
  refine Read.interp_of_slide (realizes_ask_lift hs hf) (realizes_ask_lift hs' hf)
    (realizes_ask_lift hm hf) (.of_forall fun i => ?_)
  have hb {r} (hr : 0 ≤ r) (z) : L.lab.av (L.lift i (f i z)) ≤ Real.exp r :=
    (L.lift_av _).trans (Real.one_le_exp_iff.mpr hr)
  exact Body.slide_power_scl (L := L.lab) (f := fun z => L.lift i (f i z))
    rfl rfl (hb hs) (hb hs') (hb hm)
private theorem interp_test (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp t (test (L.query I S 0 c s)) (test (L.query I S 0 d s'))
      (test (L.query I S 0 ((1-t) • c + t • d) ((1-t)*s + t*s'))) := by
  let := Fintype.ofFinite S.D
  unfold test
  rw [read_coord hs etype, read_coord hs' etype, read_coord (mix_nonneg hs hs' ht) etype]
  refine Read.interp_finset_sup (fun j _ => ?_)
  have eq (w : ℝ) : w*((1-t)*s + t*s') = (1-t)*(w*s) + t*(w*s') := by ring
  rw [eq]
  exact interp_ask (by positivity) (by positivity) ht etype
theorem query_interp (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s' := by
  have eq : (1-t) • c + t • d + -a = (1-t) • (c + -a) + t • (d + -a) := by
    rw [smul_add, smul_add t d, add_add_add_comm _ ((1-t) • -a), ← add_smul,
      sub_add_cancel, one_smul]
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query (mix_nonneg hs hs' ht),
    Probe.shift_sup, shift_query hs, shift_query hs', add_neg_cancel, eq]
  refine le_of_test ((tap_le_query hs).trans le_sup_left) ?_
  rw [test_sup]
  exact (interp_test hs hs' ht).le_sup ht
theorem ub_tap_read_ask {Y : Type} [Finite Y]
    {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, Y → L.R i}
    (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
    (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s)) := by
  rw [← Asymptotic.mk_const]
  refine (Read.realizes_tap ..).ub (realizes_query_body (S := Shape.id) hs
    (hf.mono fun i hi => hi.post (x i))) (d := fun _ => ((Nat.card Y : ℝ) - 1) * s) ?_
  filter_upwards [hx] with i hi
  rw [comap_queryBody hs, weighted_id]
  simp_rw [Function.comp_apply, select_id]
  exact (BoseSlice.rescue_label (L := L.lab) c (f i) hs (L.lab.av_scl s)
    (x := fun y => L.lift i (x i y)) (fun _ => L.lift_av _) hi).sandwich le_rfl
      (le_add_of_nonneg_left (Body.nonneg _))
theorem queryLaws (L : LocalModel B p) : L.QueryLaws where
  shift_query := shift_query
  res_query := res_query
  tap_le_query := tap_le_query
  query_le_taps := query_le_taps
  query_floor := query_floor
  query_mono := query_mono
  query_interp := query_interp
  pull_query_scale := pull_query_scale
  pull_query_unary_le := pull_query_unary_le
  pull_query_unary := pull_query_unary
  has_query_coord := has_query_coord
  has_query_bilin := has_query_bilin
  cap_query := cap_query
  realizes_read_ask := realizes_read_ask
  realizes_tap_sup_read_ask := realizes_tap_sup_read_ask
  ub_tap_read_ask := ub_tap_read_ask
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

-- OAI.NumberTheory.Beal.Bose.Angular
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone Filter MeasureTheory Topology
def Angular (f : Sector → ℝ) : Prop :=
  ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K
theorem Angular.sub {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I - g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel
theorem Angular.add {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I + g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel
theorem Angular.mul {f : Sector → ℝ} (hf : Angular f) (c : ℝ) :
    Angular (fun I => c * f I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, mul_add]
theorem angular_mass : Angular Sector.mass := by
  intro I J K h
  have e : J ⊔ K = I :=
    le_antisymm (sup_le h.left_le h.right_le)
      (Sector.le_iff.mpr (by simp; exact ⟨.inl h.1.ge, .inr h.2.2.ge⟩))
  rw [← e]
  exact Sector.mass_add h.2.1
theorem eventually_split (I : Sector) :
    ∀ᶠ D in (atTop : Filter Sector),
      ∃ J K E, D.Split J E ∧ E.Split I K := by
  let D₀ : Sector := ⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩
  filter_upwards [eventually_ge_atTop D₀] with D h
  have h₁ : D.lo < I.lo := lt_of_le_of_lt (Sector.le_iff.mp h).1 (sub_lt_self _ one_pos)
  have h₂ : I.hi < D.hi := lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (Sector.le_iff.mp h).2
  exact ⟨⟨_,_,h₁⟩, ⟨_,_,h₂⟩, ⟨_,_,I.lt.trans h₂⟩, ⟨rfl,rfl,rfl⟩, rfl,rfl,rfl⟩
theorem Angular.le_of_tendsto {f g : Sector → ℝ} (hf : Angular f)
    (hf0 : ∀ I, 0 ≤ f I) (hg : ∀ I, f I ≤ g I) {b : ℝ}
    (h : Tendsto g atTop (𝓝 b)) (I : Sector) : f I ≤ b := by
  apply ge_of_tendsto h
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  calc
    f I ≤ f J + (f I + f K) := by linarith [hf0 J, hf0 K]
    _ = f D := by rw [hf h₁, hf h₂]
    _ ≤ g D := hg D
theorem tends_mass : Tendsto Sector.mass atTop (𝓝 1) := by
  let J (n : ℕ) : Sector := ⟨-(n+1), n+1, by linarith⟩
  have hm : Monotone (fun n => (J n : Set ℝ)) := by
    intro n m h
    change J n ≤ J m
    rw [Sector.le_iff]
    dsimp only [J]
    constructor <;> gcongr
  have hu : ⋃ n, (J n : Set ℝ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, Sector.mem_iff.mpr ?_⟩
    simp only [J]
    constructor <;> linarith [(abs_lt.mp hn).1, (abs_lt.mp hn).2]
  have h := tendsto_measure_iUnion_atTop (μ := slopeVol) hm
  rw [hu, measure_univ] at h
  have h' : Tendsto (fun n => (J n).mass) atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal (by simp)).comp h
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := (h'.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (J n)] with I hI using
      lt_of_lt_of_le hn (Sector.mass_mono hI)
  · intro a ha
    exact .of_forall fun I => lt_of_le_of_lt I.mass_le_one ha
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

-- OAI.NumberTheory.Beal.Bose.RadialBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl
open Cone ProbeCalculus Profile Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
abbrev radial (I : Sector) (h s : ℝ) := L.ask I 0 (up h) s
abbrev request (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : Test L.series I X :=
  (radial L I h s).read f
def testPrice (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : ℝ :=
  Asymptotic.st (request L I f h s).cost
variable [Costs] {h s : ℝ}
section
variable (I : Sector)
theorem radial_of_nonpos (hh : h ≤ 0) (hs : 0 ≤ s) :
    radial L I h s = Probe.tap 0 := by
  refine le_antisymm ?_ (tap_le_ask hs)
  have hle := query_le_taps (L := L) (I := I) (S := Shape.id) (a := 0) (c := up h) hs
  exact hle.trans (sup_le le_rfl (Probe.tap_mono (by simp [hh])))
theorem request_of_nonpos (f : ∀ i, X i → L.R i) (hh : h ≤ 0) (hs : 0 ≤ s) :
    request L I f h s = ⊥ := by
  rw [request, radial_of_nonpos _ _ hh hs, Probe.read_tap etype, Read.tap_zero]
theorem len_le (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len ≤ Asymptotic.const (U B) (boseCost h s) := by
  rcases le_total h 0 with hh|hh
  · rw [radial_of_nonpos _ _ hh hs.le, Probe.len_tap_zero, boseCost_of_nonpos hh, map_zero]
  rw [← cost_test (tap_le_ask hs.le)]
  have hub : (test (radial L I h s)).UB (Read.tap 0 (fun _ => id))
      (Asymptotic.const (U B) (boseCost h s)) := by
    rw [← Asymptotic.mk_const]
    refine ((realizes_ask_lift hs.le etype).add_tap_zero (fun _ => id)).ub
      (Read.realizes_tap ..) (.of_forall fun i => ?_)
    have hd : dist (0 : Plane) (up h) = h := by simp [up, abs_of_nonneg hh]
    rw [← congrArg (fun d => boseCost d s) hd]
    refine Body.wire_power (L := L.lab) (by simp) hs (fun z => ?_) 0 (up h)
    rw [map_mul, PriceModel.av_scl]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (L.lift_av z)
  simpa using hub.cost
theorem len_radial (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len = Asymptotic.const (U B) (L.pot I h s) := by
  rw [pot, Probe.cap_zero]
  refine (Asymptotic.const_st_of_nonneg ?_ (len_le L I h hs)).symm
  rw [← Probe.cap_zero]
  exact Probe.cap_nonneg (tap_le_ask hs.le)
theorem pot_le (h : ℝ) (hs : 0 < s) : L.pot I h s ≤ boseCost h s := by
  have ht := len_le L I h hs
  rwa [len_radial _ _ h hs, Asymptotic.const_le] at ht
theorem cap_ask_eq (a : Plane) (h : ℝ) (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a = Asymptotic.const (U B) (L.pot I h s) := by
  rw [cap_eq_len_ask hs.le, add_sub_cancel_left]
  exact len_radial _ _ _ hs
variable (f : ∀ i, X i → L.R i)
theorem request_ub (h : ℝ) (hs : 0 < s) :
    (request L I f h s).UB ⊥ (Asymptotic.const (U B) (L.pot I h s)) := by
  rw [← len_radial _ _ _ hs, ← Probe.cap_zero,
    ← Probe.defect_tap_right (tap_le_ask hs.le)]
  exact Probe.read_ub_bot etype _
theorem cost_request_le (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost ≤ Asymptotic.const (U B) (L.pot I h s) := by
  simpa using (request_ub L I f h hs).cost
theorem cost_request (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost = Asymptotic.const (U B) (testPrice L I f h s) :=
  (Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) (cost_request_le L I f h hs)).symm
theorem testPrice_le (h : ℝ) (hs : 0 < s) : testPrice L I f h s ≤ L.pot I h s := by
  have ht := cost_request_le L I f h hs
  rwa [cost_request _ _ _ h hs, Asymptotic.const_le] at ht
theorem testPrice_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ testPrice L I f h s := by
  rw [← Asymptotic.const_nonneg (u := U B), ← cost_request _ _ _ _ hs]
  exact Read.cost_nonneg _
theorem testPrice_id (h : ℝ) (hs : 0 ≤ s) :
    testPrice L I (fun _ => id) h s = L.pot I h s :=
  congrArg Asymptotic.st ((cost_test (tap_le_ask hs)).trans (Probe.cap_zero _).symm)
theorem pot_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le]
  exact testPrice_nonneg _ _ _ _ hs
theorem pot_of_nonpos (hh : h ≤ 0) (hs : 0 < s) : L.pot I h s = 0 :=
  le_antisymm ((pot_le _ _ _ hs).trans_eq (boseCost_of_nonpos hh _))
    (pot_nonneg _ _ _ hs)
theorem pot_anti (h : ℝ) {t} (hs : 0 < s) (ht : s ≤ t) :
    L.pot I h t ≤ L.pot I h s := by
  rw [← Asymptotic.const_le (u := U B), ← len_radial _ _ _ hs, ← len_radial _ _ _ (hs.trans_le ht)]
  exact Probe.len_mono (query_mono (S := Shape.id) hs.le ht (fun _ _ => le_rfl))
variable {t : ℝ}
theorem testPrice_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    testPrice L I f (t*h) (t*s) ≤ t * testPrice L I f h s := by
  have hb : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le, ht1⟩
  have hh : Read.Interp t (request L I f 0 0) (request L I f h s)
      (request L I f (t*h) (t*s)) := by
    simpa [request, radial, up_mul] using interp_ask (L := L) (I := I)
      (c := up 0) (d := up h) (f := f) (le_refl 0) hs.le hb etype
  have ha := hh.cost hb
  rwa [request_of_nonpos _ _ _ le_rfl le_rfl, Read.cost_bot, smul_zero, zero_add,
    cost_request _ _ _ _ (mul_pos ht hs), cost_request _ _ _ _ hs,
    ← Asymptotic.const_mul, Asymptotic.const_le] at ha
theorem pot_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) ≤ t * L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le, ← testPrice_id _ _ _ (mul_pos ht hs).le]
  exact testPrice_scale_le _ _ _ _ hs ht ht1
theorem pot_convex (h k : ℝ) (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.pot I ((1-t)*h+t*k) s ≤ (1-t)*L.pot I h s + t*L.pot I k s := by
  have hh := (interp_ask (L := L) (I := I) (c := up h) (d := up k)
    (f := fun _ => id) hs.le hs.le ht etype).cost ht
  rw [← up_mul, ← up_mul, ← up_add, show (1-t)*s+t*s=s by ring] at hh
  have eq (x : ℝ) : ((L.ask I 0 (up x) s).read (fun _ => id) : Test _ I L.R).cost =
      Asymptotic.const (U B) (L.pot I x s) :=
    (cost_test (tap_le_ask hs.le)).trans (len_radial _ _ _ hs)
  rwa [eq, eq, eq, ← Asymptotic.const_mul, ← Asymptotic.const_mul, ← map_add, Asymptotic.const_le] at hh
end
variable {I J : Sector}
theorem res_radial (h : ℝ) (hs : 0 ≤ s) (hj : J ≤ I) :
    (radial L I h s).res J = radial L J h s :=
  res_query hs hj
theorem angular_pot (h : ℝ) (hs : 0 < s) :
    Angular (fun I => L.pot I h s) := by
  intro I J K hI
  have he := (radial L I h s).len_split hI
  rw [res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_radial _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he
theorem partition_pot {a} (hp : I.Partition a) (h : ℝ) (hs : 0 < s) :
    L.pot I h s = ∑ J ∈ a, L.pot J h s := by
  rw [← Asymptotic.const_inj (u := U B), ← len_radial _ _ _ hs, Probe.len_partition _ hp, map_sum]
  exact Finset.sum_congr rfl fun _ hj => by
    rw [res_radial _ _ hs.le (hp.le hj), len_radial _ _ _ hs]
variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable (f : ∀ i, G i →+ L.R i)
theorem len_pull (I : Sector) (h : ℝ) (hs : 0 < s) :
    ((radial L I h s).pull 0 f).len = Asymptotic.const (U B) (testPrice L I (fun i => f i) h s) := by
  rw [← cost_test (Probe.tap_le_pull _ _ _), test_pull]
  exact cost_request _ _ _ _ hs
theorem angular_testPrice (h : ℝ) (hs : 0 < s) :
    Angular (fun I => testPrice L I (fun i => f i) h s) := by
  intro I J K hI
  have he := ((radial L I h s).pull 0 f).len_split hI
  rw [Probe.res_pull _ _ _ hI.left_le, Probe.res_pull _ _ _ hI.right_le,
    res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_pull _ _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he
theorem request_ub_of_range {g : ∀ i, X i → L.R i}
    (hg : ∀ᶠ i in U B, ∀ z, g i z ∈ Set.range (f i)) (h : ℝ) (hs : 0 < s) :
    (request L I g h s).UB ⊥ (Asymptotic.const (U B) (testPrice L I (fun i => f i) h s)) := by
  let x (i z) := Classical.epsilon (fun w => f i w = g i z)
  have hx : ∀ᶠ i in U B, g i = (fun z => f i (x i z)) :=
    hg.mono fun i hi => funext fun z => (Classical.epsilon_spec (hi z)).symm
  rw [request, Probe.read_congr etype hx, ← read_pull _ _ etype,
    ← len_pull _ _ _ _ hs, ← Probe.cap_zero, ← Probe.defect_tap_right (Probe.tap_le_pull _ _ _)]
  exact Probe.read_ub_bot etype _
omit [Costs] in
theorem cost_tap {Y : Type} [Finite Y] [Nonempty Y] (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Test L.series I (fun _ => Y)).cost =
      Asymptotic.const (U B) (I.mass*h*Real.log (Nat.card Y)) := by
  rw [Read.cost_tap_atom]
  simp [hh, Asymptotic.mk_const]
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

-- OAI.NumberTheory.Beal.Bose.ResidueLabels
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
section split
open Finset
variable {D : Type} [Fintype D] {x : D → B} {P : Polynomial B}
private structure Good (P : Polynomial B) (x : D → B) : Prop where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : Function.Injective x
  root : ∀ i, P.eval (x i) = 0
  mem : ∀ i, x i ∈ L.O
  der : ∀ i, L.av ((derivative P).eval (x i)) = 1
namespace Good
variable {L} (h : Good L P x)
include h
private theorem split : P = ∏ i, (X - C (x i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) h.monic
    (prod_dvd_of_coprime (Pairwise.set_pairwise (pairwise_coprime_X_sub_C h.inj) _)
      (fun i _ => dvd_iff_isRoot.mpr (h.root i))) ?_
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), h.deg]
  simp
private theorem sep : Pairwise fun i j => L.av (x i - x j) = 1 := by
  intro i j hij
  classical
  have e := h.der i
  rw [h.split, ← mul_prod_erase univ _ (mem_univ i), derivative_mul] at e
  have e' : ∏ k ∈ univ.erase i, L.av (x i - x k) = 1 := by
    simpa [eval_prod] using e
  have le (k : D) : L.av (x i - x k) ≤ 1 :=
    L.av_le_one (L.O.sub_mem (h.mem i) (h.mem k))
  refine le_antisymm (le j) ?_
  rw [← e', ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  exact mul_le_of_le_one_right (L.av.nonneg _) (prod_le_one₀ (fun _ _ => L.av.nonneg _)
    (fun _ _ => le _))
private theorem close {z : B} (hz : L.av (P.eval z) < 1) :
    ∃ i, L.av (z - x i) = L.av (P.eval z) := by
  classical
  have eq : L.av (P.eval z) = ∏ i, L.av (z - x i) := by rw [h.split]; simp [eval_prod]
  rw [eq] at hz ⊢
  obtain ⟨i, hi⟩ : ∃ i, L.av (z - x i) < 1 := by
    by_contra! hn
    exact hz.not_ge (one_le_prod₀ (fun i _ => hn i))
  use i
  rw [prod_eq_single i]
  · intro j _ hji
    rw [← sub_add_sub_cancel z (x i) (x j),
      L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _) (by rwa [h.sep hji.symm]), h.sep hji.symm]
  · simp
end Good
end split
section Teich
open Seed
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)
omit [CharZero B] in
private theorem teich_integral' (i : Fin (q p n)) :
    IsIntegral ℤ (emb (teich A i)) :=
  (teich_integral A i).map emb.toIntAlgHom
omit [CharZero B] in
private theorem teich_pow' (i : Fin (q p n)) :
    emb (teich A i) ^ q p n = emb (teich A i) := by
  rw [← map_pow, teich_pow]
private theorem teich_good :
    Good L (X ^ q p n - X) (fun i : Fin (q p n) => emb (teich A i)) where
  monic := (monic_X_pow _).sub_of_left (by simpa using one_lt_q p n)
  deg := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using one_lt_q p n)]
    simp
  inj := emb.injective.comp (teich_injective A)
  root i := by simp [teich_pow']
  mem i := L.mem_O_of_isIntegral (teich_integral' emb n i)
  der i := by
    have hq : L.av (q p n : B) < 1 := by
      rw [q, Nat.cast_pow, map_pow]
      exact pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (Nat.succ_ne_zero _)
    have h := L.av_le_one (L.O.pow_mem
      (L.mem_O_of_isIntegral (teich_integral' emb n i)) (q p n - 1))
    rw [map_sub, derivative_X_pow, derivative_X, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_C, sub_eq_add_neg, L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _)]
    · simp
    · rw [map_mul, L.av.map_neg, map_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) h) hq
theorem teich_mem (i : Fin (q p n)) : emb (teich A i) ∈ L.O :=
  (L.teich_good emb n).mem i
theorem teich_sep :
    Pairwise fun i j : Fin (q p n) => L.av (emb (teich A i) - emb (teich A j)) = 1 :=
  (L.teich_good emb n).sep
private theorem teich_add_aux (i j : Fin (q p n)) :
    let z := emb (teich A i) + emb (teich A j)
    L.av (eval z (X ^ q p n - X)) ≤ L.av p.val := by
  let x : L.O := ⟨_, L.teich_mem emb n i⟩
  let y : L.O := ⟨_, L.teich_mem emb n j⟩
  have hx : x ^ q p n = x := Subtype.ext (teich_pow' emb n i)
  have hy : y ^ q p n = y := Subtype.ext (teich_pow' emb n j)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq p.property x y (n+1)
  have h : (x + y) ^ q p n - (x + y) = p.val * (x * y * r) := by
    unfold q at *
    rw [hr, hx, hy]; ring
  dsimp only
  rw [eval_sub, eval_pow, eval_X]
  change L.av ((((x + y) ^ q p n - (x + y)) : L.O) : B) ≤ _
  rw [h, Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one (x*y*r).property)
theorem teich_add (i j : Fin (q p n)) :
    ∃ k : Fin (q p n), ∃ y ∈ L.O,
      emb (teich A i) + emb (teich A j) = emb (teich A k) + p.val * y := by
  let c (i : Fin (q p n)) := emb (teich A i)
  obtain ⟨k, hk⟩ := (L.teich_good emb n).close
    (lt_of_le_of_lt (L.teich_add_aux emb n i j) L.av_p_lt)
  have hv : L.av (c i + c j - c k) ≤ L.av p.val :=
    hk.trans_le (L.teich_add_aux emb n i j)
  have ha (i : Fin (q p n)) : IsAlgebraic ℚ (c i) :=
    (teich_integral' emb n i).tower_top.isAlgebraic
  refine ⟨k, (c i + c j - c k) / p.val, L.mem_O_of_alg ?_ ?_, ?_⟩
  · rw [map_div₀]
    exact (div_le_one L.av_p_pos).mpr hv
  · rw [div_eq_mul_inv]
    exact (((ha i).add (ha j)).sub (ha k)).mul
      (isIntegral_natCast (R := ℚ) _).isAlgebraic.inv
  · rw [mul_div_cancel₀ _ (L.av.pos_iff.mp L.av_p_pos)]
    exact (add_sub_cancel (c k) _).symm
end Teich
theorem branches {m : ℕ} (hm : 0 < m) (h : L.av m = 1) :
    ∃ x : Fin m → B, (∀ i, x i ∈ L.O) ∧ (∀ i, x i ^ m = 1) ∧
      Pairwise (fun i j => L.av (x i - x j) = 1) := by
  obtain ⟨emb⟩ := L.hasQbar
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) m
  let x (i : Fin m) := emb (ζ ^ i.val)
  have hx (i : Fin m) : x i ^ m = 1 := by
    rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]
  have hx' (i : Fin m) : L.av (x i) = 1 := by
    apply (pow_left_inj₀ (L.av.nonneg _) zero_le_one hm.ne').mp
    rw [← map_pow, hx, map_one, one_pow]
  have g : Good L (X ^ m - C 1) x := {
    monic := monic_X_pow_sub_C _ hm.ne'
    deg := by rw [natDegree_X_pow_sub_C, Fintype.card_fin]
    inj := fun i j e => Fin.ext (hζ.pow_inj i.isLt j.isLt (emb.injective e))
    root := fun i => by simp [hx]
    mem := fun i => L.mem_O_of_isIntegral <| IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)
    der := fun i => by simp [derivative_X_pow, h, hx']
  }
  exact ⟨x, g.mem, hx, g.sep⟩
section
variable {m : ℕ}
structure Extn (R : Type) [AddCommGroup R] (m : ℕ) where
  X : Type
  [group : AddCommGroup X]
  [finite : Finite X]
  f : X →+ R
  Y : Type
  [finiteY : Finite Y]
  [nonemptyY : Nonempty Y]
  equiv : Fin m × Y ≃ X
  noise : Y → R
instance {R : Type} [AddCommGroup R] (T : Extn R m) : AddCommGroup T.X := T.group
instance {R : Type} [AddCommGroup R] (T : Extn R m) : Finite T.X := T.finite
instance {R : Type} [AddCommGroup R] (T : Extn R m) : Finite T.Y := T.finiteY
instance {R : Type} [AddCommGroup R] (T : Extn R m) : Nonempty T.Y := T.nonemptyY
instance (R : Type) [AddCommGroup R] [NeZero m] : Nonempty (Extn R m) :=
  ⟨{ X := Fin m
     f := 0
     Y := Unit
     equiv := Equiv.prodPUnit _
     noise := fun _ => 0 }⟩
private theorem extn_aux {i : ι B} {c : Fin m → L.R i}
    {Z : AddSubgroup (L.R i)} (hz : ∃ j, c j = 0)
    (hadd : ∀ x y, ∃ z, c x + c y - c z ∈ Z)
    (hinj : Pairwise (fun x y => c x - c y ∉ Z))
    (g : Z → L.R i) (hg : ∀ z, p.val * g z = z) :
    ∃ e : Extn (L.R i) m, (∀ j, c j ∈ Set.range e.f) ∧
      ∀ j y, e.f (e.equiv (j, y)) = c j + p.val * e.noise y := by
  let r : Fin m × Z → L.R i := fun p => c p.1 + p.2
  have hr : Function.Injective r := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change c x + a = c y + b at h
    have : x = y := by
      by_contra ne
      apply hinj ne
      rw [show c x - c y = b.val - a.val by rw [← add_sub_cancel_right (c x) a.val, h]; abel]
      exact Z.sub_mem b.property a.property
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  let H : AddSubmonoid (L.R i) := {
    carrier := Set.range r
    zero_mem' := by obtain ⟨j,h⟩ := hz; exact ⟨(j,0), by simp [r,h]⟩, add_mem' := by
      rintro _ _ ⟨⟨x,a⟩,rfl⟩ ⟨⟨y,b⟩,rfl⟩
      obtain ⟨z,h⟩ := hadd x y
      exact ⟨(z,(⟨_,h⟩ : Z) + a + b), by simp [r]; abel⟩
  }
  let G : AddSubgroup (L.R i) := {
    H with
    neg_mem' := by
      intro a ha
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective
        (add_right_injective (⟨a,ha⟩ : H)) 0
      have e : a + (b : L.R i) = 0 := congrArg Subtype.val hb
      rw [neg_eq_of_add_eq_zero_right e]
      exact b.property
  }
  refine ⟨{ X := G, f := G.subtype, Y := Z, equiv := Equiv.ofInjective r hr, noise := g }, ?_,
    fun j y => (congrArg (c j + ·) (hg y)).symm⟩
  intro j
  exact ⟨⟨c j, ⟨(j,0), by simp [r]⟩⟩, rfl⟩
theorem not_red_sub_mem_p {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.red i x - L.red i y ∉ (AddMonoidHom.mulLeft (p.val : L.R i)).range := by
  rintro ⟨z,hz⟩
  have hmul := L.red_mul (natCast_mem (L.S i) p.val) (L.lift_mem z)
  rw [red_natCast, red_lift] at hmul
  have eq := (L.red_eq_iff ((L.S i).sub_mem hx hy)
    ((L.S i).mul_mem (natCast_mem (L.S i) p.val) (L.lift_mem z))).mp
      (by rw [L.red_sub hx hy, hmul]; exact hz.symm)
  have lt : L.av (-(p.val * L.lift i z)) < L.av (x-y) := by
    rw [L.av.map_neg, map_mul, h]
    exact (mul_le_of_le_one_right (L.av.nonneg _) (L.lift_av z)).trans_lt L.av_p_lt
  rw [sub_eq_add_neg _ (p.val * L.lift i z), L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h] at eq
  exact (L.threshold_lt i).not_ge eq
theorem sep_lift_red {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.av (L.lift i (L.red i x) - L.lift i (L.red i y)) = 1 := by
  let a := L.lift i (L.red i x)
  let b := L.lift i (L.red i y)
  change L.av (a-b) = 1
  have lt : L.av ((a-x) - (b-y)) < L.av (x-y) := by
    rw [h, sub_eq_add_neg (a-x)]
    exact (L.ultra _ _).trans_lt (by
      rw [L.av.map_neg]
      exact lt_of_le_of_lt (max_le (L.lift_red_sub hx) (L.lift_red_sub hy)) (L.threshold_lt i))
  rw [show a-b = x-y + ((a-x) - (b-y)) by ring, L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h]
private theorem choose_eventually {α : Type*} {u : Filter α} {X : α → Type*}
    [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in u, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩
open Seed
theorem teich_extn {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ) :
    ∃ e : ∀ i, Extn (L.R i) (q p n), ∀ᶠ i in U B,
      (∀ j : Fin (q p n), L.red i (emb (teich A j)) ∈ Set.range (e i).f) ∧
      ∀ j y, (e i).f ((e i).equiv (j, y)) =
        L.red i (emb (teich A j)) + p.val * (e i).noise y := by
  let c (j : Fin (q p n)) := emb (teich A j)
  apply choose_eventually (P := fun i (e : Extn (L.R i) (q p n)) =>
    (∀ j, L.red i (c j) ∈ Set.range e.f) ∧
    ∀ j y, e.f (e.equiv (j, y)) = L.red i (c j) + p.val * e.noise y)
  choose k z hzo hz using L.teich_add emb n
  have ez : ∀ᶠ i in U B, ∀ j l, z j l ∈ L.S i :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => L.eventually_mem_S (hzo j l)
  have ec : ∀ᶠ i in U B, ∀ j, c j ∈ L.S i :=
    eventually_all.mpr fun j => L.eventually_mem_S (L.teich_mem emb n j)
  filter_upwards [ec, ez] with i hc he
  let Z := (AddMonoidHom.mulLeft (p.val : L.R i)).range
  choose g hg using fun z : Z => z.property
  refine L.extn_aux (c := L.red i ∘ c) ⟨0, by simp [c]⟩ ?_ ?_ g hg
  · intro j l
    refine ⟨k j l, L.red i (z j l), ?_⟩
    change _ = L.red i (c j) + L.red i (c l) - L.red i (c (k j l))
    rw [← L.red_add (hc _) (hc _), show c j + c l = _ from hz j l,
      L.red_add (hc _) ((L.S i).mul_mem (natCast_mem _ _) (he j l)), add_sub_cancel_left,
      L.red_mul (natCast_mem _ _) (he j l), red_natCast]
    rfl
  · exact fun j l h => L.not_red_sub_mem_p (hc j) (hc l) (L.teich_sep emb n h)
end
end OAI.NumberTheory.Beal.LocalModel
end
end
