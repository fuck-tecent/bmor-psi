import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part015Protocol
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part068Separation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Basic
section

/-!
# Modular inequality

Statement, paper 7 prop:T-modular. Also modulo two consequence and eq:T-width.
All angles (with fixed tie-break). Ports can be numbered in
any order. Arclength integral uses the usual angle parametrization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost MeasureTheory
open scoped Classical RealInnerProductSpace

/-- Angle variable in one turn. Use `/2` on the integral for half arclength. -/
def turn : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))

def dir (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

structure Block where
  k : ℕ
  m : ℕ
  M : Matrix (Fin k) (Fin m) ℤ
  rank : LinearIndependent ℚ fun i => (fun j => (M i j : ℚ))
  minors (cols : Fin k ↪o Fin m) :
    let d := (M.submatrix id cols).det
    d ≠ 0 → d = 1 ∨ d = -1
  site : Fin m → Plane
  tie : Equiv.Perm (Fin m)
  D : Type
  [group : AddCommGroup D]
  [finite : Fintype D]

instance fieldsch19469p0 : OAI.schProjectionType (@Block.group) := @Block.group
instance fieldsch19469p1 : OAI.schProjectionType (@Block.finite) := @Block.finite

namespace Block

variable (B : Block)

def word (s : Fin B.m → B.D) : Prop :=
  ∃ p : Fin B.k → B.D, ∀ i, s i = ∑ r, B.M r i • p r

def col (i : Fin B.m) : Fin B.k → ℚ := fun r => B.M r i

def earlier (g : Plane) (j i : Fin B.m) : Prop :=
  ⟪B.site i, g⟫ < ⟪B.site j, g⟫ ∨ (⟪B.site i, g⟫ = ⟪B.site j, g⟫ ∧ B.tie j < B.tie i)

def pivot (g : Plane) (i : Fin B.m) : Prop :=
  B.col i ∉ Submodule.span ℚ (B.col '' {j | B.earlier g j i})

end Block

structure Tile where
  n : ℕ
  block : Fin n → Block

namespace Tile

variable (T : Tile)

abbrev Port := Σ b : Fin T.n, Fin (T.block b).m
abbrev D (i : T.Port) := (T.block i.1).D
abbrev X := ∀ i : T.Port, T.D i

def site (i : T.Port) := (T.block i.1).site i.2
def pivot (g : Plane) (i : T.Port) := (T.block i.1).pivot g i.2

def word (x : T.X) : Prop := ∀ b, (T.block b).word (fun i => x ⟨b, i⟩)

def Y (x : T.X) : ℂ := if T.word x then 1 else 0

def sites : Finset Plane := Finset.univ.image T.site

def layout : Layout Plane T.X := Layout.pi (fun i => Layout.atom (T.site i) _)

def weight (g : Plane) : ℝ :=
  ∑ i, if T.pivot g i then bits (T.D i) * ⟪T.site i, g⟫ else 0

def w : ℝ := (∫ t, T.weight (dir t) ∂turn) / 2

end Tile

/-- Modular inequality (including mod-two), also integrability and width formula. -/
structure ModularLaw : Prop where
  modular (T : Tile) : Modular T.layout T.sites T.Y T.w
  generic (S : Finset Plane) :
    ∀ᵐ t ∂turn, Set.InjOn (fun x => ⟪x, dir t⟫) (S : Set Plane)
  integrable (T : Tile) : Integrable (fun t => T.weight (dir t)) turn
  width (S : Finset Plane) (h : S.Nonempty) :
    let f := fun t => S.sup' h (fun x => ⟪x, dir t⟫)
    Integrable f turn ∧ Δ S = (∫ t, f t ∂turn) / 2

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Copy
section

/-!
# Copying

Proves the algorithmic-looking rule about copying a label into a new set
of sites. This generalizes a mask trick from `Tensor.Flat` (and uses
degeneration). Say the symbol f is already readable on S. At the cost of
an agreement on the union of S with S' we can extend to S' **and** obtain
an independent agreement on S (thus a payback).

Write g for new symbol ports, u for ports for the independent agreement.
We want to test

    g j = f for all j in S',   u i = u b for all i in S

(b is a fixed site of S). Using Fourier expansion, an agreement on the union
lets us test *one* integer linear equation, say

    ∑ (g j - f) = ∑ (u i - u b).

(There's a constant log-size overhead which goes away with powering.)
Given this, a sum of local quantities also equals

    ∑ (g j - f)^2

since the equation and readability on S allow writing the cross term
locally. So test these squares for zero by degeneration, then similarly
test ∑ (u i - u b)^2.

Works even for general profiles (with their own label prices) having the
closure property. We'll apply to tight profiles. Conclude here all the rules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Filter Topology

namespace Mask

variable {X : Type} {L : Layout Plane X} {v : Profile} {S : Finset Plane}

def Sep (L : Layout Plane X) (S : Finset Plane) (t : X → ℂ) (z : X → ℤ) : Prop :=
  ∃ f : S → X → ℤ, (∀ i : S, L.At i (f i)) ∧ ∀ x, t x ≠ 0 → z x = ∑ i, f i x

namespace Sep

variable {t : X → ℂ} {z z' : X → ℤ}

lemma mk {a : Plane} (ha : a ∈ S)
    (h : ∀ x y, t x ≠ 0 → t y ≠ 0 → L.rel a x y → z x = z y) :
    Sep L S t z := by
  let i : S := ⟨_, ha⟩
  let p : L.Leg a → ℤ := fun c => Classical.epsilon (fun b =>
    ∀ x, t x ≠ 0 → L.coord a x = c → z x = b)
  refine ⟨fun j x => if j = i then p (L.coord a x) else 0, ?_, ?_⟩
  · intro j x y he
    dsimp only
    split
    · subst j; rw [L.at_coord a x y he]
    · rfl
  · intro x hx
    rw [Finset.sum_ite_eq' _ i, ite_eq_left (Finset.mem_univ _)]
    refine Classical.epsilon_spec (p := fun b => ∀ y, t y ≠ 0 →
      L.coord a y = L.coord a x → z y = b) ⟨z x, ?_⟩ x hx rfl
    exact fun y hy he => h y x hy hx ((L.coord_eq_iff ..).mp he)

lemma congr (e : Sep L S t z) (h : ∀ x, t x ≠ 0 → z x = z' x) : Sep L S t z' := by
  obtain ⟨f, hf, he⟩ := e
  exact ⟨_, hf, fun x hx => (h x hx).symm.trans (he x hx)⟩

lemma sub (e : Sep L S t z) (e' : Sep L S t z') : Sep L S t (fun x => z x - z' x) := by
  obtain ⟨f, hf, he⟩ := e
  obtain ⟨g, hg, hg'⟩ := e'
  exact ⟨fun i x => f i x - g i x,
    fun i x y h => congrArg₂ _ (hf i x y h) (hg i x y h),
    fun x hx => by dsimp only; rw [he x hx, hg' x hx, Finset.sum_sub_distrib]⟩

lemma sum {I : Type} [Fintype I] {a : I → X → ℤ} (h : ∀ i, Sep L S t (a i)) :
    Sep L S t (fun x => ∑ i, a i x) := by
  choose f hf he using h
  exact ⟨fun i x => ∑ j, f j i x,
    fun i x y h => Finset.sum_congr rfl (fun j _ => hf j i x y h),
    fun x hx => (Finset.sum_congr rfl (fun j _ => he j x hx)).trans Finset.sum_comm⟩

variable [Finite X] [Nonempty X] {c : ℝ}

def cut (t : X → ℂ) (z : X → ℤ) (x : X) : ℂ := if z x = 0 then t x else 0

lemma cost_cut (e : Sep L S t z) (ht : Cost v L t c)
    (hn : S.Nonempty) {N : ℕ} [NeZero N] (hz : ∀ x, t x ≠ 0 → |z x| < N) :
    Cost v L (cut t z) (c + v.overhead S * Real.logb 2 N) := by
  obtain ⟨f, hf, he⟩ := e
  have := hn.to_subtype
  let g (p : X × (S → AddChar (ZMod N) ℂ)) := ∏ i, p.2 i (f i p.1)
  have hg : (L.prod (broadcast S _)).Pure g := by
    refine Layout.pure_prod fun i _ => Layout.At.pure (s := i.val) (fun p q h => ?_)
    rw [h.2 i rfl, hf i _ _ h.1]
  rw [show Real.logb 2 N = bits (AddChar (ZMod N) ℂ) by
    rw [bits_eq, AddChar.card_eq, ZMod.card]]
  refine (((ht.tmul' (Cost.share _ _)).mul_pure hg).contract.smul (N:ℂ)⁻¹).congr (fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, tmul_apply, mul_assoc, ← Finset.mul_sum]
  rw [Layout.sum_shared_mul (fun y => g (x, y))]
  by_cases hx : t x = 0
  · simp [hx, cut]
  have eg (χ : AddChar (ZMod N) ℂ) : g (x, fun _ => χ) = χ (z x) := by
    rw [he x hx, Int.cast_sum]
    change _ = χ.toMonoidHom (Multiplicative.ofAdd (∑ i, (↑(f i x) : ZMod N)))
    rw [ofAdd_sum, map_prod]; rfl
  have iff : (↑(z x) : ZMod N) = 0 ↔ z x = 0 :=
    ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
      (by have := abs_lt.mp (hz x hx); omega),
      fun h => by rw [h, Int.cast_zero]⟩
  simp_rw [eg, AddChar.sum_apply_eq_ite, iff, ZMod.card]
  unfold cut
  split
  · have hn' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp
  · simp

lemma limit_cut (e : Sep L S t z) (hv : v.Good)
    (ht : Cost v L t c) (hz : ∀ x, 0 ≤ z x) : Cost v L (cut t z) c := by
  let g (r : ℝ) (x : X) := t x * Real.exp (r * z x)
  have hg (r) : Cost v L (g r) c := by
    obtain ⟨f, hf, he⟩ := e
    have hp : L.Pure (fun x => ∏ i, Complex.exp (r * f i x)) :=
      Layout.pure_prod fun i _ => ((hf i).then_apply (fun x => Complex.exp (r * x))).pure
    refine (ht.mul_pure hp).congr (fun x => ?_)
    by_cases hx : t x = 0
    · simp [g, hx]
    simp [g, he x hx, Finset.mul_sum, Complex.exp_sum]
  have lim : Tendsto g atBot (𝓝 (cut t z)) := by
    refine tendsto_pi_nhds.mpr (fun x => ?_)
    rw [cut]
    split
    · rename_i h
      simp [g, h]
    rename_i h
    have p : 0 < (z x : ℝ) := Int.cast_pos.mpr ((hz x).lt_of_ne (Ne.symm h))
    have he : Tendsto (fun r => Real.exp (r * z x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const p)
    simpa [g] using he.ofReal.const_mul (t x)
  exact (Cost.closed hv L c).mem_of_tendsto lim (.of_forall hg)

end Sep

open Mask.Sep

def gap {I : Type} [Fintype I] (a : I → ℤ) (b : ℤ) := ∑ i, (a i - b)^2

section

variable {I : Type} [Fintype I] (a : I → ℤ) (b : ℤ)

lemma gap_nn : 0 ≤ gap a b := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gap_eq : gap a b = 0 ↔ ∀ i, a i = b := by
  rw [gap, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

lemma gap_formula :
    gap a b = (∑ i, (a i^2 - b^2)) - 2*b*∑ i, (a i - b) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end

variable [Finite X] [Nonempty X] {t : X → ℂ} {c : ℝ}

lemma mask (hv : v.Good) (ht : Cost v L t c) (hS : S.Nonempty) {T : Finset Plane}
    (f : X → ℤ) (g : T → X → ℤ) (u : S → X → ℤ) {H : ℕ} (hH : 0 < H)
    (hf : ∀ x, f x ∈ Set.Icc 0 (H:ℤ))
    (hg : ∀ i x, g i x ∈ Set.Icc 0 (H:ℤ))
    (hu : ∀ i x, u i x ∈ Set.Icc 0 (H:ℤ))
    (hr : readable L t f S)
    (hgl : ∀ i : T, L.At i (g i)) (hul : ∀ i : S, L.At i (u i)) :
    Cost v L (fun x => if (∀ j, g j x = f x) ∧ ∀ i j, u i x = u j x then t x else 0)
      (c + v.overhead (S ∪ T) * Real.logb 2 ((1+(S.card:ℝ)+T.card) * H)) := by
  obtain ⟨b⟩ := hS.to_subtype
  have ms (i : S) : (i : Plane) ∈ S ∪ T := Finset.mem_union_left _ i.property
  have mt (i : T) : (i : Plane) ∈ S ∪ T := Finset.mem_union_right _ i.property
  let a x := ∑ j, (g j x - f x)
  let d x := ∑ i, (u i x - u b x)
  let z x := a x - d x
  have ez : Sep L (S ∪ T) t z :=
    .sub (.sum fun j => .sub
      (.mk (mt j) fun x y _ _ => hgl j x y)
      (.mk (ms b) (hr _ b.property)))
      (.sum fun i => .sub
        (.mk (ms i) fun x y _ _ => hul i x y)
        (.mk (ms b) fun x y _ _ => hul b x y))
  let N := (1+S.card+T.card)*H
  have : NeZero N := ⟨by unfold N; positivity⟩
  have bd {p q} (hp : p ∈ Set.Icc (0:ℤ) H) (hq : q ∈ Set.Icc (0:ℤ) H) :
      |p - q| ≤ H := by
    rcases hp with ⟨_, _⟩
    rcases hq with ⟨_, _⟩
    rw [abs_le]; omega
  have hz (x) (_ : t x ≠ 0) : |z x| < N := by
    refine (abs_sub (a x) (d x)).trans_lt ((add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => bd (hg j x) (hf x)))
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => bd (hu i x) (hu b x)))).trans_lt ?_)
    simp [N]
    linarith only [hH]
  let y x := gap (fun j => g j x) (f x)
  have nz (x) (hx : cut t z x ≠ 0) : t x ≠ 0 ∧ a x = d x := by
    simp [cut, z, sub_eq_zero] at hx
    exact hx.symm
  have ey : Sep L (S ∪ T) (cut t z) y := by
    refine Sep.congr (z := fun x =>
      (∑ j, (g j x ^ 2 - f x ^ 2)) -
      ∑ i, (2*f x*u i x - 2*f x*u b x)) ?_ ?_
    · have mb (i : S) : Sep L (S ∪ T) (cut t z) (fun x => 2*f x*u i x) :=
        .mk (ms i) fun x q hx hq h => by
          rw [hul i _ _ h, hr _ i.property x q (nz x hx).1 (nz q hq).1 h]
      exact .sub (.sum fun j => .sub
        (.mk (mt j) fun _ _ _ _ h => by rw [hgl j _ _ h])
        (.mk (ms b) fun x q hx hq h => by rw [hr _ b.property x q (nz x hx).1 (nz q hq).1 h]))
        (.sum fun i => .sub (mb i) (mb b))
    · intro x hx
      simp_rw [← mul_sub, ← Finset.mul_sum]
      unfold y
      have h := (nz x hx).2
      unfold a d at h
      rw [gap_formula, ← h]
  let r x := gap (fun i => u i x) (u b x)
  have er : Sep L (S ∪ T) (cut (cut t z) y) r := by
    refine Sep.congr (z := fun x => ∑ i, (u i x ^ 2 - u b x ^ 2)) ?_ ?_
    · exact .sum fun i => .sub
        (.mk (ms i) fun _ _ _ _ h => by rw [hul i _ _ h])
        (.mk (ms b) fun _ _ _ _ h => by rw [hul b _ _ h])
    · intro x hx
      rw [cut] at hx
      split at hx
      next he =>
        have he' := (gap_eq _ _).mp he
        have hd : d x = 0 := by rw [← (nz x hx).2]; simp [a, he']
        unfold r
        unfold d at hd
        rw [gap_formula, hd, mul_zero, sub_zero]
      · contradiction
  rw [show (1+(S.card:ℝ)+T.card) * H = (N:ℝ) by simp [N]]
  refine (er.limit_cut hv (ey.limit_cut hv (ez.cost_cut ht ⟨_, ms b⟩ hz)
    (fun _ => gap_nn ..)) (fun _ => gap_nn ..)).congr ?_
  intro x
  have he : (∀ i j, u i x = u j x) ↔ ∀ i, u i x = u b x :=
    ⟨fun h i => h i b, fun h i j => (h i).trans (h j).symm⟩
  simp only [cut, r, y, gap_eq, he]
  split
  next hu =>
    split
    next hg =>
      have hz : z x = 0 := by simp [z, a, d, hu, hg]
      simp [hz, hu, hg]
    · exact (ite_eq_right fun h => by have := h.1; contradiction).symm
  · exact (ite_eq_right fun h => by have := h.2; contradiction).symm

lemma encode {A : Type} [Finite A] (R : Set A) (h n : ℕ) (hh : R.ncard ≤ h) :
    ∃ p : (Fin n → A) → ℤ, (∀ q, p q ∈ Set.Icc 0 (↑(h^n : ℕ) : ℤ)) ∧
      ∀ q q', (∀ i, q' i ∈ R) → (p q = p q' ↔ q = q') := by
  let := Fintype.ofFinite A
  obtain ⟨e⟩ : Nonempty ((Fin n → R) ↪ Fin (h^n)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    apply Nat.pow_le_pow_left
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hh
  refine ⟨fun q => if h' : ∀ i, q i ∈ R then ↑(e (fun i => ⟨_, h' i⟩)).val
    else ↑(h^n : ℕ), fun q => ?_, fun q q' hq => ⟨?_, by rintro rfl; rfl⟩⟩
  · dsimp only
    split <;> constructor <;> omega
  · dsimp only
    rw [dite_eq_left hq]
    split
    · intro he
      exact funext (fun i => congrArg Subtype.val (congrFun
        (e.injective (Fin.ext (Int.ofNat_inj.mp he))) i))
    · omega

lemma copy {A : Type} [Finite A] [Nonempty A] (hv : v.Good) (ht : Cost v L t c)
    {f : X → A} (hS : S.Nonempty) (hr : readable L t f S)
    {h : ℕ} (hh : (f '' Function.support t).ncard ≤ h) (T : Finset Plane) :
    Cost v (L.prod (broadcast T A)) (extended t f T)
      (c + (v.overhead (S ∪ T) - v.overhead S) * Real.logb 2 h) := by
  let R := f '' Function.support t
  rcases R.eq_empty_or_nonempty with he|hne
  · have hz (x) : t x = 0 := by
      by_contra hx
      have mem : f x ∈ R := ⟨x, hx, rfl⟩
      simp [he] at mem
    have e : extended t f T = 0 := by simp [extended, hz, funext_iff]
    rw [e]
    apply Cost.zero
  have hp : 0 < h := (hne.ncard_pos).trans_le hh
  refine Cost.of_forall (fun ε he => ?_)
  let D := 1 + (S.card:ℝ) + T.card
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (v.overhead (S ∪ T) * Real.logb 2 D / ε)))).exists
  have H : 0 < h ^ n := pow_pos hp _
  have : NeZero (h ^ n) := ⟨H.ne'⟩
  apply Cost.of_pow hn
  apply (Cost.payback S (Fin (h^n))).mp
  obtain ⟨p, hp', heq⟩ := encode R h n hh
  let Z := (Fin n → X × (T → A)) × (S → Fin (h^n))
  let M := ((L.prod (broadcast T A)).pow n).prod (broadcast S (Fin (h^n)))
  let a (x : Z) i := (x.1 i).1
  have ha : M.Local (L.pow n) a := fun _ _ _ e i => (e.1 i).1
  let f' (x : Z) := p (fun i => f (a x i))
  let g (j : T) (x : Z) := p (fun i => (x.1 i).2 j)
  let u (j : S) (x : Z) : ℤ := (x.2 j).val
  have hu (j : S) : M.At j (u j) :=
    fun x y h => by unfold u; rw [h.2 j rfl]
  have hg (j : T) : M.At j (g j) :=
    fun _ _ h => congrArg p <| funext (fun i => (h.1 i).2 j rfl)
  have nz (x) (hx : tpow t n (a x) ≠ 0) (i) : t (a x i) ≠ 0 :=
    fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hf : readable M (fun x => tpow t n (a x)) f' S :=
    fun j hj x y hx hy e => congrArg p (funext fun i =>
      hr j hj _ _ (nz x hx i) (nz y hy i) ((e.1 i).1))
  refine Cost.mono (Cost.congr
    (mask hv ((ht.pow n).pull ha) hS f' g u H (fun _ => hp' _)
      (fun _ _ => hp' _) (fun j x => by unfold u; constructor <;> omega) hf hg hu) ?_) ?_
  · intro x
    let W (i : Fin n) := (x.1 i).2 = fun _ => f (a x i)
    have eq : tpow (extended t f T) n x.1 =
        if (∀ i, W i) then tpow t n (a x) else 0 := by
      split
      next hw => exact Finset.prod_congr rfl (fun i _ => ite_eq_left (hw i))
      next hw =>
        obtain ⟨i, hi⟩ := not_forall.mp hw
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [tmul_apply, eq, shared]
    by_cases hx : tpow t n (a x) = 0
    · rw [hx]; simp
    have test (j : T) : g j x = f' x ↔ ∀ i, (x.1 i).2 j = f (a x i) :=
      (heq _ _ (fun i => ⟨_, nz x hx i, rfl⟩)).trans funext_iff
    have iff : (∀ j, g j x = f' x) ↔ ∀ i, W i := by
      simp_rw [test, W, funext_iff]
      exact forall_comm
    have uu (i j) : u i x = u j x ↔ x.2 i = x.2 j :=
      Int.ofNat_inj.trans Fin.val_inj
    simp only [iff, uu, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr and_comm rfl rfl
  · rw [Real.logb_mul (by positivity) (by positivity), bits_eq,
      Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
    unfold D at hn'
    linarith only [(div_le_iff₀ he).mp hn']

end Mask

theorem rules [TPComplete] [BlockObstruction] : Rules where
  sides_finite := Sweep.finite
  delta_eq_width := Sweep.formula
  zero _ _ := flatTest_iff.mpr fun _ _ => Cost.zero ..
  price := flatTest_price
  single h t := flatTest_iff.mpr fun _ _ => Cost.single h t
  reindex _ _ e _ := by
    have := Finite.of_equiv _ e.symm
    have := e.nonempty
    simp only [flatTest_iff, Cost.comap]
  res hr h := flatTest_iff.mpr fun _ hv => (flatTest_iff.mp h _ hv).res hr
  product h k := flatTest_iff.mpr fun _ hv => (flatTest_iff.mp h _ hv).tmul' (flatTest_iff.mp k _ hv)
  sum hS _ _ _ t c b h k := by
    simp_rw [flatTest_iff] at h
    simp only [flatTest_iff, Sweep.formula]
    refine ⟨fun _ hv => ?_, fun he => ⟨fun _ hv => ?_, Cost.weighted_bound he c k⟩⟩
    · rw [← hv.overhead]
      exact Cost.sum hS (fun i => (h i _ hv).mono (k i))
    · rw [← hv.overhead] at he ⊢
      exact Cost.weighted hS he t c (fun i => h i _ hv)
  agreement S A _ _ c := by
    rw [flatTest_iff, Sweep.formula]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := Profile.exists_tight
      have e : p.ρ (sh S A) (shared S A ℂ) ≤ 2 ^ c := h p hp
      rwa [p.sh_eq_exp, hp.overhead, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at e
    · intro h _ hv
      rw [← hv.overhead] at h
      exact (Cost.share _ _).mono h
  payback _ _ _ _ _ _ _ := by
    rw [flatTest_iff, flatTest_iff, Sweep.formula]
    refine forall_congr' fun _ => forall_congr' fun hv => ?_
    rw [← hv.overhead, Cost.payback]
  move _ _ b _ _ h := flatTest_iff.mpr fun _ hv => Cost.move hv b (flatTest_iff.mp h _ hv)
  copy ht hS hr _ hh S' := flatTest_iff.mpr fun _ hv => by
    simp_rw [Sweep.formula, ← hv.overhead]
    exact Mask.copy hv.good (flatTest_iff.mp ht _ hv) hS hr hh S'
  closed L c := by
    simp only [flatTest_iff, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun hv => Cost.closed hv.good L c

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Bases
section

/-!
# Greedy bases, code properties, box, sweep and flux identity

For single tiles we record what we need in sweeping:

* The parameters generating words are unique, with bits counting pivot ports.
* A nonpivot symbol of a word is determined by earlier pivots.
* Symbols at a check are determined by nonpivot symbols and syndrome.

Then we have boxes of many tiles, adding checks. The sweep lemma acts as
injectivity, allowing us to recover boundary symbols from incomplete data.
The `route` bijection also handles surjectivity: here we allow all possible
syndromes, use sweep at syndrome zero, and conclude by additivity and
counting.

Finally, `flux` is the flux identity of the box (pointwise form).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

namespace Block

variable (B : Block) (g : Plane)

lemma irrefl (i) : ¬ B.earlier g i i := by simp [earlier]

lemma trans {k j i} : B.earlier g k j → B.earlier g j i → B.earlier g k i := by
  unfold earlier
  grind

lemma dual {j i} (hne : j ≠ i) (h : ¬ B.earlier g i j) : B.earlier g j i := by
  rcases lt_trichotomy ⟪B.site i, g⟫ ⟪B.site j, g⟫ with h1|h1|h1
  · exact .inl h1
  · exact .inr ⟨h1, lt_of_le_of_ne
      (le_of_not_gt fun t => h (.inr ⟨h1.symm, t⟩)) (B.tie.injective.ne hne)⟩
  · exact (h (.inl h1)).elim

/-- Position (lower earlier). -/
def pos (i : Fin B.m) : ℕ := (Finset.univ.filter fun j => B.earlier g j i).card

lemma lt {j i} (h : B.earlier g j i) : B.pos g j < B.pos g i := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simpa, by simp [B.irrefl]⟩
  · intro k
    simpa using fun hk => B.trans g hk h

def pivots : Finset (Fin B.m) := Finset.univ.filter (B.pivot g)

@[simp] lemma mem_pivots (i) : i ∈ B.pivots g ↔ B.pivot g i := by simp [pivots]

open Submodule

lemma indep (S : Finset (Fin B.m)) (hs : S ⊆ B.pivots g) :
    LinearIndepOn ℚ B.col S := by
  induction S using Finset.strongInductionOn with | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨i, hi, last⟩ := S.exists_max_image (B.pos g) h
  rw [← Finset.insert_erase hi, Finset.coe_insert]
  refine (ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset ..).trans hs)).insert ?_
  intro hw
  refine (B.mem_pivots g i).mp (hs hi)
    (span_mono (Set.image_mono ?_) hw)
  intro j hj
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  exact B.dual g hne fun h => (last j hj).not_gt (B.lt g h)

lemma depend (V : Submodule ℚ (Fin B.k → ℚ)) (i : Fin B.m)
    (h : ∀ j, B.pos g j ≤ B.pos g i → B.pivot g j → B.col j ∈ V) :
    B.col i ∈ V := by
  induction i using (measure (B.pos g)).wf.induction with | _ i ih =>
  by_cases p : B.pivot g i
  · exact h i le_rfl p
  refine (span_le.mpr ?_ : span ℚ (B.col '' {j| B.earlier g j i}) ≤ V) (not_not.mp p)
  rintro _ ⟨j, hj, rfl⟩
  exact ih j (B.lt g hj) fun k hk => h k (hk.trans (B.lt g hj).le)

lemma card : (B.pivots g).card = B.k := by
  let v := fun i : B.pivots g => B.col i
  let M : Matrix (Fin B.k) (Fin B.m) ℚ := .of (fun r i => ↑(B.M r i))
  have e : span ℚ (Set.range M.col) = span ℚ (Set.range v) := by
    apply le_antisymm
    · refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact B.depend g _ i (fun j _ p => subset_span ⟨⟨j, by simpa⟩, rfl⟩)
    · exact span_mono (Set.range_comp_subset_range (Subtype.val : B.pivots g → _) M.col)
  have h : LinearIndependent ℚ v := B.indep g _ le_rfl
  have eq := (M.rank_eq_finrank_span_cols).symm.trans M.rank_eq_finrank_span_row
  rw [e, finrank_span_eq_card h,
    finrank_span_eq_card (show LinearIndependent ℚ M.row from B.rank)] at eq
  simpa only [Fintype.card_coe, Fintype.card_fin] using eq

def enum := (B.pivots g).orderIsoOfFin (B.card g)

def colIndex : Fin B.k ↪o Fin B.m :=
  (B.enum g).toOrderEmbedding.trans (OrderEmbedding.subtype _)

lemma pivot_col (r) : B.pivot g (B.colIndex g r) :=
  (B.mem_pivots g _).mp (B.enum g r).prop

lemma exists_col {i} (p : B.pivot g i) : ∃ r, B.colIndex g r = i := by
  obtain ⟨r, e⟩ := (B.enum g).surjective ⟨i, by simpa⟩
  exact ⟨r, congrArg Subtype.val e⟩

def U := B.M.submatrix id (B.colIndex g)

lemma unit : IsUnit (B.U g).det := by
  let M := (Int.castRingHom ℚ).mapMatrix (B.U g)
  have hi : LinearIndependent ℚ M.col :=
    (B.indep g _ le_rfl).linearIndependent.comp _ (B.enum g).injective
  have ne : (B.U g).det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hi)
    intro e
    exact h.ne_zero (by unfold M; rw [← RingHom.map_det, e, map_zero])
  change IsUnit (B.M.submatrix id (B.colIndex g)).det
  rcases B.minors _ ne with e|e <;> rw [e] <;> simp

/-- Reduced generator matrix (pivot columns identity). -/
def R : Matrix (Fin B.k) (Fin B.m) ℤ := (B.U g)⁻¹ * B.M

lemma R_pivot (r s) :
    B.R g r (B.colIndex g s) = if r = s then 1 else 0 := by
  change ((B.U g)⁻¹ * B.U g) r s = _
  rw [Matrix.nonsing_inv_mul _ (B.unit g), Matrix.one_apply]

lemma lt_of_mem {i} (p : ¬ B.pivot g i) (r) (h : B.R g r i ≠ 0) :
    B.pos g (B.colIndex g r) < B.pos g i := by
  let L := (LinearMap.proj r).comp ((B.U g)⁻¹.map (Int.castRingHom ℚ)).mulVecLin
  have e (j) : B.col j ∈ LinearMap.ker L ↔ B.R g r j = 0 := by
    rw [LinearMap.mem_ker, ← Int.cast_eq_zero (α := ℚ)]
    simp only [R, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]; rfl
  suffices earlier : B.earlier g (B.colIndex g r) i from B.lt g earlier
  by_contra late
  have ne : i ≠ B.colIndex g r := by rintro rfl; exact p (B.pivot_col g r)
  have lt := B.lt g (B.dual g ne late)
  apply h
  refine (e i).mp (B.depend g _ _ ?_)
  intro j hj piv
  obtain ⟨s, rfl⟩ := B.exists_col g piv
  rw [e, B.R_pivot, ite_eq_right]
  rintro rfl; exact lt.not_ge hj

section

variable {m k l D : Type} [Fintype k] [Fintype l] [AddCommGroup D]

def act (M : Matrix m k ℤ) : (k → D) →+ (m → D) where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

lemma act_apply (M : Matrix m k ℤ) (x : k → D) (i) :
    act M x i = ∑ j, M i j • x j := rfl

lemma act_mul (M : Matrix m k ℤ) (N : Matrix k l ℤ) (x : l → D) :
    act (M * N) x = act M (act N x) := by
  ext
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

lemma act_one [DecidableEq k] (x : k → D) :
    act (1 : Matrix k k ℤ) x = x := by
  ext; simp [act_apply, Matrix.one_apply, ite_smul]

end

open scoped Matrix

def encode : (Fin B.k → B.D) →+ (Fin B.m → B.D) := act B.Mᵀ

lemma ker_encode (q) (h : B.encode q = 0) : q = 0 := by
  have h₁ : act (B.U 0)ᵀ q = 0 := funext (fun r => congrFun h (B.colIndex 0 r))
  rw [← act_one q, ← Matrix.transpose_one,
    ← Matrix.mul_nonsing_inv _ (B.unit 0), Matrix.transpose_mul, act_mul, h₁, map_zero]

lemma encode_dep (q) {i} (p : ¬ B.pivot g i)
    (prev : ∀ j, B.pos g j < B.pos g i → B.encode q j = 0) :
    B.encode q i = 0 := by
  have m : B.M = B.U g * B.R g := by
    rw [R, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (B.unit g), Matrix.one_mul]
  rw [encode, m, Matrix.transpose_mul, act_mul, act_apply]
  apply Finset.sum_eq_zero
  intro r _
  change B.R g r i • B.encode q (B.colIndex g r) = 0
  by_cases h : B.R g r i = 0
  · rw [h, zero_smul]
  rw [prev _ (B.lt_of_mem g p r h), smul_zero]

lemma check (y : Fin B.m → B.D) (h : act B.M y = 0)
    (np : ∀ i, ¬ B.pivot g i → y i = 0) :
    y = 0 := by
  have e : act (B.R g) y = 0 := by rw [R, act_mul, h, map_zero]
  funext i
  by_cases p : B.pivot g i
  · obtain ⟨r, rfl⟩ := B.exists_col g p
    have h₁ := congrFun e r
    rw [act_apply, Finset.sum_eq_single_of_mem (B.colIndex g r) (Finset.mem_univ _)] at h₁
    · rwa [B.R_pivot, ite_eq_left rfl, one_smul] at h₁
    · intro j _ ne
      by_cases pj : B.pivot g j
      · obtain ⟨s, rfl⟩ := B.exists_col g pj
        rw [B.R_pivot, ite_eq_right (by rintro rfl; contradiction), zero_smul]
      rw [np _ pj, smul_zero]
  exact np i p

end Block

namespace Tile

variable (T : Tile) (g : Plane)

abbrev Params := ∀ b, Fin (T.block b).k → (T.block b).D

def encode : T.Params →+ T.X where
  toFun q i := (T.block i.1).encode (q i.1) i.2
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def syn : T.X →+ T.Params where
  toFun x b := Block.act (T.block b).M (fun i => x ⟨b, i⟩)
  map_zero' := funext (fun _ => map_zero _)
  map_add' _ _ := funext (fun _ => map_add _ _ _)

lemma word_iff (x) : T.word x ↔ x ∈ T.encode.range := by
  constructor
  · intro h
    choose p hp using h
    exact ⟨p, funext (fun i => (hp i.1 i.2).symm)⟩
  · rintro ⟨p, rfl⟩ b
    exact ⟨p b, fun _ => rfl⟩

lemma encode_inj : Function.Injective T.encode := by
  rw [injective_iff_map_eq_zero T.encode]
  exact fun _ h => funext (fun b =>
    (T.block b).ker_encode _ (funext fun i => congrFun h ⟨b, i⟩))

def pos (i : T.Port) : ℕ := (T.block i.1).pos g i.2

lemma encode_dep (q) {i} (p : ¬ T.pivot g i)
    (prev : ∀ j, T.pos g j < T.pos g i → T.encode q j = 0) :
    T.encode q i = 0 :=
  (T.block i.1).encode_dep g (q i.1) p fun j => prev ⟨_, j⟩

lemma check (x) (h : T.syn x = 0) (np : ∀ i, ¬ T.pivot g i → x i = 0) :
    x = 0 := by
  funext i
  exact congrFun ((T.block i.1).check g (fun j => x ⟨_, j⟩)
    (congrFun h i.1) (fun j => np ⟨_, j⟩)) i.2

lemma pivot_bits :
    (∑ i, if T.pivot g i then bits (T.D i) else 0) = bits T.Params := by
  rw [Fintype.sum_sigma, bits_pi]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  change (∑ j, if (T.block b).pivot g j then bits (T.block b).D else 0) = _
  rw [bits_fun, ← Finset.sum_filter, Finset.sum_const, ← Block.pivots, Block.card]
  simp

lemma nonpivot_bits :
    (∑ i, if T.pivot g i then 0 else bits (T.D i)) =
      (∑ i, bits (T.D i)) - bits T.Params := by
  rw [← T.pivot_bits g, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

end Tile

/-! ## The box -/

namespace Tile

variable (T : Tile) (R : ℕ)

abbrev Grid := T.Port → Fin R
abbrev Outer := T.Grid (R+1)

variable {T R}

/-- A center z's port-i connection is to z + eᵢ. -/
def step (i : T.Port) (z : T.Grid R) : T.Outer R :=
  fun j => if j = i then (z j).succ else (z j).castSucc

lemma step_inj (i : T.Port) : Function.Injective (step (R := R) i) := by
  intro z z' e
  funext j
  have := congrFun e j
  rw [step, step] at this
  split at this <;> simpa

/-- Map grid with given generator vectors. -/
def loc {E : Type} [AddCommMonoid E] (x : T.Port → E) (z : T.Grid R) : E :=
  ∑ i, (z i).val • x i

lemma loc_step {E : Type} [AddCommMonoid E] (x : T.Port → E)
    (i : T.Port) (z : T.Grid R) :
    loc x (step i z) = loc x z + x i := by
  have h : (∑ j, if j = i then x j else 0) = x i := by simp
  rw [loc, loc, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j = i <;> simp [step, hj, add_smul]

variable (T R)

/-- Boundary ports, i.e. unmatched ports of the checks. -/
abbrev Face := Σ i : T.Port, { y : T.Outer R // y ∉ Set.range (step i) }
abbrev Rim := ∀ f : T.Face R, T.D f.1

variable {T R}

/-- Rewire symbols (from tiles and boundary) to checks. -/
def patch (x : T.Grid R → T.X) (b : T.Rim R) (y : T.Outer R) : T.X :=
  fun i => if h : y ∈ Set.range (step i) then x h.choose i else b ⟨i, ⟨y, h⟩⟩

variable {x : T.Grid R → T.X} {b : T.Rim R}

lemma patch_hit (z : T.Grid R) (i : T.Port) :
    patch x b (step i z) i = x z i := by
  unfold patch
  split
  next h => rw [step_inj i h.choose_spec]
  next h => exact (h ⟨z, rfl⟩).elim

lemma patch_out (f : T.Face R) :
    patch x b f.2.val f.1 = b f :=
  dite_eq_right f.2.prop

lemma patch_sub (x x' : T.Grid R → T.X) (b b' : T.Rim R) (y) :
    patch (x-x') (b-b') y = patch x b y - patch x' b' y := by
  ext; simp only [patch, Pi.sub_apply]; split <;> rfl

/-- Check constraints. -/
def ok (x : T.Grid R → T.X) (b : T.Rim R) : Prop :=
  ∀ y, T.syn (patch x b y) = 0

lemma sweep (hx : ∀ z, T.word (x z)) (h : ok x b) (g : Plane)
    (hb : ∀ f : T.Face R, ¬ T.pivot g f.1 → b f = 0) :
    x = 0 ∧ b = 0 := by
  have all (y) : patch x b y = 0 := by
    induction y using (measure (loc (T.pos g))).wf.induction with | _ y ih =>
    refine T.check g _ (h y) (fun i np => ?_)
    by_cases hit : y ∈ Set.range (step i)
    · obtain ⟨z, rfl⟩ := hit
      rw [patch_hit]
      obtain ⟨q, e⟩ := (T.word_iff _).mp (hx z)
      rw [← e]
      apply T.encode_dep g q np
      intro j hj
      rw [e, ← patch_hit (x := x) (b := b), ih]; exact rfl
      change loc (T.pos g) _ < loc (T.pos g) _
      rw [loc_step, loc_step]
      gcongr
    · exact (patch_out ⟨i, y, hit⟩).trans (hb _ np)
  constructor
  · funext z i; rw [← patch_hit (x := x) (b := b), all]; rfl
  · funext f; rw [← patch_out (x := x) (b := b), all]; rfl

lemma sep {x'} (h : ok x b) (h' : ok x' b) (diff : ∀ z, T.word (x z - x' z)) :
    x = x' := by
  have hw : ok (x-x') (b-b) := by intro y; rw [patch_sub, map_sub, h, h', sub_self]
  exact sub_eq_zero.mp (sweep diff hw 0 (by simp)).1

variable (T R)

lemma sum_face (a : T.Port → T.Outer R → ℝ) :
    (∑ f : T.Face R, a f.1 f.2.val) =
    (∑ y, ∑ i, a i y) - ∑ z : T.Grid R, ∑ i, a i (step i z) := by
  rw [Fintype.sum_sigma, Finset.sum_comm (f := fun y i => a i y),
    Finset.sum_comm (f := fun z i => a i (step i z)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Set.range (step i)) (a i)]
  rw [eq_sub_iff_add_eq, add_comm]
  refine congrArg₂ (·+·) ?_ rfl
  refine @Fintype.sum_bijective _ _ ℝ _
    (Subtype.fintype (fun x => x ∈ Set.range (step i))) _ (fun z => ⟨step i z, z, rfl⟩) ?_ _ _ (fun _ => rfl)
  exact (Equiv.ofInjective _ (step_inj i)).bijective

def vol : ℝ := Fintype.card (T.Grid R)
def skin : ℝ := T.vol (R+1) - T.vol R

lemma sum_face' (a : T.Port → ℝ) :
    (∑ f : T.Face R, a f.1) = T.skin R * ∑ i, a i := by
  simpa [skin, vol, sub_mul] using T.sum_face R (fun i _ => a i)

lemma card_face : (Fintype.card (T.Face R) : ℝ) = T.skin R * Fintype.card T.Port := by
  simpa using T.sum_face' R (fun _ => 1)

def solutions (b : T.Rim R) := ∃ x, (∀ z, T.word (x z)) ∧ ok x b

abbrev Sol := { b // T.solutions R b }

lemma solutions_zero : T.solutions R 0 := by
  refine ⟨0, fun z => (T.word_iff _).mpr (zero_mem _), fun y => ?_⟩
  simpa using congrArg T.syn (patch_sub (T := T) 0 0 0 0 y)

instance : Nonempty (T.Sol R) := ⟨0, T.solutions_zero R⟩

variable (g : Plane)

abbrev Free := ∀ f : {f : T.Face R // ¬ T.pivot g f.1}, T.D f.val.1

def take (b : T.Rim R) : T.Free R g := fun f => b f.val

lemma free_bits :
    bits (T.Free R g) = ∑ f : T.Face R, if T.pivot g f.1 then 0 else bits (T.D f.1) := by
  simp_rw [← ite_not (p := T.pivot g _)]
  rw [bits_pi, ← Finset.sum_filter]
  symm; apply Finset.sum_subtype; simp

def route (p : (T.Grid R → T.Params) × T.Rim R) :
    (T.Outer R → T.Params) × T.Free R g :=
  (fun y => T.syn (patch (fun z => T.encode (p.1 z)) p.2 y), T.take R g p.2)

lemma route_bij : Function.Bijective (T.route R g) := by
  let := Fintype.ofFinite (T.Free R g)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨p, b⟩ ⟨p', b'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    let x := fun z => T.encode (p z)
    let x' := fun z => T.encode (p' z)
    have hx (z) : T.word ((x-x') z) :=
      (T.word_iff _).mpr ⟨_, map_sub T.encode _ _⟩
    have hw : ok (x-x') (b-b') :=
      fun y => by rw [patch_sub, map_sub]; exact sub_eq_zero.mpr (congrFun e₁ y)
    obtain ⟨hz, hb⟩ := sweep hx hw g fun f np => sub_eq_zero.mpr (congrFun e₂ ⟨f, np⟩)
    exact Prod.ext (funext fun z => T.encode_inj (congrFun (sub_eq_zero.mp hz) z))
      (sub_eq_zero.mp hb)
  · rw [← Nat.cast_inj (R := ℝ), ← rpow_bits, ← rpow_bits]
    refine congrArg _ ?_
    rw [bits_prod, bits_prod, free_bits,
      T.sum_face' R (fun i => if T.pivot g i then 0 else bits (T.D i)),
      T.nonpivot_bits g, bits_fun, bits_fun]
    have er : bits (T.Rim R) = _ :=
      (bits_pi _).trans (T.sum_face' R (fun i => bits (T.D i)))
    rw [er]
    simp only [skin, vol, Outer, Nat.card_eq_fintype_card]
    ring

lemma sol_inj (b b' : T.Sol R)
    (h : ∀ f : T.Face R, ¬ T.pivot g f.1 → b.val f = b'.val f) : b = b' := by
  obtain ⟨x, xw, xo⟩ := b.prop
  obtain ⟨y, yw, yo⟩ := b'.prop
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine (sweep (x := x-y) (b := b.val-b'.val) (fun z => ?_) (fun c => ?_) g
    (fun f np => sub_eq_zero.mpr (h f np))).2
  · exact (T.word_iff _).mpr (sub_mem ((T.word_iff _).mp (xw z)) ((T.word_iff _).mp (yw z)))
  · rw [patch_sub, map_sub, xo, yo, sub_self]

lemma sol_bits :
    bits (T.Sol R) = ∑ f : T.Face R, if T.pivot g f.1 then 0 else bits (T.D f.1) := by
  have e : Function.Bijective (fun b : T.Sol R => T.take R g b.val) := by
    refine ⟨fun _ _ e => T.sol_inj R g _ _ (fun f np => congrFun e ⟨f, np⟩), fun u => ?_⟩
    obtain ⟨⟨p, b⟩, e⟩ := (T.route_bij R g).surjective (0, u)
    obtain ⟨sync, out⟩ := Prod.mk.inj e
    exact ⟨⟨b, fun z => T.encode (p z), fun z => (T.word_iff _).mpr ⟨_, rfl⟩,
      fun y => congrFun sync y⟩, out⟩
  rw [← free_bits, bits, bits, Nat.card_congr (Equiv.ofBijective _ e)]

def face (f : T.Face R) := loc T.site f.2.val
def radius := ∑ i, ‖T.site i‖

lemma radius_nn : 0 ≤ T.radius := by unfold radius; positivity

lemma face_bound (f : T.Face R) : ‖T.face R f‖ ≤ R * T.radius := by
  rw [face, radius, loc, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  apply le_trans (norm_nsmul_le ..)
  gcongr
  exact Nat.lt_succ_iff.mp (f.2.val i).isLt

lemma vol_nn : 0 ≤ T.vol R := by unfold vol; positivity

lemma vol_eq : T.vol R = (R : ℝ) ^ Fintype.card T.Port := by simp [vol, Grid]

lemma skin_nn : 0 ≤ T.skin R := by
  rw [skin, vol_eq, vol_eq, sub_nonneg]
  gcongr; omega

def skinConst : ℝ := 3 ^ Fintype.card T.Port

lemma skin_bound (hr : 1 ≤ R) :
    R * T.skin R ≤ T.vol R * T.skinConst := by
  rw [skin, vol_eq, vol_eq, skinConst, Nat.cast_add, Nat.cast_one]
  generalize Fintype.card T.Port = d
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hr
  induction d with
  | zero => simp
  | succ d ih =>
    have eq (r : ℝ) : r*((r+1)^(d+1) - r^(d+1)) =
        (r+1)*(r*((r+1)^d-r^d)) + r^(d+1) := by ring
    rw [eq]
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity)) _)
    simp only [pow_succ]
    linarith only [
      mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (R:ℝ)^d * (3:ℝ)^d by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := d))
        (show (0:ℝ) ≤ (R:ℝ)^d * R by positivity)]

/-- Boundary flux identity modulo a linear form (of mean zero). -/
lemma flux :
    ∃ e : Plane, ∀ g : Plane,
      (∑ f : T.Face R, (if T.pivot g f.1 then 0 else bits (T.D f.1)) *
        ⟪T.face R f, g⟫) = T.vol R * T.weight g + ⟪e, g⟫ := by
  let openBits := (∑ i, bits (T.D i)) - bits T.Params
  let moment := ∑ i, bits (T.D i) • T.site i
  refine ⟨openBits • ((∑ y : T.Outer R, loc T.site y) -
    ∑ z : T.Grid R, loc T.site z) - T.vol R • moment, fun g => ?_⟩
  let c i := if T.pivot g i then 0 else bits (T.D i)
  have csum : (∑ i, c i) = openBits := T.nonpivot_bits g
  have orig : (∑ i, c i * ⟪T.site i, g⟫) = ⟪moment, g⟫ - T.weight g := by
    rw [weight, show moment = ∑ i, bits (T.D i) • T.site i from rfl, sum_inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T.pivot g i <;> simp [c, h, real_inner_smul_left]
  unfold face
  rw [T.sum_face R (fun i y => c i * ⟪loc T.site y, g⟫)]
  simp_rw [loc_step, inner_add_left, mul_add, Finset.sum_add_distrib]
  simp only [orig, ← Finset.sum_mul, csum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inner_sub_left, real_inner_smul_left, sum_inner, vol]
  ring

end Tile
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Width
section

/-!
# Widths and directional integrals
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

open MeasureTheory Filter Cap
open scoped Real

instance : IsFiniteMeasure turn := by unfold turn; infer_instance

lemma turn_int {f : ℝ → ℝ} (h : Continuous f) : Integrable f turn :=
  h.integrableOn_Ioc

@[simp] lemma turn_real : turn.real Set.univ = 2 * π := by
  simp [turn, measureReal_def, Real.pi_pos.le]

lemma dir_cont : Continuous dir := by
  unfold dir
  fun_prop

lemma norm_dir (t : ℝ) : ‖dir t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, dir, Real.cos_sq_add_sin_sq]

lemma phase (x : Plane) : ∃ θ, ∀ t, ⟪x, dir t⟫ = ‖x‖ * Real.sin (t + θ) := by
  let z : ℂ := ⟨x 1, x 0⟩
  have norm : ‖x‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, z, ← sq, add_comm]
  refine ⟨z.arg, fun t => ?_⟩
  rw [norm, Real.sin_add]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  change z.im * Real.cos t + z.re * Real.sin t = _
  linear_combination -Real.sin t * Complex.norm_mul_cos_arg z -
    Real.cos t * Complex.norm_mul_sin_arg z

lemma generic_vec {x : Plane} (hx : x ≠ 0) : ∀ᵐ t ∂turn, ⟪x, dir t⟫ ≠ 0 := by
  apply ae_restrict_of_ae
  apply (Set.Countable.measure_zero _ volume)
  obtain ⟨θ, e⟩ := phase x
  apply (Set.countable_range (fun n : ℤ => n * π - θ)).mono
  intro t ht
  have : Real.sin (t + θ) = 0 := by simpa [e, hx] using ht
  obtain ⟨n, h⟩ := Real.sin_eq_zero_iff.mp this
  exact ⟨n, sub_eq_iff_eq_add.mpr h⟩

lemma generic (S : Finset Plane) :
    ∀ᵐ t ∂turn, Set.InjOn (fun x => ⟪x, dir t⟫) (S : Set Plane) := by
  suffices ∀ᵐ t ∂turn, ∀ x y : S, ⟪x.val, dir t⟫ = ⟪y.val, dir t⟫ → x.val = y.val by
    exact this.mono fun t h _ hx _ hy => h ⟨_, hx⟩ ⟨_, hy⟩
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
  by_cases e : x.val = y.val
  · simp [e]
  simpa [e, inner_sub_left, sub_eq_zero] using generic_vec (sub_ne_zero.mpr e)

lemma translate {f : ℝ → ℝ} (h : Function.Periodic f (2*π)) (s : ℝ) :
    ∫ t, f (t+s) ∂turn = ∫ t, f t ∂turn := by
  simp only [turn, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using h.intervalIntegral_add_eq s 0

lemma antipode (f : Plane → ℝ) :
    ∫ t, f (-dir t) ∂turn = ∫ t, f (dir t) ∂turn := by
  have h (t) : -dir t = dir (t+π) := by ext i; fin_cases i <;> simp [dir]
  simp_rw [h]
  exact translate (f := fun t => f (dir t)) (fun t => by simp [dir]) _

lemma linear_avg (x : Plane) : ∫ t, ⟪x, dir t⟫ ∂turn = 0 := by
  have := antipode (fun g => ⟪x, g⟫)
  simp only [inner_neg_right, integral_neg] at this
  linarith

lemma pos_avg (x : Plane) : ∫ t, max ⟪x, dir t⟫ 0 ∂turn = ‖x‖ * 2 := by
  let f := fun t => max (Real.sin t) 0
  obtain ⟨θ, e⟩ := phase x
  have e' (t) : max ⟪x, dir t⟫ 0 = ‖x‖ * f (t+θ) := by
    simp [e, f, mul_max_of_nonneg _ _ (norm_nonneg _)]
  simp_rw [e']
  rw [integral_const_mul, translate (fun t => by simp [f])]
  refine congrArg _ ?_
  have c : Continuous f := by unfold f; fun_prop
  rw [turn, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 π) (c.intervalIntegrable π _)]
  have a : Set.EqOn f Real.sin (Set.uIcc 0 π) := by
    rw [Set.uIcc_of_le Real.pi_pos.le]
    exact fun _ h => max_eq_left (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  have b : Set.EqOn f (fun _ => 0) (Set.uIcc π (2*π)) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    rintro t ⟨lo, hi⟩
    apply max_eq_right
    rw [← sub_add_cancel t π, Real.sin_add_pi]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [intervalIntegral.integral_congr a, intervalIntegral.integral_congr b, integral_sin]
  norm_num

lemma support_cont (S : Finset Plane) : Continuous (support S) := by
  unfold support
  split <;> fun_prop

lemma support_int (S : Finset Plane) : Integrable (fun t => support S (dir t)) turn :=
  turn_int ((support_cont _).comp dir_cont)

lemma width_integral (S : Finset Plane) : width S = (∫ t, support S (dir t) ∂turn) / 2 := by
  let := (Sweep.finite S).fintype
  have e := integral_congr_ae (μ := turn) (.of_forall fun t => Sweep.sweep S (dir t))
  have hi : Integrable (fun t => support S (-dir t)) turn :=
    turn_int ((support_cont _).comp dir_cont.neg)
  rw [integral_add (support_int S) hi,
    antipode, integral_finsetSum _ (fun _ _ => turn_int (by have := dir_cont; fun_prop))] at e
  simp only [pos_avg, ← Finset.sum_mul] at e
  rw [← Sweep.formula]
  change (∑ᶠ e : Sweep.sides S, dist e.val.1 e.val.2) / _ = _
  simp only [finsum_eq_sum_of_fintype, dist_eq_norm_sub']
  linarith

lemma inner_bound (x : Plane) (t : ℝ) : |⟪x, dir t⟫| ≤ ‖x‖ := by
  simpa [norm_dir] using abs_real_inner_le_norm x (dir t)

lemma width_bound {S : Finset Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, ‖x‖ ≤ r) : width S ≤ π * r := by
  rw [width_integral]
  have e := integral_mono (support_int S) (integrable_const r) (fun t => by
    unfold support
    split
    · exact Finset.sup'_le _ _ fun x hx => ((le_abs_self _).trans (inner_bound x t)).trans (h _ hx)
    exact hr)
  rw [integral_const, turn_real, smul_eq_mul] at e
  linarith

lemma Block.pivot_measurable (B : Block) (i) : MeasurableSet {t | B.pivot (dir t) i} := by
  have m : Measurable (fun t j => B.earlier (dir t) j i) := by
    unfold earlier
    have := dir_cont
    have := dir_cont.measurable
    fun_prop
  exact measurableSet_setOfPred.mpr ((measurable_of_countable
    (f := fun p : Fin B.m → Prop => B.col i ∉ Submodule.span ℚ (B.col '' {j| p j}))).comp m)

namespace Tile
variable (T : Tile)

lemma pivot_measurable (i) : MeasurableSet {t | T.pivot (dir t) i} :=
  (T.block i.1).pivot_measurable i.2

lemma weight_int : Integrable (fun t => T.weight (dir t)) turn := by
  unfold weight
  apply integrable_finsetSum
  intro i _
  exact (turn_int (by have := dir_cont; fun_prop)).indicator (T.pivot_measurable i)

/-! ## Poles

Use chambers indexed by positive wall subsets realized by vectors, including
degenerate chambers. The pole is the corresponding point on a zonotope:
signed sum. The label is an actual vector with the given comparison pattern.
-/

def wall : T.Port × T.Port ⊕ Fin 2 → Plane := Sum.elim
  (fun ij => T.site ij.1 - T.site ij.2)
  (fun i => EuclideanSpace.single i T.radius)

def chamber (g : Plane) : Set (T.Port × T.Port ⊕ Fin 2) :=
  {i | 0 < ⟪T.wall i, g⟫}

abbrev Pole := Set.range T.chamber

def label (v : T.Pole) : Plane := v.prop.choose

def pole (v : T.Pole) : Plane :=
  ∑ i, if i ∈ v.val then T.wall i else -T.wall i

def best (g : Plane) : T.Pole := ⟨T.chamber g, g, rfl⟩

def poles : Finset Plane := Finset.univ.image T.pole

def h (t : ℝ) := support T.poles (dir t)

lemma h_cont : Continuous T.h := by
  have m (S : Finset Plane) : Continuous (fun t => support S (dir t)) :=
    (support_cont _).comp dir_cont
  exact m T.poles
lemma h_int : Integrable T.h turn := turn_int T.h_cont

lemma mem_poles (v) : T.pole v ∈ T.poles := Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma poles_nonempty : T.poles.Nonempty := ⟨_, T.mem_poles (T.best 0)⟩

lemma pole_le (v) (t) : ⟪T.pole v, dir t⟫ ≤ T.h t :=
  le_support (T.mem_poles v) _

lemma sum_le_h (t) : (∑ i, |⟪T.wall i, dir t⟫|) ≤ T.h t := by
  apply le_trans _ (T.pole_le (T.best (dir t)) t)
  rw [pole, sum_inner]
  apply Finset.sum_le_sum
  intro i _
  simp only [best, chamber, Set.mem_ofPred]
  split
  next h => exact (abs_of_pos h).le
  next h => rw [inner_neg_left, abs_of_nonpos (le_of_not_gt h)]

lemma h_lower (t) : T.radius ≤ T.h t := by
  apply le_trans _ (T.sum_le_h t)
  rw [Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le (by positivity)
  simp [wall, Fin.sum_univ_two, dir, PiLp.inner_apply]
  rw [abs_of_nonneg T.radius_nn, ← add_mul, mul_comm]
  apply le_mul_of_one_le_right T.radius_nn
  nlinarith [sq_abs (Real.cos t), sq_abs (Real.sin t), Real.cos_sq_add_sin_sq t,
    abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]

lemma label_best (g : Plane) (i : T.Port) :
    T.pivot (T.label (T.best g)) i ↔ T.pivot g i := by
  let z := T.label (T.best g)
  have e (j k) :
      ⟪T.site k, z⟫ < ⟪T.site j, z⟫ ↔ ⟪T.site k, g⟫ < ⟪T.site j, g⟫ := by
    have hp : T.chamber z = T.chamber g := (T.best g).prop.choose_spec
    simpa [chamber, wall, inner_sub_left] using Set.ext_iff.mp hp (.inl (j, k))
  have hp (j) : (T.block i.1).earlier (T.label (T.best g)) j i.2 ↔
      (T.block i.1).earlier g j i.2 := by
    have a := e ⟨_, j⟩ i
    have b := e i ⟨_, j⟩
    simp only [site, z] at a b
    unfold Block.earlier
    simp only [le_antisymm_iff, ← not_lt, a, b]
  simp only [pivot, Block.pivot, hp]

lemma unique_max : ∀ᵐ t ∂turn, ∀ v,
    T.h t ≤ ⟪T.pole v, dir t⟫ → v = T.best (dir t) := by
  have m : ∀ᵐ t ∂turn, ∀ i, T.wall i ≠ 0 → ⟪T.wall i, dir t⟫ ≠ 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun _ => generic_vec (by assumption)
  refine m.mono fun t ht v e => ?_
  have bound i : ⟪if i ∈ v.val then T.wall i else -T.wall i, dir t⟫ ≤
      |⟪T.wall i, dir t⟫| := by
    split
    · exact le_abs_self _
    · rw [inner_neg_left]; exact neg_le_abs _
  rw [pole, sum_inner] at e
  have each := (Finset.sum_eq_sum_iff_of_le (fun i _ => bound i)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => bound i) ((T.sum_le_h t).trans e))
  apply Subtype.ext
  ext i
  change i ∈ v.val ↔ 0 < ⟪T.wall i, dir t⟫
  specialize each i (Finset.mem_univ _)
  split at each
  next h =>
    refine iff_of_true h (lt_of_le_of_ne (by rw [each]; exact abs_nonneg _) (Ne.symm (ht i ?_)))
    have h' : 0 < ⟪T.wall i, T.label v⟫ := show i ∈ T.chamber (T.label v) from
      (v.prop.choose_spec.symm ▸ h)
    intro he
    simp [he] at h'
  next h =>
    rw [inner_neg_left] at each
    exact iff_of_false h (by linarith [abs_nonneg ⟪T.wall i, dir t⟫])

/-! ## Distant width estimate -/

variable (H : ℕ)

def bad : Set ℝ := {t | ∃ v i,
    T.pivot (dir t) i ∧ ¬ T.pivot (T.label v) i ∧
    H * (T.h t - ⟪T.pole v, dir t⟫) < T.h t + T.radius}

def residual : ℝ → ℝ := (T.bad H).indicator (fun t => T.h t + T.radius)

lemma residual_int : Integrable (T.residual H) turn := by
  apply (turn_int (T.h_cont.add continuous_const)).indicator
  unfold bad
  simp_rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro v
  apply MeasurableSet.iUnion
  intro i
  simp_rw [Set.ofPred_and]
  apply (T.pivot_measurable i).inter
  apply MeasurableSet.inter (MeasurableSet.const _)
  have := T.h_cont.measurable
  have := dir_cont.measurable
  apply measurableSet_lt <;> fun_prop

lemma base_nn (t) : 0 ≤ T.h t + T.radius := add_nonneg (T.radius_nn.trans (T.h_lower _)) T.radius_nn

lemma residual_nn (t) : 0 ≤ T.residual H t :=
  Set.indicator_nonneg (fun _ _ => T.base_nn _) _

def err := (∫ t, T.residual H t ∂turn) / 2

lemma err_nn : 0 ≤ T.err H := div_nonneg (integral_nonneg (T.residual_nn _)) (by norm_num)

lemma err_limit : Tendsto T.err atTop (nhds 0) := by
  have lim : ∀ᵐ t ∂turn, Tendsto (fun n => T.residual n t) atTop (nhds 0) := by
    refine T.unique_max.mono fun t hu => ?_
    have e : ∀ᶠ n in atTop, ∀ v, v ≠ T.best (dir t) →
        T.h t + T.radius ≤ (n:ℕ) * (T.h t - ⟪T.pole v, dir t⟫) := by
      refine eventually_all.mpr fun v => eventually_all.mpr fun hv => ?_
      have g := sub_pos.mpr (lt_of_not_ge fun h => hv (hu v h))
      filter_upwards [eventually_ge_atTop ⌈(T.h t + T.radius) / _⌉₊] with n hn
      exact (div_le_iff₀ g).mp (Nat.ceil_le.mp hn)
    apply tendsto_const_nhds.congr'
    refine e.mono fun n hn => Eq.symm (Set.indicator_of_notMem ?_ _)
    rintro ⟨v, i, p, np, lt⟩
    exact lt.not_ge (hn _ (by rintro rfl; exact np ((T.label_best _ _).mpr p)))
  have bound n : ∀ᵐ t ∂turn, ‖T.residual n t‖ ≤ T.h t + T.radius :=
    .of_forall fun t => by
      rw [Real.norm_of_nonneg (T.residual_nn ..)]
      unfold residual Set.indicator
      split
      · exact le_rfl
      exact T.base_nn _
  unfold err
  simpa using (tendsto_integral_of_dominated_convergence (f := fun _ => 0) _
    (fun n => (T.residual_int n).aestronglyMeasurable) (T.h_int.add (integrable_const _))
    bound lim).div_const 2

/-- Pole set at scale. -/
def ringAt (k : ℝ) := Finset.univ.image (fun v => k • T.pole v)

lemma ring_nonempty (k) : (T.ringAt k).Nonempty :=
  Finset.univ_nonempty.image _

lemma ring_support {k : ℝ} (hk : 0 ≤ k) (t) :
    support (T.ringAt k) (dir t) = k * T.h t := by
  apply le_antisymm
  · rw [support, dite_eq_left (T.ring_nonempty k)]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (T.pole_le v t) hk
  obtain ⟨x, hx, e⟩ := Sweep.xmax T.poles_nonempty (dir t)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
  rw [h, ←e, Sweep.X_eq, ← real_inner_smul_left]
  apply le_support; exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

lemma ring_width {k : ℝ} (hk : 0 ≤ k) :
    width (T.ringAt k) = k * width T.poles := by
  simp only [width_integral, ring_support T hk, integral_const_mul, h, mul_div_assoc]

variable (R : ℕ)

def src (v : T.Pole) := ((R:ℝ) * H) • T.pole v

def core := T.ringAt ((R:ℝ)*H)

/-- Sites for the symbol-extension. On pivots no extension needed. -/
def echo (f : T.Face R) (v) :=
  if T.pivot (T.label v) f.1 then T.src H R v
  else ((R:ℝ)*(H+1)) • T.pole v - T.face R f

def more (f : T.Face R) := T.core H R ∪ Finset.univ.image (T.echo H R f)

def surcharge := ∑ f : T.Face R,
  bits (T.D f.1) * (width (T.more H R f) - width (T.core H R))

lemma mem_core (v) : T.src H R v ∈ T.core H R :=
  Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

lemma more_nonempty (f) : (T.more H R f).Nonempty :=
  (T.ring_nonempty _).mono Finset.subset_union_left

private lemma residual_case (t : ℝ) (v : T.Pole) (i : T.Port)
    (p : T.pivot (dir t) i) (np : ¬ T.pivot (T.label v) i) :
    T.residual H t = T.h t + T.radius ∨
      T.h t + T.radius ≤ H * (T.h t - ⟪T.pole v, dir t⟫) := by
  by_cases h : t ∈ T.bad H
  · exact Or.inl (Set.indicator_of_mem h _)
  · right
    simp only [bad, Set.mem_setOf_eq, not_exists, not_and, not_lt] at h
    exact h v i p np

lemma more_support (f) (t) :
    support (T.more H R f) (dir t) - support (T.core H R) (dir t) ≤
    (if T.pivot (dir t) f.1 then 0 else R * T.h t - ⟪T.face R f, dir t⟫) +
      R * T.residual H t := by
  have fx := abs_le.mp ((inner_bound (T.face R f) t).trans (T.face_bound R f))
  have rp : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hp : (0:ℝ) ≤ H := Nat.cast_nonneg _
  have tail : 0 ≤ R * T.residual H t := mul_nonneg rp (T.residual_nn ..)
  obtain ⟨x, hx, e⟩ := Sweep.xmax (T.more_nonempty H R f) (dir t)
  rw [←e, Sweep.X_eq]

  by_cases hr : x ∈ T.core H R
  · apply (sub_nonpos.mpr (le_support hr _)).trans
    refine add_nonneg ?_ tail
    split
    · exact le_rfl
    exact sub_nonneg.mpr (fx.2.trans (mul_le_mul_of_nonneg_left (T.h_lower t) rp))
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hx).resolve_left hr)
  have np : ¬ T.pivot (T.label v) f.1 := by
    intro h
    rw [echo, ite_eq_left h] at hr
    exact hr (T.mem_core H R v)
  rw [echo, ite_eq_right np, inner_sub_left, real_inner_smul_left,
    core, ring_support T (mul_nonneg rp hp)]
  have hv := mul_le_mul_of_nonneg_left (T.pole_le v t)
    (mul_nonneg rp (add_nonneg hp zero_le_one))
  split
  next p =>
    rcases T.residual_case H t v f.1 p np with e|ge
    · rw [e]
      linarith only [hv, fx.1]
    · linarith only [tail, fx.1,
        mul_le_mul_of_nonneg_left ge rp,
        mul_le_mul_of_nonneg_left (T.pole_le v t) rp]
  linarith only [hv, tail]

def charge (f : T.Face R) (t : ℝ) :=
  bits (T.D f.1) * (support (T.more H R f) (dir t) - support (T.core H R) (dir t))

lemma charge_int (f) : Integrable (T.charge H R f) turn := by
  unfold charge
  exact Integrable.const_mul ((support_int _).sub (support_int _)) _

lemma charge_sum :
    (∫ t, ∑ f, T.charge H R f t ∂turn) / 2 = T.surcharge H R := by
  rw [integral_finsetSum _ (fun _ _ => T.charge_int ..), Finset.sum_div, surcharge]
  apply Finset.sum_congr rfl
  intro f _
  simp only [charge, integral_const_mul, integral_sub (support_int _) (support_int _),
    mul_div_assoc, sub_div, width_integral]

lemma charge_bound (t) :
    ∑ f, T.charge H R f t ≤
    (bits (T.Sol R) * R) * T.h t -
    (∑ f : T.Face R, (if T.pivot (dir t) f.1 then 0 else bits (T.D f.1)) *
      ⟪T.face R f, dir t⟫) +
    (bits (T.Rim R) * R) * T.residual H t := by
  rw [T.sol_bits R (dir t), bits_pi]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  refine (mul_le_mul_of_nonneg_left (T.more_support H R f t) (bits_nonneg (T.D f.1))).trans ?_
  split <;> exact le_of_eq (by ring)

lemma surcharge_bound :
    T.surcharge H R ≤
    bits (T.Sol R) * R * width T.poles - T.vol R * T.w +
    bits (T.Rim R) * R * T.err H := by
  obtain ⟨e, he⟩ := T.flux R
  have p (t) := T.charge_bound H R t
  simp_rw [he] at p
  have i₀ := T.h_int.const_mul (bits (T.Sol R) * R)
  have i₁ := T.weight_int.const_mul (T.vol R)
  have i₂ : Integrable (fun t => ⟪e, dir t⟫) turn := turn_int (by have := dir_cont; fun_prop)
  have i₃ := (T.residual_int H).const_mul (bits (T.Rim R) * R)
  have le := integral_mono (integrable_finsetSum _ fun _ _ => T.charge_int ..)
    ((i₀.sub (i₁.add i₂)).add i₃) p
  rw [integral_add' (i₀.sub (i₁.add i₂)) i₃, integral_sub' i₀ (i₁.add i₂), integral_add' i₁ i₂,
    linear_avg, add_zero, integral_const_mul, integral_const_mul, integral_const_mul] at le
  rw [← charge_sum, width_integral, w, err]
  exact (div_le_div_of_nonneg_right le zero_le_two).trans
    (by simp [add_div, sub_div, mul_div_assoc, h])

lemma rim_bits : bits (T.Rim R) = T.skin R * bits T.X := by
  rw [bits_pi, bits_pi]
  exact T.sum_face' R (fun i => bits (T.D i))

def target (v : T.Pole) := ((R:ℝ)*(H+1)/2) • T.pole v

def shell := T.ringAt ((R:ℝ)*(H+1)/2)

/-- Choose a shell number. Width budget uniformly in grid size. -/
lemma width_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ R : ℕ, 1 ≤ R →
      bits (T.Sol R) * width (T.core H R) + T.surcharge H R ≤
      2 * bits (T.Sol R) * width (T.shell H R) - T.vol R * (T.w - ε) := by
  have lim := T.err_limit.const_mul (T.skinConst * bits T.X)
  rw [mul_zero] at lim
  obtain ⟨H, he⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  change T.skinConst * bits T.X * T.err H < ε at he
  refine ⟨H, fun R hR => ?_⟩
  have step : bits (T.Rim R) * R * T.err H ≤ T.vol R * ε := by
    rw [rim_bits]
    apply le_trans _ (mul_le_mul_of_nonneg_left he.le (T.vol_nn R))
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (T.skin_bound R hR) (bits_nonneg T.X))
      (T.err_nn H)]
  rw [core, shell, ring_width T (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    ring_width T (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)) zero_le_two)]
  linarith only [step, T.surcharge_bound H R]

/-- Midpoint endpoint radius constant. -/
def span := T.radius + (H+1) * ∑ v, ‖T.pole v‖ + 1

lemma span_gt : T.radius < T.span H := by
  unfold span
  exact (le_add_of_nonneg_right (by positivity)).trans_lt (lt_add_one _)

lemma span_pos : 0 < T.span H := T.radius_nn.trans_lt (T.span_gt H)

lemma face_le (f) : ‖T.face R f‖ ≤ R * T.span H :=
  (T.face_bound ..).trans (mul_le_mul_of_nonneg_left (T.span_gt H).le (Nat.cast_nonneg _))

lemma echo_le (f v) : ‖T.echo H R f v‖ ≤ R * T.span H := by
  have rp := Nat.cast_nonneg (α := ℝ) R
  have hp := Nat.cast_nonneg (α := ℝ) H
  have single := Finset.single_le_sum (f := fun w => ‖T.pole w‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
  have m := mul_le_mul_of_nonneg_left single (mul_nonneg rp (add_nonneg hp zero_le_one))
  unfold echo span
  split
  · rw [src, norm_smul, Real.norm_of_nonneg (mul_nonneg rp hp)]
    linarith only [m, rp, mul_nonneg rp (norm_nonneg (T.pole v)), mul_nonneg rp T.radius_nn]
  · apply (norm_sub_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg rp (add_nonneg hp zero_le_one))]
    linarith only [m, rp, T.face_bound R f]

end Tile
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Kernel
section

/-!
# Pairing two routing kernels
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

open Reso

theorem ready_pre {A B : Reso} {p c : ℝ} (h : A.Gives B 0 0)
    (g : B.Ready p c) : A.Ready p c := by
  intro ε he
  obtain ⟨C, q, d, e⟩ := g ε he
  exact ⟨C, q, d, e.mono fun n r => r.pre (h.pow0 n)⟩

theorem ready_mul {A B : Reso} {p q a b : ℝ}
    (h : A.Ready p a) (g : B.Ready q b) : (A.mul B).Ready (p+q) (a+b) := by
  intro ε he
  obtain ⟨C, r, d, e⟩ := h _ (half_pos he)
  obtain ⟨D, s, t, f⟩ := g _ (half_pos he)
  refine ⟨_, _, d.mul t, ?_⟩
  filter_upwards [e, f] with n u v
  have sp := (Gives.equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩)
    (fun x => Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2))).1
  exact (((u.mul v).pre sp).post (Gives.fold_mul ..)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

section

variable {X : Type} [Fintype X]

/-- Second half of a protocol. -/
def Cash (L : Layout Plane X) (P : X → ℂ) (gain upgrade mass : ℝ) : Prop :=
  ∃ (A : Reso) (w : ℝ) (m : X × A.X → ℂ),
    A.Ready w upgrade ∧
    (∀ p, m p ∈ ints) ∧
    FTP (L.prod A.L) m (w - gain) ∧
    (∀ y, ∑ x, P x * m (x, y) = A.T y) ∧
    ∑ y, ∑ x, ‖m (x, y)‖ ≤ (2:ℝ)^mass

lemma Cash.mono {L : Layout Plane X} {P : X → ℂ} {g u m g' u' m' : ℝ}
    (h : Cash L P g u m) (hg : g' ≤ g) (hu : u ≤ u') (hm : m ≤ m') :
    Cash L P g' u' m' := by
  obtain ⟨A, w, k, r, i, p, s, b⟩ := h
  exact ⟨A, w, k, r.mono le_rfl hu, i,
    flatTest_iff.mpr (fun v hv => (flatTest_iff.mp p v hv).mono (sub_le_sub_left hg _)), s,
    b.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm)⟩

variable {Y B : Type}

namespace Pair

variable (P : X → ℂ) (k : B → X × Y → ℂ) (a b : B → ℝ)

def act (i : B) (y : Y) := ∑ x, P x * k i (x, y)

def term (ij : B × B) : X × (Y × Y) → ℂ :=
  if a ij.1 + b ij.2 ≤ a ij.2 + b ij.1 then
    fun z => k ij.1 (z.1, z.2.1) * act P k ij.2 z.2.2

  else fun z => k ij.2 (z.1, z.2.2) * act P k ij.1 z.2.1

lemma entry_int (kp : ∀ i xy, k i xy ∈ ints) (pp : ∀ x, P x ∈ ints)
    (ij z) : term P k a b ij z ∈ ints := by
  have ac i y : act P k i y ∈ ints :=
    Subring.sum_mem _ (fun _ _ => mul_mem (pp _) (kp ..))
  unfold term; split <;> exact mul_mem (kp ..) (ac ..)

lemma entry_action (ij : B × B) (u v : Y) :
    ∑ x, P x * term P k a b ij (x, u, v) = act P k ij.1 u * act P k ij.2 v := by
  unfold term
  split
  · simp only [← mul_assoc, ← Finset.sum_mul]; rfl
  · simp only [← mul_assoc, ← Finset.sum_mul]; exact mul_comm ..

lemma entry_bound (pp : ∀ x, ‖P x‖ ≤ 1) (ij : B × B) (u v : Y) :
    ∑ x, ‖term P k a b ij (x, u, v)‖ ≤
    (∑ x, ‖k ij.1 (x, u)‖) * (∑ x, ‖k ij.2 (x, v)‖) := by
  have ac i y : ‖act P k i y‖ ≤ ∑ x, ‖k i (x, y)‖ := by
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pp x)
  unfold term
  split <;> simp only [norm_mul, ← Finset.sum_mul]
  · exact mul_le_mul_of_nonneg_left (ac ..) (by positivity)
  · exact (mul_le_mul_of_nonneg_left (ac ..) (by positivity)).trans (mul_comm ..).le

lemma entry_cost [Nonempty X] [Finite Y] [Nonempty Y] {L M : Layout Plane X}
    {N : Layout Plane Y} {v : Profile} {p c : ℝ}
    (ka : ∀ i, Cost v (L.prod N) (k i) (a i))
    (kb : ∀ i, Cost v (M.prod N) (k i) (b i))
    (kc : ∀ i, (a i + b i)/2 ≤ c)
    (pp : Cost v M P p)
    (ij) : Cost v (L.prod (N.prod N)) (term P k a b ij) (2*c + p) := by
  have ac i : Cost v N (act P k i) (p + b i) := pp.act (kb i)
  have fst := L.local_fst (N.prod N)
  have l := (N.local_fst N).comp (L.local_snd _)
  have r := (N.local_snd N).comp (L.local_snd _)
  unfold term
  split
  · exact (((ka ij.1).pull (fst.prod l)).mul ((ac ij.2).pull r)).mono (by linarith [kc ij.1, kc ij.2])
  · exact (((ka ij.2).pull (fst.prod r)).mul ((ac ij.1).pull l)).mono (by linarith [kc ij.1, kc ij.2])

variable [Fintype B]

lemma total_bound [Fintype Y] {m : ℝ} (pp : ∀ x, ‖P x‖ ≤ 1)
    (h : ∑ i, ∑ u, ∑ x, ‖k i (x, u)‖ ≤ (2:ℝ)^m) :
    ∑ y, ∑ x, ‖(∑ ij, term P k a b ij) (x, y)‖ ≤ (2:ℝ)^(2*m) := by
  rw [two_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]

  apply le_trans _ (mul_le_mul h h (by positivity) (by positivity))
  rw [Finset.sum_comm (f := fun i u => ∑ x, ‖k i (x, u)‖), Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum fun v _ => ?_)
  simp only [Finset.sum_apply]
  refine (Finset.sum_le_sum fun x _ => norm_sum_le ..).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => entry_bound P k a b pp ..)

end Pair

open Pair

variable [Nonempty X] [Fintype B] [Nonempty B]

/-- Exchange lemma. A tensor `P` at layouts `L` and `M`.
It can be manufactured (`supplied`) at `M`.
A sum of kernel branches `k` takes `P` to a valuable resource `A`.
Each branch has its own pair of price bounds in the two layouts; they
satisfy a common budget only **on average** over the two layouts.

We can actually take the average! Pair two branch expansions. Assign
each pair's two inputs to layouts in the cheaper of the two permutations.
Obtain an integral, norm-controlled kernel taking `P` at `L` to two copies
of `A`; paying supply cost, two averaged costs and sum overhead.
-/
lemma exchange {L M : Layout Plane X} {P : X → ℂ}
    {p c val u m : ℝ} {S : Finset Plane}
    (supplied : FTP M P p) (bd : ∀ x, ‖P x‖ ≤ 1) (int : ∀ x, P x ∈ ints)
    (ls : L.supp ⊆ S)
    (A : Reso) (ready : A.Ready val u) (rs : A.L.supp ⊆ S)
    (k : B → X × A.X → ℂ) (ki : ∀ i z, k i z ∈ ints)
    (send : ∀ y, ∑ x, P x * ∑ i, k i (x, y) = A.T y)
    (mass : ∑ i, ∑ y, ∑ x, ‖k i (x, y)‖ ≤ (2:ℝ)^m)
    (price : ∀ i, ∃ a b, FTP (L.prod A.L) (k i) a ∧ FTP (M.prod A.L) (k i) b ∧
      (a+b)/2 ≤ c) :

    Cash L P (2*(val - c - width S * bits B) - p) (2*u) (2*m) := by
  choose a b ka kb kc using price
  rw [two_mul u]
  refine ⟨A.mul A, val+val, (∑ ij, term P k a b ij : X × A.X × A.X → ℂ),
    ready_mul ready ready, ?_, ?_, ?_,
    total_bound P k a b bd mass⟩
  · intro (z : X × A.X × A.X); rw [Finset.sum_apply]
    exact Subring.sum_mem _ (fun ij _ => entry_int P k a b ki int ij z)
  · refine flatTest_iff.mpr fun v hv => ?_
    have ls' : (L.prod (A.L.prod A.L)).supp ⊆ S :=
      (Layout.supp_prod ..).trans (Set.union_subset ls
        ((Layout.supp_prod ..).trans (Set.union_subset rs rs)))
    refine (Cost.sum ls' (entry_cost P k a b (fun i => flatTest_iff.mp (ka i) v hv)
      (fun i => flatTest_iff.mp (kb i) v hv) kc (flatTest_iff.mp supplied v hv))).mono ?_
    rw [hv.overhead, bits_prod]
    exact le_of_eq (by ring)
  · have tr y : ∑ i, act P k i y = A.T y := by
      rw [← send]
      simp only [act, Finset.mul_sum]
      exact Finset.sum_comm
    rintro ⟨y, z⟩
    change ∑ x, P x * (∑ ij, term P k a b ij) (x, y, z) = A.T y * A.T z
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [entry_action, Fintype.sum_prod_type, ← tr, Finset.sum_mul_sum]

end

namespace Mid

open MixedTate.Obstruction.Relay

abbrev Letters (n : ℕ) := Fin (2^(n^30))

abbrev Box (n) := Device n (Letters n)

lemma boxes (relay : Principle) (n : ℕ) (hn : 10^8 ≤ (n:ℝ)) : Nonempty (Box n) :=
  relay n hn _ (Fintype.card_fin _)

variable {n : ℕ}

def center (u : Bool → Plane) := midpoint ℝ (u false) (u true)

lemma center_dist (u : Bool → Plane) (b) :
    dist (u b) (center u) = dist (u false) (u true) / 2 := by
  rw [center]
  cases b
  · rw [dist_left_midpoint]; norm_num; ring
  · rw [midpoint_comm, dist_left_midpoint, dist_comm]; norm_num; ring

variable (D : Box n)

def value (u : Bool → Plane) := dist (u false) (u true) * bits D.C

def cat (u : Bool → Plane) := Layout.wire (u false) (u true) D.C

def bundle (u : Bool → Plane) (b) :=
  (Layout.wire (u b) (center u) (Letters n)).prod (cat D u)

def part (i : D.Branch) (z : (Letters n × Letters n) × (D.C × D.C)) : ℂ := D.T i z

lemma price {r : ℝ} (hr : 0 < r) (i : D.Branch) (u : Bool → Plane)
    (hu : ∀ b, ‖u b‖ ≤ r) :
    ∃ w : Bool → ℝ,
      (w false + w true)/2 ≤ value D u + r*n^2 ∧
      ∀ b, FTP (bundle D u b) (part D i) (w b) := by
  have d (x y : Plane) : dist (r⁻¹ • x) (r⁻¹ • y) = dist x y / r := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]; ring
  obtain ⟨w, c, h⟩ := D.price i (fun b => r⁻¹ • u b) (r⁻¹ • center u)
    (fun b => by rw [d, d, center_dist]; ring)
    (by rw [d, div_le_iff₀ hr]; linarith [dist_le_norm_add_norm (u false) (u true), hu false, hu true])

  refine ⟨fun b => r * w b, ?_, fun b => ?_⟩
  · rw [d] at c
    rw [← mul_add, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left c hr.le).trans ?_
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
    exact le_rfl
  have tr := (h b).map (fun x => r • x) hr.le
    (fun s t => by rw [dist_smul₀, Real.norm_of_nonneg hr.le])
  simp only [Layout.wire, Layout.map_prod, Layout.map_atom, smul_inv_smul₀ hr.ne'] at tr
  exact flatTest_iff.mpr fun _ hv => hv.good.tp tr

lemma part_sum (x y : Letters n) (z : D.C × D.C) :
    ∑ i, part D i ((x, y), z) = if x = y then wire D.C ℂ z else 0 := by
  simp only [part, ← Int.cast_sum, ← Finset.sum_apply, D.sum, tmul, wire]
  split <;> simp

def total := ∑ i, ∑ z, ‖part D i z‖
def load := Real.logb 2 (total D + 1)

lemma total_nn : 0 ≤ total D := by unfold total; positivity
lemma load_nn : 0 ≤ load D :=
  Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (total_nn _))

/-! ## Product routing -/

variable {J : Type} (X : J → Type)

/-- Resource located pointwise. -/
def obj [Fintype J] [DecidableEq J] [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (s : J → Plane) (P : (∀ j, X j) → ℂ) : Reso where
  X := ∀ j, X j
  L := Layout.pi fun j => Layout.atom (s j) (X j)
  T := P

variable {X} [Fintype J]
variable (emb : ∀ j, X j ↪ Letters n)

def pack (z : (∀ j, X j) × (∀ j, X j) × (J → D.C × D.C)) (j) :=
  ((emb j (z.1 j), emb j (z.2.1 j)), z.2.2 j)

def kernel (i : J → D.Branch) (z) := ∏ j, part D (i j) (pack D emb z j)

lemma kernel_int (i z) : kernel D emb i z ∈ ints :=
  Subring.prod_mem _ fun _ _ => ⟨_, rfl⟩

variable [DecidableEq J]

lemma kernel_sum (x y z) :
    ∑ i, kernel D emb i (x, y, z) = if x = y then ∏ j, wire D.C ℂ (z j) else 0 := by
  unfold kernel
  rw [← Fintype.prod_sum (fun j i => part D i (pack D emb (x, y, z) j))]
  simp only [pack, part_sum, EmbeddingLike.apply_eq_iff_eq]
  split
  next e => simp [e]
  next ne =>
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

variable [∀ j, Fintype (X j)]

lemma mass :
    ∑ i, ∑ y, ∑ x, ‖kernel D emb i (x, y)‖ ≤ (2:ℝ)^(load D * Fintype.card J) := by
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2), load, Real.rpow_logb
    (by norm_num) (by norm_num) (add_pos_of_nonneg_of_pos (total_nn D) zero_lt_one)]
  apply le_trans _ (pow_le_pow_left₀ (total_nn _) (le_add_of_nonneg_right zero_le_one) _)
  rw [← Finset.card_univ, ← Finset.prod_const, total, Fintype.prod_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', Fintype.prod_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (pack D emb))) (fun _ _ _ => by positivity))
  have hi : Function.Injective (pack D emb) := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ e
    simp only [pack, funext_iff, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
      forall_and] at e ⊢
    tauto
  rw [Finset.sum_image hi.injOn]
  simp only [kernel, norm_prod]
  exact le_rfl

variable [∀ j, Nonempty (X j)]
variable (u : J → Bool → Plane) (P : (∀ j, X j) → ℂ)

def side (b) := (obj X (fun j => u j b) P).L
def middle := obj X (fun j => center (u j)) P
def cats := Reso.pi fun j => Cap.edge (u j false) (u j true) D.C
def out := (middle u P).mul (cats D u)
def refund := ∑ j, value D (u j)

lemma done : (cats D u).Done (refund D u) :=
  Done.pi fun _ => Cap.edge_done ..

lemma ready {v w : ℝ} (h : (middle u P).Ready v w) :
    (out D u P).Ready (v + refund D u) w := by
  simpa only [add_zero, out] using ready_mul h (Ready.of_done (Gives.refl _) (done D u))

lemma send (y : (∀ j, X j) × (J → D.C × D.C)) :
    ∑ x, P x * ∑ i, kernel D emb i (x, y) = (out D u P).T y := by
  obtain ⟨y, z⟩ := y
  simp_rw [kernel_sum, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

lemma costs {r : ℝ} (hr : 0 < r) (hu : ∀ j b, ‖u j b‖ ≤ r) (i) :
    ∃ a b,
      FTP ((side u P false).prod (out D u P).L) (kernel D emb i) a ∧
      FTP ((side u P true).prod (out D u P).L) (kernel D emb i) b ∧
      (a+b)/2 ≤ refund D u + Fintype.card J * (r*n^2) := by
  choose w c f using fun j => price D hr (i j) (u j) (hu j)
  have y (b) : FTP ((side u P b).prod (out D u P).L) (kernel D emb i) (∑ j, w j b) := by
    have loc : ((side u P b).prod (out D u P).L).Local
        (Layout.pi (fun j => bundle D (u j) b)) (pack D emb) :=
      fun _ _ _ e j => ⟨⟨fun h => congrArg (emb j) (e.1 j h),
        fun h => congrArg (emb j) (e.2.1 j h)⟩, e.2.2 j⟩
    exact flatTest_iff.mpr (fun v hv => (Cost.pi fun j => flatTest_iff.mp (f j b) v hv).pull loc)
  refine ⟨_, _, y _, y _, ?_⟩
  simpa [refund, ← Finset.sum_div, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => c j)

lemma support {r : ℝ} (hu : ∀ j b, ‖u j b‖ ≤ r) :
    (side u P false).supp ∪ (out D u P).L.supp ⊆ {x | ‖x‖ ≤ r} := by
  have spot (x : Plane) (hx : ‖x‖ ≤ r) (Y : Type) :
      (Layout.atom x Y).supp ⊆ {x | ‖x‖ ≤ r} :=
    (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hx)
  have yc (j) : ‖center (u j)‖ ≤ r := by
    rw [center, midpoint_eq_smul_add, norm_smul]
    norm_num
    linarith [norm_add_le (u j false) (u j true), hu j false, hu j true]
  apply Set.union_subset
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun j => spot _ (hu j false) _)
  refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun j => spot _ (yc j) _)
  exact (Layout.supp_pi _).trans (Set.iUnion_subset fun j =>
    (Layout.supp_prod _ _).trans (Set.union_subset (spot _ (hu j false) _) (spot _ (hu j true) _)))

include emb

open scoped Real

/-- Midpoint routing. If `P` at centers is upgradable for `v` and at side 1
can be supplied at `p`, then `P` at side 0 supports a protocol for
`2*v-p` less a midpoint error proportional to number of legs. -/
theorem route {r p v w : ℝ} (hr : 0 < r) (hu : ∀ j b, ‖u j b‖ ≤ r)
    (pr : FTP (side u P true) P p)
    (up : (middle u P).Ready v w)
    (bin : ∀ x, P x = 0 ∨ P x = 1) :
    Cash (side u P false) P
      (2*v - p - 2*(1+π)*r*n^2*Fintype.card J)
      (2*w) (2*(load D * Fintype.card J)) := by
  have bd x : ‖P x‖ ≤ 1 := by rcases bin x with h|h <;> simp [h]
  have int x : P x ∈ ints := by rcases bin x with h|h <;> simp [h]
  have fin := (side u P false).finite_supp.union (out D u P).L.finite_supp
  refine (exchange (S := fin.toFinset) pr bd int
    (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left)
    _ (ready D u P up)
    (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right)
    _ (kernel_int D emb) (send D emb u P) (mass D emb)
    (costs D emb u P hr hu)).mono ?_ le_rfl le_rfl

  have wb := width_bound hr.le (S := fin.toFinset)
    (fun x hx => support D u P hu (fin.mem_toFinset.mp hx))
  have bb : bits (J → D.Branch) ≤ Fintype.card J * (n:ℝ)^2 := by
    rw [bits_fun, Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_left D.size (Nat.cast_nonneg _)
  linarith only [mul_le_mul wb bb (bits_nonneg _) (mul_nonneg Real.pi_pos.le hr.le)]

end Mid
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary
section

/-!
# Flux protocol from copied boundary tensor
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

/-! ### Representing tensors as histograms -/

variable {Z : Type} [Fintype Z]

/-- Resource representing uniform (counting) measure over hidden state `Z`. -/
def Hist (A : Reso) (f : Z → A.X) : Prop :=
  ∀ g : A.X → ℂ, ∑ x, A.T x * g x = ∑ z, g (f z)

namespace Hist

variable {A B : Reso} {f : Z → A.X} {g : Z → B.X}

lemma mem (h : Hist A f) {x} (hx : A.T x ≠ 0) : x ∈ Set.range f := by
  by_contra hv
  have ne : ∀ z, f z ≠ x := fun z e => hv ⟨z, e⟩
  simpa [ne, hx] using h (fun y => if y = x then 1 else 0)

variable [Nonempty Z]

lemma label {S : Finset Plane} (hs : S.Nonempty) :
    Hist (Cap.label S Z) (fun z : Z => fun _ => z) := by
  let := hs.to_subtype
  intro g
  exact Layout.sum_shared_mul g

/-- Comparison by local distinguishability of hidden states. -/
lemma push (a : Hist A f) (b : Hist B g)
    (h : ∀ s i j, A.L.rel s (f i) (f j) → B.L.rel s (g i) (g j)) :
    Push A.L A.T B.L B.T := by
  let z x s := Classical.epsilon (fun i => A.L.rel s (f i) x)
  choose d hd using fun x => B.L.glue (Classical.ofNonempty) (fun s => g (z x s))
  have e i : d (f i) = g i := by
    apply B.L.separate
    intro s
    refine B.L.trans (hd _ _) (h s _ _ ?_)
    exact Classical.epsilon_spec (p := fun j => A.L.rel s (f j) (f i)) ⟨i, A.L.refl ..⟩
  refine ⟨d, ?_, fun w => ?_⟩
  · intro s x y r
    have ez : z x s = z y s := by
      unfold z
      refine congrArg Classical.epsilon (funext fun i => propext ⟨fun t => A.L.trans t r, fun t => A.L.trans t (A.L.symm r)⟩)
    refine B.L.trans (hd x s) ?_
    rw [ez]
    exact B.L.symm (hd y s)
  · rw [a (fun x => w (d x)), b w]
    simp_rw [e]

lemma ready (a : Hist A f) {S : Finset Plane} (hs : S.Nonempty)
    (h : ∀ s ∈ S, ∀ i j, A.L.rel s (f i) (f j) → i = j) :
    A.Ready (width S * bits Z) (10 * bits (S → Z)) :=
  ready_pre (Reso.Gives.push (a.push (label hs)
    (fun s i j e x ex => h s (ex.symm ▸ x.prop) i j e))) (Cap.ready Z hs)

/-- Source distinguishability spec for every site. -/
def view (S : Finset Plane) {I : Type} {D : I → Type}
    (val : ∀ i, Z → D i) (R : I → Finset Plane) (J : Finset I)
    (s : Plane) (x y : Z) : Prop :=
  (s ∈ S → x = y) ∧ ∀ i ∈ J, s ∈ R i → val i x = val i y

variable {I : Type} (D : I → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
variable {S : Finset Plane}

lemma make (hs : S.Nonempty) (val : ∀ i, Z → D i)
    (R : I → Finset Plane) (hR : ∀ i, S ⊆ R i) (J : Finset I) :
    ∃ (A : Reso) (f : Z → A.X), Hist A f ∧
      FTP A.L A.T
        (width S * bits Z + ∑ i ∈ J, (width (R i) - width S) * bits (D i)) ∧
      ∀ s x y, A.L.rel s (f x) (f y) → view S val R J s x y := by
  induction J using Finset.induction_on with

  | empty =>
    refine ⟨_, _, label hs, flatTest_iff.mpr (fun v hv => ?_), ?_⟩
    · rw [Finset.sum_empty, add_zero, ← hv.overhead S]
      exact Cost.share S Z
    · intro s x y e
      exact ⟨fun h => e ⟨s, h⟩ rfl, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨A, f, h, p, v⟩ := ih
    obtain ⟨t, ht⟩ := hs
    have inj : Function.Injective f :=
      fun x y e => (v t x y (by rw [e]; exact A.L.refl .. )).1 ht
    let d : A.X → D i := val i ∘ Function.invFun f
    have dec x : d (f x) = val i x := congrArg _ (Function.leftInverse_invFun inj x)
    have hr : readable A.L A.T d S := by
      intro s hs x y hx hy e
      obtain ⟨x, rfl⟩ := h.mem hx
      obtain ⟨y, rfl⟩ := h.mem hy
      rw [(v s x y e).1 hs]
    let C : Reso := {
      X := A.X × (R i → D i)
      L := A.L.prod (broadcast (R i) (D i))
      T := extended A.T d (R i) }
    refine ⟨C, fun x => (f x, fun _ => d (f x)), ?_, ?_, ?_⟩
    · intro (g' : A.X × (R i → D i) → ℂ)
      change ∑ z, extended A.T d (R i) z * g' z = _
      rw [Fintype.sum_prod_type]
      simp only [extended, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact h (fun x => g' (x, fun _ => d x))

    · rw [Finset.sum_insert hi, add_comm (_ * bits (D i)), ← add_assoc]
      refine flatTest_iff.mpr fun e he => ?_
      have cp := TensorCost.Mask.copy he.good (flatTest_iff.mp p e he) ⟨t, ht⟩ hr
        (Set.ncard_le_card _) (R i)
      rw [Finset.union_eq_right.mpr (hR _), he.overhead, he.overhead] at cp
      exact cp
    · intro s x y e
      obtain ⟨a, b⟩ := v s x y e.1
      refine ⟨a, fun k hk hs => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · rw [← dec, ← dec]
        exact e.2 ⟨s, hs⟩ rfl
      exact b k hk hs

lemma supplied [Fintype I] (a : Hist A f) (hs : S.Nonempty)
    (val : ∀ i, Z → D i) (R : I → Finset Plane) (hR : ∀ i, S ⊆ R i)
    (h : ∀ s x y, view S val R Finset.univ s x y → A.L.rel s (f x) (f y)) :
    FTP A.L A.T (width S * bits Z + ∑ i, (width (R i) - width S) * bits (D i)) := by
  obtain ⟨B, g, b, p, v⟩ := make D hs val R hR Finset.univ
  exact flatTest_iff.mpr fun e he => (flatTest_iff.mp p e he).res
    (b.push a (fun _ _ _ r => h _ _ _ (v _ _ _ r))).res

end Hist

/-! ### Boundary tensors and placements -/

namespace Tile
open scoped Real
variable (T : Tile) (H R n : ℕ)

abbrev Slice (n : ℕ) := Fin (n^3)
abbrev History := Slice n → T.Sol R
abbrev String (f : T.Face R) := Slice n → T.D f.1
abbrev Leg := T.Face R × T.Pole
abbrev alph (i : T.Leg R) := T.String R n i.1
abbrev Boundary := ∀ i, T.alph R n i

scoped instance : Fintype (T.Boundary R n) :=
  Pi.instFintype (β := T.alph R n)

def symbol (f) (z : T.History R n) : T.String R n f := fun s => (z s).val f

def report (z : T.History R n) : T.Boundary R n := fun i => T.symbol R n i.1 z

lemma report_inj : Function.Injective (T.report R n) :=
  fun _ _ e => funext fun s => Subtype.ext (funext fun f =>
    congrFun (congrFun e (f, T.best 0)) s)

def copied (b : T.Boundary R n) : ℂ :=
  if b ∈ Set.range (T.report R n) then 1 else 0

def objectAt (s : T.Leg R → Plane) := Mid.obj (T.alph R n) s (T.copied R n)

local instance : Fintype (T.History R n) := Fintype.ofFinite _

lemma hist (s) : Hist (T.objectAt R n s) (T.report R n) := by
  intro (g : T.Boundary R n → ℂ)
  change ∑ x, T.copied R n x * g x = ∑ z, g (T.report R n z)
  simp only [copied, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun z _ => T.report R n z)
  · simp
  · exact fun _ _ _ _ e => T.report_inj R n e
  · intro b hb
    obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hb).2
    exact ⟨z, Finset.mem_univ _, rfl⟩
  · intros; rfl

def ends (i : T.Leg R) : Bool → Plane
  | false => T.face R i.1
  | true => T.echo H R i.1 i.2

def start := T.objectAt R n (fun i => T.face R i.1)
def proxy := T.objectAt R n (fun i => T.echo H R i.1 i.2)
def center := T.objectAt R n (fun i => Mid.center (T.ends H R i))

lemma history_bits : bits (T.History R n) = n^3 * bits (T.Sol R) := by
  rw [bits_fun]; simp [Slice]

lemma string_bits (f) : bits (T.String R n f) = n^3 * bits (T.D f.1) := by
  rw [bits_fun]; simp [Slice]

def supply := bits (T.Sol R) * width (T.core H R) + T.surcharge H R

lemma supplied :
    FTP (T.proxy H R n).L (T.proxy H R n).T (n^3 * T.supply H R) := by
  have h : Hist (T.proxy H R n) (T.report R n) := T.hist R n _
  have ne : (T.core H R).Nonempty := T.ring_nonempty _
  have made := Hist.supplied (T.String R n) h ne (T.symbol R n) (T.more H R)
    (fun _ => Finset.subset_union_left)
    (fun s _ _ v i e => v.2 i.1 (Finset.mem_univ _) (by
      rw [e]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.2))))
  refine (congrArg (FTP _ _) ?_).mp made
  rw [history_bits, supply, surcharge, mul_add, Finset.mul_sum]
  exact congrArg₂ (·+·) (by ring)
    (Finset.sum_congr rfl fun f _ => by rw [string_bits]; ring)

lemma reaches (f : T.Face R) (v) (np : ¬ T.pivot (T.label v) f.1) :
    Mid.center (T.ends H R (f, v)) = T.target H R v := by
  rw [Mid.center, ends, ends, echo, ite_eq_right np, midpoint_eq_smul_add, target]
  rw [invOf_eq_inv]; module

def payoff := bits (T.Sol R) * width (T.shell H R)
def upConst := 10 * Fintype.card T.Pole * n^3 * bits T.X

lemma sol_bits_le : bits (T.Sol R) ≤ T.skin R * bits T.X := by
  rw [← rim_bits, T.sol_bits R 0, bits_pi]
  exact Finset.sum_le_sum fun _ _ => by split; exact bits_nonneg _; exact le_rfl

lemma ready :
    (T.center H R n).Ready (n^3 * T.payoff H R) (T.skin R * T.upConst n) := by
  have h : Hist (T.center H R n) (T.report R n) := T.hist R n _
  have ne : (T.shell H R).Nonempty := T.ring_nonempty _
  have key : ∀ s ∈ T.shell H R, ∀ x y, (T.center H R n).L.rel s
      (T.report R n x) (T.report R n y) → x = y := by
    intro s hs x y e
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    funext j
    exact T.sol_inj R (T.label v) _ _ fun f np =>
      congrFun (e (f, v) (T.reaches H R f v np).symm) j
  refine (h.ready ne key).mono (by rw [history_bits, payoff]; exact le_of_eq (by ring)) ?_
  rw [bits_fun, Nat.card_eq_fintype_card, Fintype.card_coe, history_bits, upConst]
  calc
    _ ≤ 10 * (Fintype.card T.Pole * (n^3 * (T.skin R * bits T.X))) := by
      have := bits_nonneg (T.Sol R)
      gcongr
      · exact Finset.card_image_le.trans (Finset.card_univ.le)
      exact T.sol_bits_le R
    _ = _ := by ring

lemma emb (hn : (1 : ℝ) ≤ n) (hb : bits T.X ≤ n) (i : T.Leg R) :
    Nonempty (T.alph R n i ↪ Mid.Letters n) := by
  have bd : bits (T.D i.1.1) ≤ n := by
    rw [bits_pi] at hb
    exact le_trans (Finset.single_le_sum (fun _ _ => bits_nonneg _) (Finset.mem_univ _)) hb
  have b : bits (T.alph R n i) ≤ (n:ℝ)^30 := by
    rw [alph, string_bits]
    calc
      _ ≤ (n:ℝ)^3 * n := by gcongr
      _ = (n:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn (by decide)
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ), ← rpow_bits, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast, Nat.cast_pow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) b

def legConst : ℝ := Fintype.card T.Port * (Fintype.card T.Pole : ℝ)

lemma leg_count : (Fintype.card (T.Leg R) : ℝ) = T.skin R * T.legConst := by
  rw [Fintype.card_prod, Nat.cast_mul, card_face, mul_assoc, legConst]

def toll := 2*(1+π)*T.span H*T.legConst*T.skinConst
def volume := (n:ℝ)^3 * T.vol R

lemma toll_bound (hr : 1 ≤ R) {δ : ℝ} (h : T.toll H ≤ δ*n) :
    2*(1+π)*(R*T.span H)*n^2 * Fintype.card (T.Leg R) ≤ δ*T.volume R n := by
  rw [leg_count]
  calc
    _ = (R*T.skin R) * (2*(1+π)*T.span H*T.legConst*n^2) := by ring
    _ ≤ (T.vol R*T.skinConst) * _ := mul_le_mul_of_nonneg_right (T.skin_bound R hr)
      (by unfold legConst; have := T.span_pos H; positivity)
    _ = T.toll H * (n^2 * T.vol R) := by unfold toll; ring
    _ ≤ δ*n * (n^2 * T.vol R) := mul_le_mul_of_nonneg_right h
      (mul_nonneg (sq_nonneg _) (T.vol_nn _))
    _ = _ := by unfold volume; ring

lemma routed (D : Mid.Box n) (hr : 1 ≤ R) (hn : (1:ℝ) ≤ n)
    (hb : bits T.X ≤ n) {ε : ℝ} (ht : T.toll H ≤ ε/2*n)
    (budget : T.supply H R ≤ 2*T.payoff H R - T.vol R*(T.w - ε/2)) :
    Cash (T.start R n).L (T.start R n).T (T.volume R n * (T.w - ε))
      (T.skin R * (2*T.upConst n)) (T.skin R * (2*Mid.load D * T.legConst)) := by
  have rad : 0 < (R:ℝ)*T.span H := mul_pos (by exact_mod_cast Nat.succ_le_iff.mp hr) (T.span_pos _)
  have hu (i) (b) : ‖T.ends H R i b‖ ≤ (R:ℝ)*T.span H := by
    cases b
    · exact T.face_le H R i.1
    exact T.echo_le H R i.1 i.2

  have rt := Mid.route (X := T.alph R n) D (fun i => (T.emb R n hn hb i).some)
    (T.ends H R) (T.copied R n) rad hu (T.supplied H R n) (T.ready H R n)
    (fun _ => by unfold copied; split <;> simp)
  refine rt.mono ?_ (le_of_eq (by ring)) (le_of_eq (by rw [leg_count]; ring))
  have bd := T.toll_bound H R n hr ht
  unfold volume at bd ⊢
  linarith only [bd, mul_le_mul_of_nonneg_left budget (pow_nonneg (Nat.cast_nonneg n) 3)]

open Filter

lemma ev_ge (x : ℝ) : ∀ᶠ r : ℕ in atTop, x ≤ r :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

lemma skin_small (hn : (1:ℝ) ≤ n) {ε : ℝ} (he : 0 < ε) (c : ℝ) :
    ∀ᶠ R in atTop, T.skin R * c ≤ ε * T.volume R n := by
  filter_upwards [eventually_ge_atTop 1, ev_ge (T.skinConst * |c| / ε)] with R hr hc
  have rp : (0:ℝ) < R := by exact_mod_cast Nat.succ_le_iff.mp hr
  apply le_of_mul_le_mul_left _ rp
  calc
    _ ≤ (R*T.skin R) * |c| := by rw [← mul_assoc]; gcongr; exact mul_nonneg rp.le (T.skin_nn _); exact le_abs_self _
    _ ≤ T.vol R * (T.skinConst * |c|) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (T.skin_bound R hr) (abs_nonneg _)
    _ ≤ T.vol R * (R * ε) := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hc) (T.vol_nn R)
    _ = R * (ε * T.vol R) := by ring
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_left (T.vol_nn R) (one_le_pow₀ hn)

open MixedTate.Obstruction.Relay

lemma cash (relay : Principle) {ε : ℝ} (he : 0 < ε) :
    ∃ R n, 1 ≤ R ∧ 1 ≤ n ∧
      Cash (T.start R n).L (T.start R n).T (T.volume R n * (T.w - ε))
        (ε*T.volume R n) (ε*T.volume R n) := by
  obtain ⟨H, h⟩ := T.width_budget (half_pos he)

  obtain ⟨n, hn, hb, hd, ht⟩ := ((ev_ge 1).and ((ev_ge (bits T.X)).and
    ((ev_ge (10^8)).and (ev_ge (T.toll H / (ε/2)))))).exists
  obtain ⟨D⟩ := Mid.boxes relay n hd
  obtain ⟨R, hr, hu, hm⟩ := ((eventually_ge_atTop 1).and
    ((T.skin_small n hn he (2*T.upConst n)).and
      (T.skin_small n hn he (2*Mid.load D * T.legConst)))).exists
  refine ⟨R, n, hr, by exact_mod_cast hn,
    (T.routed H R n D hr hn hb (ε := ε)
      ((div_le_iff₀' (half_pos he)).mp ht) ?_).mono le_rfl hu hm⟩
  simpa only [supply, payoff, mul_assoc] using h R hr

end Tile
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Inequality
section

/-!
# The box kernel; proof of modular inequality
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

section

variable {X I B : Type}
  [Fintype X] [AddCommGroup X] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [Nonempty B]

/-- Compose a separated kernel with the boundary protocol. -/
theorem protocol {L : Layout Plane X} {Y : X → ℂ} {w ε : ℝ}
    (pos : I → Plane → Plane) (iso : ∀ i, Isometry (pos i))
    (j : (I → X) × B → ℂ)
    {N : Layout Plane B} {P : B → ℂ}
    (free : ((Layout.pi fun i => L.map (pos i)).prod N).Pure j)
    (bin : ∀ p, j p = 0 ∨ j p = 1)
    (sep : ∀ x x' b, j (x, b) ≠ 0 → j (x', b) ≠ 0 → (∀ i, Y (x i - x' i) ≠ 0) → x = x')
    (send : ∀ b, ∑ x, tpi (fun _ => Y) x * j (x, b) = P b)
    (h : Cash N P (Fintype.card I * (w - ε)) (ε * Fintype.card I) (ε * Fintype.card I)) :
    Nonempty (Protocol L Y w ε) := by
  obtain ⟨A, val, m, ready, int, paid, deliver, mass⟩ := h
  let k := fun z : (I → X) × A.X => ∑ b, j (z.1, b) * m (b, z.2)

  refine ⟨{
    I := I
    pos := pos
    place := iso
    A := A
    val := val
    ready := ready
    k := k
    int := ?_
    paid := ?_
    send := ?_
    B := B
    j := j
    binary := bin
    sep := sep _ _ _
    m := m
    factor := fun _ _ => rfl
    small := mass }⟩
  · intro p
    have ji q : j q ∈ Reso.ints := by rcases bin q with e|e <;> simp [e]
    have hk : k p ∈ Reso.ints :=
      Subring.sum_mem _ fun _ _ => mul_mem (ji _) (int _)
    obtain ⟨z, hz⟩ := hk
    exact ⟨z, hz.symm⟩
  · let R := Layout.pi fun i => L.map (pos i)
    let M := (R.prod A.L).prod N
    have q : M.Local (R.prod N) (fun z => (z.1.1, z.2)) :=
      fun _ _ _ e => ⟨e.1.1, e.2⟩
    have r : M.Local (N.prod A.L) (fun z => (z.2, z.1.2)) :=
      fun _ _ _ e => ⟨e.2, e.1.2⟩
    exact flatTest_iff.mpr fun v hv =>
      (((Cost.pure (free.pull q)).mul ((flatTest_iff.mp paid v hv).pull r)).contract).mono (zero_add _).le
  · intro y
    simp only [k, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, send]
    exact deliver y

end

def gate (p : Prop) : ℂ := if p then 1 else 0

lemma gate_and (p q : Prop) : gate p * gate q = gate (p ∧ q) := by
  by_cases hp : p <;> simp [gate, hp]

lemma gate_all {I : Type} [Fintype I] (p : I → Prop) :
    ∏ i, gate (p i) = gate (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [gate, h]
  rw [show gate (∀ i, p i) = 0 from ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma gate_pure {X I : Type} [Fintype I] {L : Layout Plane X} {p : I → X → Prop}
    (h : ∀ i, L.Pure (fun x => gate (p i x))) :
    L.Pure (fun x => gate (∀ i, p i x)) :=
  (Layout.pure_prod (s := Finset.univ) (fun i _ => h i)).congr fun _ => gate_all _

namespace Tile

variable (T : Tile) (R n : ℕ)

abbrev Slots := Slice n × T.Grid R
abbrev Input := T.Slots R n → T.X

lemma size : (Fintype.card (T.Slots R n) : ℝ) = T.volume R n := by
  simp [Slots, Slice, volume, vol]

def place (i : T.Slots R n) (x : Plane) := loc T.site i.2 + x

def board : Layout Plane (T.Input R n × T.Boundary R n) :=
  (Layout.pi fun i => T.layout.map (T.place R n i)).prod (T.start R n).L

def localWord (x : T.Input R n) (s : Slice n) (z : T.Grid R) := x (s, z)
def read (b : T.Boundary R n) (s : Slice n) : T.Rim R :=
  fun f => b (f, T.best 0) s

def agrees (b : T.Boundary R n) : Prop :=
  ∀ i : T.Leg R, b i = b (i.1, T.best 0)

def test (x : T.Input R n) (b : T.Boundary R n) : Prop :=
  T.agrees R n b ∧ ∀ s, ok (T.localWord R n x s) (T.read R n b s)

def box (p : T.Input R n × T.Boundary R n) := gate (T.test R n p.1 p.2)

lemma b_read (i : T.Leg R) :
    (T.board R n).At (T.face R i.1) (fun p => p.2 i) :=
  fun _ _ e => e.2 i rfl

lemma sees (s : Slice n) (y : T.Outer R) :
    (T.board R n).At (loc T.site y)
      (fun p => patch (T.localWord R n p.1 s) (T.read R n p.2 s) y) := by
  intro p q e
  funext i
  dsimp only
  by_cases hit : y ∈ Set.range (step i)
  · obtain ⟨z, rfl⟩ := hit
    rw [patch_hit, patch_hit]
    exact e.1 (s, z) (T.site i) (loc_step ..).symm i rfl
  let f : T.Face R := ⟨i, y, hit⟩

  rw [patch, patch, dite_eq_right hit, dite_eq_right hit]
  exact congrFun (T.b_read R n (f, T.best 0) p q e) s

lemma free : (T.board R n).Pure (T.box R n) := by
  have a : (T.board R n).Pure (fun p => gate (T.agrees R n p.2)) := by
    unfold agrees
    apply gate_pure
    intro i
    apply Layout.At.pure (s := T.face R i.1)
    intro p q e
    dsimp only
    exact congrArg₂ (fun x y => gate (x = y)) (T.b_read R n i p q e)
      (T.b_read R n (i.1, T.best 0) p q e)
  have b : (T.board R n).Pure (fun p =>
      gate (∀ s, ok (T.localWord R n p.1 s) (T.read R n p.2 s))) := by
    apply gate_pure
    intro s
    unfold ok
    apply gate_pure
    intro y
    apply Layout.At.pure (s := loc T.site y)
    intro p q e
    dsimp only
    exact congrArg (fun x => gate (T.syn x = 0)) (T.sees R n s y p q e)
  exact (a.mul b).congr fun _ => gate_and ..

lemma test_sep {x x' b} (h : T.test R n x b) (h' : T.test R n x' b)
    (diff : ∀ i, T.word (x i - x' i)) : x = x' :=
  funext fun i => congrFun (sep (h.2 i.1) (h'.2 i.1) (fun z => diff (i.1, z))) i.2

def valid (x : T.Input R n) (b : T.Boundary R n) :=
  (∀ i, T.word (x i)) ∧ T.test R n x b

lemma valid_unique {x x' b} (h : T.valid R n x b) (h' : T.valid R n x' b) :
    x = x' :=
  T.test_sep R n h.2 h'.2 fun i => (T.word_iff _).mpr
    (sub_mem ((T.word_iff _).mp (h.1 i)) ((T.word_iff _).mp (h'.1 i)))

lemma valid_exists (b) :
    b ∈ Set.range (T.report R n) ↔ ∃ x, T.valid R n x b := by
  constructor
  · rintro ⟨z, rfl⟩
    choose x hx ho using fun s => (z s).prop
    exact ⟨fun i => x i.1 i.2, fun _ => hx _ _, fun _ => rfl, ho⟩
  · rintro ⟨x, hx, ha, ho⟩
    refine ⟨fun s => ⟨T.read R n b s, T.localWord R n x s, fun _ => hx _, ho s⟩, ?_⟩
    exact funext (fun i => (ha i).symm)

lemma box_nonzero (p) : T.box R n p ≠ 0 ↔ T.test R n p.1 p.2 := by simp [box, gate]

lemma box_send (b) :
    ∑ x, tpi (fun _ => T.Y) x * T.box R n (x, b) = T.copied R n b := by
  have e x : tpi (fun _ => T.Y) x * T.box R n (x, b) = gate (T.valid R n x b) := by
    change (∏ i, gate (T.word (x i))) * gate (T.test R n x b) = _
    rw [gate_all, gate_and, valid]
  simp_rw [e]
  rw [copied]
  split
  next h =>
    obtain ⟨x, hx⟩ := (T.valid_exists R n b).mp h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact ite_eq_left hx
    · exact fun y _ ne => ite_eq_right (fun hy => ne (T.valid_unique R n hy hx))
  next h =>
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun hx => h ((T.valid_exists ..).mpr ⟨x, hx⟩))

open MixedTate.Obstruction.Relay

theorem success (relay : Principle) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Protocol T.layout T.Y T.w ε) := by
  obtain ⟨r, m, hr, hm, c⟩ := T.cash relay he
  rw [← T.size] at c
  let : NeZero r := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  refine protocol (T.place r m) (fun _ => isometry_add_left _)
    (T.box r m) (T.free r m) ?_ ?_ (T.box_send r m) c

  · intro p; unfold box gate; split <;> simp
  · intro x y b h k d
    exact T.test_sep r m ((T.box_nonzero r m (x, b)).mp h) ((T.box_nonzero r m (y, b)).mp k)
      (fun i => by simpa [Y] using d i)

lemma supp : T.layout.supp ⊆ T.sites :=
  (Layout.supp_pi _).trans <| Set.iUnion_subset fun i =>
    (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem T.site (Finset.mem_univ i)))

lemma shift : Spin.Shift T.layout where
  translate a _ _ _ e i h := congrArg (· + a i) (e i h)

end Tile

open Cap

/-- Paper 7, prop:T-modular, and consequence for mod-two. -/
theorem ModularLaw.assemblyStep (sound : Sound) (relay : MixedTate.Obstruction.Relay.Principle) :
    ModularLaw where
  modular T := sound T.layout T.sites T.Y T.w T.shift T.supp T.encode.range
    (fun x => by by_cases h : x ∈ T.encode.range <;> simp [Tile.Y, T.word_iff, h]) (fun _ => T.success relay)
  generic := ModularFlow.generic
  integrable := Tile.weight_int
  width S h := by
    have i := support_int S
    have e := width_integral S
    rw [← Sweep.formula] at e
    simp only [support, dite_eq_left h] at i e
    exact ⟨i, e⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

end
end
end
