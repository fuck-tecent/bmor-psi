import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceJoint
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorFlat
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Cone/Price.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {L : PriceModel} {X Y : Type}

def Sector.rearSide (sign s : ℝ) : Finset Plane :=
  let x := (1 + max s 0)⁻¹
  { !₂[sign * x, x - 1], !₂[sign * x, -s * x] }

def Sector.rear (I : Sector) : Finset Plane :=
  insert (up (-1)) (Sector.rearSide 1 I.hi ∪ Sector.rearSide (-1) (-I.lo))

def Rows.backs (R : Rows X) (r : ℝ) : View Plane X :=
  (View.join (fun i => View.copies (R.tag i).rear (fun x => R.equiv x i))).map (r • ·)

theorem Rows.backs_has (R : Rows X) (r : ℝ) : (R.backs r).Has (up (-r)) id := by
  have h : r • up (-1) = up (-r) := by rw [← up_mul]; simp
  intro x y k
  exact R.equiv.injective (funext fun i => k _ h i (Finset.mem_insert_self ..))

theorem Rows.backs_separates (R : Rows X) (r : ℝ) : (R.backs r).Separates :=
  fun _ _ h => R.backs_has r (h _)

def Rows.base (R : Rows X) : ℝ :=
  ∑ i, Flat.width (insert 0 (R.tag i).rear) * Real.log (Nat.card (R.α i))

def Rows.drift (R : Rows X) (a : Plane) : ℝ :=
  ∑ i, (R.tag i).dot a * Real.log (Nat.card (R.α i))

def Env.drift (A : Env X) (a : Plane) : ℝ := A.rows.drift a

namespace Body

def ord (b : Body L X) : ℝ := L.price.real b.out.lay b.out.total

def backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : Body L X :=
  b + view L (R.backs r)

theorem sep_backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : (b.backed R r).Sep :=
  (sep_view (R.backs_separates r)).add_left b

def cost [Finite X] (b : Body L X) (A : Env X) : ℝ :=
  limUnder atTop (fun r => (b.backed A.rows r).ord - r * A.rows.base)

def FrameLE (b c : Body L X) (d : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] [Nonempty Y] (f : Y → X) (s : Body L Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d

theorem FrameLE.trans {b c e : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (k : c.FrameLE e d') :
    b.FrameLE e (d+d') := by
  intro Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact (h f s hs).trans (add_le_add (k f s hs) le_rfl)

theorem FrameLE.mono {b c : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  by
    intro Y _ _ f s hs
    exact (h f s hs).trans (add_le_add le_rfl hle)

theorem FrameLE.add_left {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (a+b).FrameLE (a+c) d := by
  intro Y _ _ f s hs
  simp only [comap_add, ← add_assoc]
  exact h _ _ (hs.add_right _)

theorem FrameLE.add_right {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (b+a).FrameLE (c+a) d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a

theorem FrameLE.add {b c b' c' : Body L X} {d d' : ℝ} (h : b.FrameLE c d)
    (k : b'.FrameLE c' d') :
    (b+b').FrameLE (c+c') (d+d') :=
  (h.add_right _).trans (k.add_left _)

theorem FrameLE.comap {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (f : Y → X) :
    (b.comap f).FrameLE (c.comap f) d := by
  intro Z _ _ g s hs
  simpa only [comap_comap] using h (f ∘ g) s hs

inductive Slide {L : PriceModel} (t : ℝ) : {X : Type} → Body L X → Body L X → Body L X → Prop where
  | refl {X : Type} (b : Body L X) : Slide t b b b
  | add {X : Type} {b c e b' c' e' : Body L X} (h : Slide t b c e) (k : Slide t b' c' e') :
      Slide t (b+b') (c+c') (e+e')
  | comap {X Y : Type} {b c e : Body L X} (h : Slide t b c e) (f : Y → X) :
      Slide t (b.comap f) (c.comap f) (e.comap f)
  | shift {X : Type} {b c e : Body L X} (h : Slide t b c e) (a p : Plane) :
      Slide t (b.shift a) (c.shift p) (e.shift ((1-t) • a + t • p))
  | leg {X I : Type} [Finite I] {M₀ M₁ Mm : Leg L X} (f : I → X → L.K)
      (c₀ c₁ cm : I → L.K) (a p : Plane)
      (n₀ : ∀ i, c₀ i ≠ 0) (n₁ : ∀ i, c₁ i ≠ 0) (nm : ∀ i, cm i ≠ 0)
      (g₀ : M₀.Gen (fun i x => c₀ i * f i x))
      (g₁ : M₁.Gen (fun i x => c₁ i * f i x))
      (gm : Mm.Gen (fun i x => cm i * f i x))
      (h : ∀ i, Real.log (L.av (cm i)) =
        (1-t) * Real.log (L.av (c₀ i)) + t * Real.log (L.av (c₁ i))) :
      Slide t (M₀.atSite a) (M₁.atSite p) (Mm.atSite ((1-t) • a + t • p))

theorem slide_tap [Finite X] (t : ℝ) (f : X → Y) (a p : Plane) :
    Slide t (tap L a f) (tap L p f) (tap L ((1-t) • a + t • p) f) := by
  simpa using (Slide.refl (t := t) (tap L 0 f)).shift a p

theorem slide_sum {I : Type*} {t : ℝ} (s : Finset I) {b c e : I → Body L X}
    (h : ∀ i ∈ s, Slide t (b i) (c i) (e i)) :
    Slide t (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

def batch (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) : Body L s :=
  ∑ i : Fin n, b.comap (fun x => x.val i)

theorem Sep.batch [Finite X] {b : Body L X} (hb : b.Sep) {n : ℕ}
    (s : Finset (Fin n → X)) : (b.batch s).Sep := by
  simpa only [comap_sum,comap_comap,Body.batch,Function.comp_def] using
    (sep_pi (fun _ : Fin n => hb)).comap (Subtype.val_injective (p := (· ∈ s)))

end Body
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/Batch.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

theorem Fam.Sim.tpi [Fintype I] [CommRing K] {R : Subring K} {t u : I → Fam K X}
    (h : ∀ i, (t i).Sim R (u i)) : (Fam.tpi t).Sim R (Fam.tpi u) := by
  let (i : I) := Fintype.ofFinite (t i).idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (Fam.tpi t).idx × (Fam.tpi u).idx) := (p.1 i, p.2 i)
  have ha (i : I) : ((Fam.tpi t).lay.prod (Fam.tpi u).lay).Local
      ((t i).lay.prod (u i).lay) (a i) := fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), Layout.pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro x y
  simp only [Fam.tpi, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

theorem Body.gen_sum {L : PriceModel} [Fintype I] {b : I → Body L X} {t : I → Fam L.K X}
    (h : ∀ i, (b i).Gen (t i)) : (∑ i, b i).Gen (Fam.tpi t) := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    cases isEmpty_or_nonempty I with
    | inl hempty =>
      rw [Fintype.sum_empty]
      let e : Unit ≃ (Fam.tpi t).idx :=
        ⟨fun _ i => isEmptyElim i, fun _ => (), fun _ => rfl,
          fun _ => funext fun i => isEmptyElim i⟩
      apply zero_gen.reindex e
      · exact fun _ _ _ => ⟨fun _ i => isEmptyElim i, fun _ => trivial⟩
      · exact fun _ _ => (Fintype.prod_empty ..).symm
    | inr hn =>
      let i := Classical.choice hn
      have h' := ih _ (he ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
        (I := {j // j ≠ i}) (b := fun j => b j) (t := fun j => t j) (fun j => h j) rfl
      rw [Fintype.sum_eq_add_sum_subtype_ne b i]
      let t' := (t i).tmul (Fam.tpi (fun j : {j // j ≠ i} => t j))
      have hs : (Fam.tpi t).Sim L.int t' ∧ t'.Sim L.int (Fam.tpi t) := by
        refine Fam.sim_equiv (Equiv.piSplitAt i _) ?_ ?_
        · intro a p q
          refine ⟨fun h => ⟨h i, fun j => h j⟩, fun h j => ?_⟩
          by_cases e : j = i
          · subst j; exact h.1
          exact h.2 ⟨j,e⟩
        · exact fun x p => Fintype.prod_eq_mul_prod_subtype_ne _ i
      exact ((h i).add h').change hs.2 hs.1

abbrev Fam.batch [CommMonoid K] (t : Fam K X) {n : ℕ} (s : Finset (Fin n → X)) :
    Fam K s :=
  Fam.tpi (fun i => t.comap (fun x => x.val i))

theorem Body.Gen.batch {L : PriceModel} {b : Body L X} {t : Fam L.K X} (h : b.Gen t)
    {n : ℕ} (s : Finset (Fin n → X)) : (b.batch s).Gen (t.batch s) :=
  Body.gen_sum (fun _ => h.comap _)

namespace Fam
variable [CommSemiring K] [Finite X] {V : View Plane X}

theorem total_view_tmul_encode (t : Fam K X) (h : V.Separates) (x : X) (j : t.idx) :
    ((view K V).tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, h.injective.eq_iff]

theorem total_view_tmul_ne (t : Fam K X) (j : V.Space × t.idx)
    (hj : ((view K V).tmul t).total j ≠ 0) : ∃ x, V.encode x = j.1 := by
  let := Fintype.ofFinite X
  contrapose! hj
  rw [total_apply]
  exact Finset.sum_eq_zero fun x _ => by simp [view,basis,hj x]

variable {n : ℕ}

theorem total_batch_encode (t : Fam K X) (h : V.Separates) {s : Finset (Fin n → X)}
    (w : Fin n → X) (hw : w ∈ s) (j : Fin n → t.idx) :
    (((view K V).tmul t).batch s).total (fun i => (V.encode (w i), j i)) =
      ∏ i, t.coeff (w i) (j i) := by
  rw [total_apply, Finset.sum_eq_single (⟨w,hw⟩ : s)]
  · simp
  · intro v _ hv
    have hne : ∃ i, V.encode (v.val i) ≠ V.encode (w i) := by
      by_contra! k
      exact hv (Subtype.ext (funext fun i => h.injective (k i)))
    obtain ⟨i, hi⟩ := hne
    dsimp only [batch,tpi,comap,tmul,view,basis]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])
  · simp

theorem total_batch_ne (t : Fam K X) {s : Finset (Fin n → X)}
    (j : Fin n → V.Space × t.idx)
    (hj : (((view K V).tmul t).batch s).total j ≠ 0) :
    ∃ w ∈ s, ∀ i, V.encode (w i) = (j i).1 := by
  contrapose! hj
  rw [total_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨i, hi⟩ := hj v.val v.2
  dsimp only [batch,tpi,comap,tmul,view,basis]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])

variable {K' : Type} [CommSemiring K']

theorem total_mapCoeff (t : Fam K X) (φ : K →+* K') (i : t.idx) :
    (t.mapCoeff φ).total i = φ (t.total i) := by
  let := Fintype.ofFinite X
  simp [total_apply,mapCoeff]

theorem total_view_tmul_map (t : Fam K X) (φ : K →+* K') (j : V.Space × t.idx) :
    ((view K' V).tmul (t.mapCoeff φ)).total j =
      φ (((view K V).tmul t).total j) := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, mapCoeff, apply_ite φ]

theorem total_batch_map (t : Fam K X) (φ : K →+* K') (s : Finset (Fin n → X))
    (j : Fin n → V.Space × t.idx) :
    (((view K' V).tmul (t.mapCoeff φ)).batch s).total j =
      φ ((((view K V).tmul t).batch s).total j) := by
  simp [total_apply, batch, tpi, comap, view, tmul, basis, mapCoeff, apply_ite φ]

end Fam
end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/Costs.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body Filter
open scoped Classical Topology

class Costs : Prop where

  ord_eq {L : PriceModel} {X : Type} [Finite X] {b : Body L X} {t : Fam L.K X}
    (h : b.Gen t) : b.ord = L.price.real t.lay t.total

  total_ne_zero {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    {t : Fam L.K X} (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0

  ord_shift {L : PriceModel} {X : Type} [Finite X] (b : Body L X) (a : Plane) :
    (b.shift a).ord = b.ord

  ord_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord

  ord_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord

  ord_equiv {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]
    (b : Body L Y) (e : X ≃ Y) : (b.comap e).ord = b.ord

  ord_mono {L : PriceModel} {X : Type} [Finite X] [Nonempty X]
    {b c : Body L X} (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord

  tendsto_cost {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) :
    Tendsto (fun r => (b.backed R r).ord - r * R.base) atTop (𝓝 (b.cost R.env))

  cost_le_stage {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) {r : ℝ} (hr : 0 ≤ r) :
    b.cost R.env ≤ (b.backed R r).ord - r * R.base

  cost_shift {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a

  drift (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (R : Rows X) (a : Plane) :
    R.env.drift a = R.drift a

  drift_mix {X : Type} [Finite X] [Nonempty X] (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p

  cost_tap_zero (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (A : Env X) :
    (tap L 0 id).cost A = 0

  cost_iso {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B

  cost_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B

  cost_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i)

  cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X)

  cost_taps_le {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X)

  cost_taps_eq {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A

  free_low {L : PriceModel} {X : Type} [Finite X] {b : Body L X} (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A

  cost_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A

  ord_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord

  wire {L : PriceModel} {X Y I : Type} [Finite X] [Fintype I]
    {M : Leg L X} {f : I → X → L.K} (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    {a p : Plane} (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p)))

  leg_discount {L : PriceModel} {X : Type} {M N : Leg L X}
    (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u))

  ord_diag_le {L : PriceModel} {X I : Type} [Fintype X] [Nonempty X]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    {a p : Plane} (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord

  cost_ge_ord {L : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body L X) (I : Sector) (p : Plane) (ε : ℝ)
    (hzero : b + tap L 0 id ≤ b)
    (hle : b ≤ tap L 0 id + tap L p id)
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    b.ord ≤ b.cost (.atom I X)
      + (dist 0 p - I.w {0, p}) * Real.log (Nat.card X) + ε

  ord_batch_le {L : PriceModel} {X : Type} [Finite X] [Nonempty X] (b : Body L X)
    (R : Rows X) (r : ℝ) {n : ℕ} {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord

  concentration {L : PriceModel} {X : Type} [Fintype X] [Nonempty X]
    {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)

variable [Costs]
variable {L : PriceModel} {X Y : Type} {b c : Body L X}

theorem Body.frameLE_of_le (h : b ≤ c) : b.FrameLE c 0 := by
  intro Y _ _ f s hs
  rw [add_zero]
  exact Costs.ord_mono (hs.add_right _) (add_le_add le_rfl (comap_mono h f))

theorem Body.FrameLE.shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← Costs.ord_shift (_ + b.comap f) a, ← Costs.ord_shift (_ + c.comap f) a] at k
  simpa using k

variable [Finite X] [Nonempty X]

omit [Costs] in
theorem Body.FrameLE.stage {d : ℝ} (h : b.FrameLE c d) (R : Rows X) (r : ℝ) :
    (b.backed R r).ord ≤ (c.backed R r).ord + d := by
  simpa only [comap_id, backed, add_comm (view L _)] using
    h id _ (sep_view (R.backs_separates r))

theorem Body.FrameLE.cost {d : ℝ} (h : b.FrameLE c d) (A : Env X)
    (hb : b.Sep) (hc : c.Sep) : b.cost A ≤ c.cost A + d := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (Costs.tendsto_cost R hb)
    ((Costs.tendsto_cost R hc).add_const d) ?_
  intro r
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right (h.stage R r) _

theorem Costs.cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) :
    b.cost A ≤ c.cost A := by
  simpa using (frameLE_of_le h).cost A hb hc

theorem Costs.drift_tap (L : PriceModel) (A : Env X) (a : Plane) :
    (tap L a id).cost A = A.drift a := by
  simpa [cost_tap_zero] using cost_shift A (sep_tap (L := L) 0) a

end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/Ordinary.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y : Type} [Finite X]
variable {t u : Fam L.K X} {b c : Body L X}

theorem val_le_of_sim (h : t.Sim L.int u) :
    L.price.val u.lay u.total ≤ L.price.val t.lay t.total := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite t.idx
  obtain ⟨k,hk,e⟩ := Fam.sim_iff.mp h
  apply L.price.mono_kernel (hk.hom L.int.subtype) (fun i => (k i).property)
  intro j
  simp only [Fam.total_apply,e,Finset.sum_mul]
  exact Finset.sum_comm

theorem ord_eq (h : b.Gen t) : b.ord = L.price.real t.lay t.total :=
  congrArg (WithBot.unbotD 0) <| le_antisymm
    (val_le_of_sim (h.sim b.out_gen.mem))
    (val_le_of_sim (b.out_gen.sim h.mem))

theorem sep_sim_view (h : b.Gen t) (hb : b.Sep) :
    ∃ V : View Plane X, V.Separates ∧ t.Sim L.int (Fam.view L.K V) := by
  obtain ⟨V,hb,hV⟩ := hb
  exact ⟨V,fun _ _ => hV _ _,
    ((view_gen ..).le_iff h).mp ((le_add_of_nonneg_left b.nonneg).trans hb)⟩

theorem total_ne_zero [Nonempty X] (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0 := by
  let := Fintype.ofFinite X
  obtain ⟨V,hV,hs⟩ := sep_sim_view h hb
  intro he
  have hle := val_le_of_sim hs
  rw [L.price.val_eq_bot.mpr he, le_bot_iff, L.price.val_eq_bot] at hle
  have := congrFun hle (V.encode (Classical.arbitrary X))
  simp [Fam.total_apply, Fam.view, Fam.basis, hV.injective.eq_iff] at this

theorem val_ord [Nonempty X] (h : b.Gen t) (hb : b.Sep) :
    L.price.val t.lay t.total = ↑b.ord := by
  rw [ord_eq h]
  exact L.price.val_eq_real _ (total_ne_zero h hb)

theorem ord_mono [Nonempty X] (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord := by
  rw [← WithBot.coe_le_coe, ← val_ord b.out_gen hb]
  exact (val_le_of_sim ((b.out_gen.le_iff c.out_gen).mp h)).trans (L.price.val_le_real ..)

theorem ord_equiv [Finite Y] (b : Body L Y) (e : X ≃ Y) :
    (b.comap e).ord = b.ord := by
  have et : (b.out.comap e).total = b.out.total :=
    funext fun i => finsum_comp_equiv e (f := fun x => b.out.coeff x i)
  rw [ord_eq (b.out_gen.comap e), et]
  rfl

theorem ord_shift (b : Body L X) (a : Plane) : (b.shift a).ord = b.ord :=
  (ord_eq (b.out_gen.map (· + a))).trans (L.price.translation ..)

theorem ord_prod [Finite Y] [Nonempty X] [Nonempty Y] {c : Body L Y}
    (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have et : ((b.out.comap Prod.fst).tmul (c.out.comap Prod.snd)).total =
      tmul b.out.total c.out.total := by
    funext i
    rw [Fam.total_apply, Fintype.sum_prod_type, tmul_apply, Fam.total_apply, Fam.total_apply,
      Finset.sum_mul_sum]
  rw [ord_eq ((b.out_gen.comap Prod.fst).add (c.out_gen.comap Prod.snd)), et]
  exact L.price.real_tmul _ _ (total_ne_zero b.out_gen hb) (total_ne_zero c.out_gen hc)

theorem ord_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord := by
  let (i : ι) := Fintype.ofFinite (X i)
  have et : (Fam.tpi fun i => (b i).out.comap (fun x : ∀ i, X i => x i)).total =
      tpi fun i => (b i).out.total := by
    funext p
    simp only [tpi,Fam.total_apply,Fintype.prod_sum]
  rw [ord_eq (gen_sum (fun i => (b i).out_gen.comap (fun x : ∀ i, X i => x i))), et]
  exact L.price.real_tpi _ (fun i => total_ne_zero (b i).out_gen (hb i))

theorem ord_taps (L : PriceModel) (X : Type) [Finite X] [Nonempty X]
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S (id : X → X)).ord = Flat.width S * Real.log (Nat.card X) := by
  let := Fintype.ofFinite X
  let V : View Plane X := .copies S id
  have hg : (taps L S (id : X → X)).Gen (Fam.view L.K V) := view_gen ..
  have et : (Fam.view L.K V).total =
      ∑ x : X, fun i => if i = V.encode x then (1 : L.K) else 0 := by
    funext i
    rw [Fam.total_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  rw [← WithBot.coe_eq_coe, ← val_ord hg (sep_taps hs), et]
  refine (L.price.val_label_soft (L := V.layout) hs ?_ ?_).trans ?_
  · rw [V.supp_layout]; exact View.supp_copies ..
  · exact fun a ha _ _ h => (V.rel_layout_encode ..).mp h ha
  · rw [soft_const,zero_add,Nat.card_eq_fintype_card]

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Convexity.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology

theorem antitone_of_convex_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hb : atTop.IsBoundedUnder (· ≤ ·) f) : Antitone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨M,hM⟩ := hb
  change ∀ᶠ z in atTop, f z ≤ M at hM
  have hinf : Tendsto (fun z : ℝ => z-y) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : (f y - f x)/(y-x) ≤ 0 := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := M - f y)).div_atTop hinf)
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact (hf.slope_mono_adjacent trivial trivial h hyz).trans <|
      div_le_div_of_nonneg_right (sub_le_sub_right hz _) (sub_nonneg.mpr hyz.le)
  rwa [div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hq

variable {X Y : Type} [Finite X]

theorem Body.taps_eq_sum (L : PriceModel) (s : Finset Plane) (f : X → Y) :
    taps L s f = ∑ a ∈ s, tap L a f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h, ← Finset.singleton_union, taps_union, taps_singleton, ih]

theorem Rows.view_backs (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) =
      ∑ i, ∑ a ∈ (R.tag i).rear, tap L (r • a) (fun x => R.equiv x i) := by
  unfold backs
  rw [← map_view, view_join, sum_map]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Body.taps, Body.taps_eq_sum, sum_map]
  simp only [map_tap]

variable {L : PriceModel}

theorem Body.slide_backed (b : Body L X) (R : Rows X) (t x y : ℝ) :
    Slide t (b.backed R x) (b.backed R y) (b.backed R ((1-t)*x + t*y)) := by
  simp only [backed, Rows.view_backs]
  refine .add (.refl _) (slide_sum _ (fun i _ => slide_sum _ (fun a _ => ?_)))
  rw [add_smul, mul_smul, mul_smul]
  exact slide_tap ..

theorem Body.stage_convex_of_slide (b : Body L X) (R : Rows X)
    (h : ∀ {t} {b₀ b₁ bm : Body L X}, Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 →
      b₀.Sep → b₁.Sep → bm.Sep → bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord) :
    ConvexOn ℝ Set.univ (fun r => (b.backed R r).ord - r * R.base) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht he
  have hst : s = 1-t := by linarith only [he]
  subst s
  dsimp only [smul_eq_mul]
  refine (sub_le_sub_right (h (b.slide_backed R t x y) ⟨ht,by linarith only [hs]⟩
    (sep_backed ..) (sep_backed ..) (sep_backed ..)) _).trans ?_
  exact le_of_eq (by ring)

theorem Costs.stage_antitone [Costs] [Nonempty X] {b : Body L X} (R : Rows X) (hb : b.Sep) :
    Antitone (fun r => (b.backed R r).ord - r * R.base) :=
  antitone_of_convex_bdd (b.stage_convex_of_slide R Costs.ord_slide)
    (Costs.tendsto_cost R hb).isBoundedUnder_le

end OAI.NumberTheory.Beal.Cone

end
end
end

/- OAI/NumberTheory/Beal/Cone/Frame.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} {b c : Body L X}
variable {t u : Fam L.K X}

theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int u) (A : u.idx × t.idx → L.K)
    (e : ∀ x j, t.coeff x j = ∑ i, u.coeff x i * A (i,j))
    {d : ℝ} (hd : L.price.val (u.lay.prod t.lay) A ≤ ↑d) :
    b.FrameLE c d := by
  intro Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord (s.out_gen.add (ht.comap f)) (hs.add_right _),
    ← val_ord (s.out_gen.add (c.out_gen.comap f)) (hs.add_right _)]
  refine le_trans ?_ (add_le_add (val_le_of_sim ((Fam.sim_refl s.out).tmul (hu.comap f))) hd)
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (fun p => ((p.1.1,p.2),(p.2,p.1.2))) (fun _ => 1) ?_ (Layout.pure_const ..)
    (fun _ => (map_one _).le) ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩
  · intro p
    let := Fintype.ofFinite Y
    simp only [mul_one,tmul_apply,Fam.total_apply, Fam.tmul,Fam.comap, e,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

theorem exists_frame [Finite X] (hc : c.Sep) (b : Body L X) :
    ∃ d, b.FrameLE c d := by
  obtain ⟨V,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine ⟨_,frame_contract b.out_gen hs ((Fam.view L.K V).tmul b.out).total ?_
    (L.price.val_le_real ..)⟩
  intro x j
  rw [← Fam.total_view_tmul_encode b.out hV x j]
  simp [Fam.view,Fam.basis]

theorem frame_shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← ord_shift (_ + b.comap f) a, ← ord_shift (_ + c.comap f) a] at k
  simpa using k

theorem frame_sum {I : Type*} (s : Finset I) {b c : I → Body L X} {d : I → ℝ}
    (h : ∀ i ∈ s, (b i).FrameLE (c i) (d i)) :
    (∑ i ∈ s, b i).FrameLE (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end

/- OAI/NumberTheory/Beal/Cone/Wire.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I : Type}
variable {M N : Leg L X} {f g : I → X → L.K} {a p : Plane}

private theorem sim_atSite [Finite I] (a : Plane) (hg : ∀ i, g i ∈ M.space) :
    (M.atSite a).out.Sim L.int (Fam.atom a g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((M.atSite a).out_gen.sim (h.atSite a).mem).trans (h.sim a hg)

private theorem diag [Fintype I] [DecidableEq I] (a p : Plane) (d : I → L.K) :
    L.price.val (Layout.wire a p I) (fun v => if v.1 = v.2 then d v.1 else 0) =
      soft (dist a p) (fun i => logBot (L.av (d i))) := by
  have e : (fun v : I × I => if v.1 = v.2 then d v.1 else 0) =
      ∑ i, d i • (fun v => if v = (i,i) then (1 : L.K) else 0) := by
    funext ⟨x,y⟩
    simp [ite_and, eq_comm]
  rw [e, L.price.direct (s := {a,p}) (by simp)]
  · simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc i j v w h hv hw
    have ev : v = (i,i) := Classical.byContradiction fun h => hv (by simp [h])
    have ew : w = (j,j) := Classical.byContradiction fun h => hw (by simp [h])
    subst v w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

private theorem soft_real [Fintype I] [Nonempty I] {D : ℝ} (h : D ≠ 0) (s : I → ℝ) :
    soft D (fun i => ↑(s i)) = ↑(D * Real.log (∑ i, Real.exp (s i / D))) := by
  simp only [soft, ite_eq_right h, scaleBot_coe,expBot_coe,div_eq_inv_mul]
  rw [logBot_of_ne_zero (by positivity),scaleBot_coe]

private theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : ∀ i, g i ∈ N.space) (e : ∀ i x, f i x = g i x * d i)
    {r : ℝ} (hr : soft (dist a p) (fun i => logBot (L.av (d i))) ≤ ↑r) :
    (M.atSite p).FrameLE (N.atSite a) r := by
  refine frame_contract (hf.atSite p) (sim_atSite a hg) _ ?_
    ((diag a p d).trans_le hr)
  simp [Fam.atom,e]

theorem leg_discount (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u)) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  refine send hf (fun _ => u⁻¹) (fun i => h _ (hf.mem i)) ?_ ?_
  · intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  · rw [dist_self,soft_zero,map_inv₀,
      logBot_of_ne_zero (inv_ne_zero (L.av.ne_zero hu)), Real.log_inv]
    exact Finset.sup_le fun _ _ => le_rfl

theorem wire [Finite X] [Fintype I] (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) := by
  suffices h : (M.atSite p).FrameLE ((Leg.tap L v).atSite a)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) by
    simpa using h.add_left (tap L a v)
  choose d hd using fun i => L.onto _ (Real.exp_pos (-s i))
  refine send hg d (g := fun i x => f i x / d i) ?_ ?_ ?_
  · refine fun i => ⟨fun x => L.mem_int.mpr ?_, fun x y h => by simp only [hv x y h]⟩
    rw [map_div₀, hd]
    exact (div_le_one (Real.exp_pos _)).mpr (hs i x)
  · intro i x; rw [div_mul_cancel₀]
    exact L.av.ne_zero_iff.mp (by rw [hd]; positivity)
  · simp only [hd,logBot_exp]
    cases isEmpty_or_nonempty I
    · rw [soft_empty]; exact bot_le
    · exact (soft_real (dist_ne_zero.mpr hne) (fun i => -s i)).le

theorem frame_tap [Finite X] [Finite Y] [Nonempty Y]
    (v : X → Y) (a p : Plane) :
    (tap L p v).FrameLE (tap L a v) (dist a p * Real.log (Nat.card Y)) := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  refine send Leg.gen_tap (fun _ => 1) Leg.gen_tap.mem (by simp) ?_
  simp [soft_const,Nat.card_eq_fintype_card]

theorem ord_diag_le [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord := by
  have hs : (tap L a id).out.Sim L.int (Fam.atom a g) := by
    rw [← Leg.tap_atSite]
    exact sim_atSite a (fun i => ⟨hg i, fun _ _ e => congrArg _ e⟩)
  rw [← WithBot.coe_le_coe, ← val_ord ((tap L a id).out_gen.add (M.atSite p).out_gen)
    ((sep_tap _).add_right _)]
  refine le_trans ?_ (val_le_of_sim (hs.tmul (sim_atSite p hf)))
  have et : ((Fam.atom a g).tmul (Fam.atom p f)).total =
      fun v => if v.1 = v.2 then d v.1 else 0 :=
    funext fun v => (Fam.total_apply _ v).trans (h v.1 v.2)
  rw [et]
  refine le_trans ?_ (diag a p d).ge
  simp only [fun i => logBot_of_ne_zero (L.av.ne_zero (hd i))]
  exact (soft_real (dist_ne_zero.mpr hne) _).ge

end OAI.NumberTheory.Beal.Cone.Proof

end
end
end
